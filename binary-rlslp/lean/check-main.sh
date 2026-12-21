# Independent of Python: rebuild the complete import chain, then audit axioms.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

if command -v lean >/dev/null 2>&1; then
    lean_bin=$(command -v lean)
elif [[ -x "$HOME/.elan/bin/lean" ]]; then
    lean_bin="$HOME/.elan/bin/lean"
else
    echo 'ERROR: Lean is not installed or cannot be found.' >&2
    exit 1
fi
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(<lean-toolchain)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir"
log_dir=${CHECK_LOG_DIR:-main-check}
mkdir -p -- "$log_dir"
log_file="$log_dir/build.log"
axiom_file="$log_dir/axioms.txt"
: > "$log_file"

modules=(Marker Projection Cuts Lines Pieces Cover Soundness Library Construction
         Threshold Numbers Shared Reduction Graph Size Sync Powers BinaryProjection
         Hom BinaryReduction Certificate Gap BinaryChecks Main
         Bank Ranges Operations Scan Edges Recovery Binary Book Decision Approximation Thin Bounded Witness Together Ledger Runs Grammar Covers Margins)
"$lean_bin" --version | tee -a "$log_file"

echo 'Scanning Lean source files for sorry, admit, and sorryAx...'
sources=()
for module in "${modules[@]}"; do sources+=("$module.lean"); done
# This conservative textual scan includes comments; kernel axiom auditing below
# independently detects a placeholder used by the main reduction theorem's dependencies.
if command -v rg >/dev/null 2>&1; then
    scan_status=0
    rg -n '\b(sorry|admit|sorryAx)\b' "${sources[@]}" > "$log_dir/placeholders.txt" || scan_status=$?
else
    scan_status=0
    grep -nE '\<(sorry|admit|sorryAx)\>' "${sources[@]}" > "$log_dir/placeholders.txt" || scan_status=$?
fi
if [[ $scan_status -eq 0 ]]; then
    cat "$log_dir/placeholders.txt"
    echo 'FAIL: placeholder text found in Lean sources.' >&2
    exit 1
elif [[ $scan_status -ne 1 ]]; then
    echo 'FAIL: source scan could not complete.' >&2
    exit 1
fi
echo 'No placeholder text found.'

for module in "${modules[@]}"; do
    echo "Checking $module.lean ..." | tee -a "$log_file"
    "$lean_bin" -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean" 2>&1 | tee -a "$log_file"
done

echo
echo 'Axioms reported by Lean (including the main reduction theorem):'
grep -E 'depends on axioms:|does not depend on any axioms' "$log_file" | tee "$axiom_file"
if ! grep -Fq "'BinaryRLSLP.main_reduction' depends on axioms:" "$axiom_file"; then
    echo 'FAIL: the main reduction theorem axiom report is missing.' >&2
    exit 1
fi
for theorem in Round23.reduction Round23.transfer Round23.witness BinaryHardness.main_result Ledger39.grammarLower Ledger39.recover Margin39.transfer; do
    if ! grep -Fq "'$theorem' depends on axioms:" "$axiom_file"; then
        echo "FAIL: missing axiom report for $theorem" >&2
        exit 1
    fi
done
report_count=0
while IFS= read -r line; do
    report_count=$((report_count + 1))
    if [[ "$line" == *"does not depend on any axioms" ]]; then
        continue
    fi
    if [[ "$line" != *'['*']'* ]]; then
        echo "FAIL: unrecognized axiom report: $line" >&2
        exit 1
    fi
    body=${line#*[}
    body=${body%%]*}
    IFS=',' read -r -a axioms <<< "$body"
    for axiom in "${axioms[@]}"; do
        axiom=${axiom//[[:space:]]/}
        case "$axiom" in
            propext|Classical.choice|Quot.sound|'') ;;
            *) echo "FAIL: unexpected axiom: $axiom" >&2; exit 1 ;;
        esac
    done
done < "$axiom_file"
if [[ $report_count -ne 58 ]]; then
    echo "FAIL: expected 58 axiom reports, received $report_count." >&2
    exit 1
fi
echo
echo 'PASS: all 43 modules rebuilt, including the single-interval modules.'
echo 'PASS: no sorry/admit text; no sorryAx or nonstandard axioms in the reports.'
echo "Logs: $log_file and $axiom_file"
