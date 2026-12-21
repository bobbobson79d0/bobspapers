set -euo pipefail

cd -- "$(dirname -- "$0")"
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT
modules=(Order Seam Gap LongGap Normalize Period Exposure Cost Charge Paths Main)

if [[ $# -eq 1 && $1 == --quick ]]; then
    modules=(Order Seam Gap Normalize Period Exposure Cost Charge Paths)
    awk 'index($0, "Round28.LongGap.") == 0 && index($0, "CollageInternality.main_result") == 0' expected-axioms.txt > "$build_dir/expected.txt"
elif [[ $# -eq 0 ]]; then
    cp expected-axioms.txt "$build_dir/expected.txt"
else
    echo "Usage: bash check.sh [--quick]" >&2
    exit 2
fi

sources=()
for module in "${modules[@]}"; do sources+=("$module.lean"); done
if grep -nE '\<(sorry|admit|sorryAx)\>' "${sources[@]}"; then
    echo 'FAIL: placeholder text found in Lean sources.' >&2
    exit 1
fi

export LEAN_PATH="$build_dir"
for module in "${modules[@]}"; do
    echo "Checking $module.lean"
    lean -j1 -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean" |
        tee -a "$build_dir/build.log"
done

awk 'index($0, "depends on axioms:") || index($0, "does not depend on any axioms")' "$build_dir/build.log" |
    LC_ALL=C sort > "$build_dir/axioms.txt"
LC_ALL=C sort "$build_dir/expected.txt" > "$build_dir/expected-sorted.txt"
diff -u "$build_dir/expected-sorted.txt" "$build_dir/axioms.txt"
echo "Lean axiom reports match."
