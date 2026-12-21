"""Compile the copied proof dependency chain and audit its printed axioms."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
MODULES = (
    'Marker', 'Projection', 'Cuts', 'Lines', 'Pieces', 'Cover', 'Soundness',
    'Library', 'Construction', 'Threshold', 'Numbers', 'Shared', 'Reduction',
    'Graph', 'Size', 'Sync', 'Powers', 'BinaryProjection', 'Hom',
    'BinaryReduction', 'Certificate', 'Gap', 'BinaryChecks', 'Main',
    'Bank', 'Ranges', 'Operations', 'Scan', 'Edges', 'Recovery', 'Binary', 'Book', 'Decision', 'Approximation', 'Thin', 'Bounded', 'Witness', 'Together',
    'Ledger', 'Runs', 'Grammar', 'Covers', 'Margins',
)
lean = shutil.which('lean')
if lean is None:
    candidate = Path.home() / '.elan' / 'bin' / 'lean'
    if candidate.is_file():
        lean = str(candidate)
if lean is None:
    raise SystemExit('Install elan and the version in lean-toolchain first.')
reports = []
logs = []
with tempfile.TemporaryDirectory(prefix='binary-rlslp-lean-') as build:
    env = dict(os.environ, LEAN_PATH=build,
               ELAN_TOOLCHAIN=(HERE / 'lean-toolchain').read_text().strip())
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    print(version, flush=True)
    for module in MODULES:
        source = HERE / (module + '.lean')
        result = subprocess.run(
            [lean, '-DwarningAsError=true', '-o', str(Path(build) / (module + '.olean')),
             source.name], cwd=HERE, env=env, text=True, capture_output=True)
        logs.append(f'=== {module} ===\n{result.stdout}{result.stderr}')
        (HERE / 'build.log').write_text('\n'.join(logs))
        if result.returncode:
            raise SystemExit(f'{module} failed:\n{result.stdout}{result.stderr}')
        print(f'PASS {module}', flush=True)
        reports.extend(
            line for line in result.stdout.splitlines()
            if 'depends on axioms:' in line or 'does not depend on any axioms' in line
        )
    if len(reports) != 58:
        raise SystemExit(f'Expected 58 axiom reports, got {len(reports)}')
    if not any("'BinaryRLSLP.main_reduction' depends on axioms:" in line for line in reports):
        raise SystemExit('Missing main reduction theorem axiom report')
    for theorem in ('Round23.reduction', 'Round23.transfer', 'Round23.witness',
                    'BinaryHardness.main_result', 'Ledger39.grammarLower', 'Ledger39.recover', 'Margin39.transfer'):
        if not any(f"'{theorem}' depends on axioms:" in line for line in reports):
            raise SystemExit(f'Missing report for {theorem}')
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for line in reports:
        if line.endswith('does not depend on any axioms'):
            continue
        if 'depends on axioms:' not in line or '[' not in line or ']' not in line:
            raise SystemExit(f'Unrecognized axiom report: {line}')
        axioms = {s.strip() for s in line.split('[', 1)[1].split(']', 1)[0].split(',') if s.strip()}
        if not axioms <= allowed:
            raise SystemExit(f'Unexpected axioms: {axioms - allowed}')
    result = {
        'checked_at_utc': datetime.now(timezone.utc).isoformat(),
        'version': version, 'modules': len(MODULES), 'warnings_as_errors': True,
        'axiom_reports': reports,
        'sha256': {m + '.lean': hashlib.sha256((HERE / (m + '.lean')).read_bytes()).hexdigest()
                   for m in MODULES},
    }
    (HERE / 'check-results.json').write_text(json.dumps(result, indent=2) + '\n')
print('All 43 modules passed; all 58 axiom reports contain only standard Lean axioms.')
