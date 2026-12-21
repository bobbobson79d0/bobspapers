"""Rerun the selected grammar checks against the exploration source tree."""
import argparse
import json
from pathlib import Path
import sys
import time

here = Path(__file__).resolve().parent
exploration = next((p for p in here.parents
                    if (p / "rounds" / "round20" / "check_round20.py").is_file()), None)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--exploration", type=Path, default=exploration,
                    help="exploration repository root (auto-detected in a checkout)")
args = parser.parse_args()
if args.exploration is None:
    parser.error("cannot locate rounds/round20; pass --exploration /path/to/pnp")
sys.dont_write_bytecode = True
sys.path.insert(0, str(args.exploration / "rounds" / "round20"))
import check_round20 as checks

start = time.monotonic()
checks.tiny()
result = {
    "tiny": "passed",
    "arithmetic": checks.counts(),
    "intervals": dict(checks.windows()),
    "complete_single_edge": checks.full(2, [(0, 1)], [0]),
    "approximation_single_edge": checks.full(2, [(0, 1)], [0], margin=True),
    "seconds": round(time.monotonic() - start, 2),
    "lean_rerun": False,
    "lean_note": "This runner executes Python checks only; run bash lean/check-main.sh for the self-contained Lean build.",
}
print(json.dumps(result, indent=2))
