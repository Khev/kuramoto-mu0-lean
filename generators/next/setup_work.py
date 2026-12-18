"""Release plumbing (new file): initialise a working directory for the staged generators.

usage: python setup_work.py WORK
Creates WORK/lean and WORK/results and copies the small registries from data/ into WORK/results,
where the original scripts expect them (they lived in the worker's results/ directory).
"""
import shutil,sys
from pathlib import Path
D=Path(__file__).resolve().parent/'data';W=Path(sys.argv[1]);(W/'lean').mkdir(parents=True,exist_ok=True);(W/'results').mkdir(exist_ok=True)
for f in ['selection.json','projection-registry.json','round3-cap-obligations.json','round4-inventory.json']:shutil.copy2(D/f,W/'results'/f)
print('initialised',W)
