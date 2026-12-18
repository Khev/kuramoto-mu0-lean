"""Release plumbing (new file, not part of the original worker code).

Every staged generator imports this module instead of using hard-coded worker paths.
Command-line flags (removed from sys.argv before the generator parses its own arguments):
  --work DIR      working/output root; generated Lean goes to DIR/lean, JSON receipts to DIR/results.
                  The process chdir()s to DIR, so cwd-relative paths of the original scripts land there.
  --archive DIR   root of the frozen archive inputs; the 'source'/'record' fields in data/*.json are
                  relative to it (originally absolute paths into the swarm agents directory).
  --src DIR       optional read-only Lean source tree scanned by the corpus-wide passes
                  (generate_exterior_caches.py, generate_shared_raw.py) and used as fallback for
                  reference modules in apply_shared_raw.py.
  --fresh-regeneration   skip guards that check the original worker's build receipts / job queue.
The values are exported as LEANFAR_WORK / LEANFAR_ARCHIVE / LEANFAR_SRC / LEANFAR_FRESH so that
child processes started by the driver scripts inherit them.
"""
import os,sys
from pathlib import Path
CODE=Path(__file__).resolve().parent
def _take(flag,env):
    if flag in sys.argv:
        i=sys.argv.index(flag);v=sys.argv[i+1];del sys.argv[i:i+2];os.environ[env]=str(Path(v).resolve())
    return os.environ.get(env)
if '--fresh-regeneration' in sys.argv:os.environ['LEANFAR_FRESH']='1'
FRESH=os.environ.get('LEANFAR_FRESH')=='1'
WORK=_take('--work','LEANFAR_WORK');ARCHIVE=_take('--archive','LEANFAR_ARCHIVE');SRC=_take('--src','LEANFAR_SRC')
if WORK is None:raise SystemExit('farpaths: --work DIR (or LEANFAR_WORK) is required')
WORK=Path(WORK);(WORK/'lean').mkdir(parents=True,exist_ok=True);(WORK/'results').mkdir(exist_ok=True)
ARCHIVE=Path(ARCHIVE) if ARCHIVE else None
SRC=Path(SRC) if SRC else None
os.chdir(WORK)
def archive(rel):
    """Resolve an archive-relative path from data/*.json."""
    if ARCHIVE is None:raise SystemExit('farpaths: --archive DIR (or LEANFAR_ARCHIVE) is required')
    return ARCHIVE/rel
