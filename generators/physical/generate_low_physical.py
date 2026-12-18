"""CERTIFIED physical proposal dispatcher with checked cache/reuse hooks."""
from pathlib import Path
import sys,subprocess,os,fcntl
H=Path(__file__).resolve().parent
source_lock=(H/'results/physical-source-generation.lock').open('a')
fcntl.flock(source_lock,fcntl.LOCK_EX)
os.environ['PHYSICAL_SOURCE_LOCK_HELD']='1'
subprocess.run([sys.executable,'-B',str(H/'generate_low_physical_unscaled.py'),*sys.argv[1:]],check=True)
if not sys.argv[1].startswith('LowB04') and os.environ.get('PHYSICAL_CACHES_FROM')=='0':
 subprocess.run([sys.executable,'-B',str(H/'apply_scaled_transport.py'),sys.argv[1]],check=True)
if (H/'results/exterior-shared-adoption.json').exists():
 subprocess.run([sys.executable,'-B',str(H/'apply_low_exterior.py')],check=True)
if (H/'results/local-raw-adoption.json').exists():
 subprocess.run([sys.executable,'-B',str(H/'apply_local_raw.py'),sys.argv[1]],check=True)

# ROUND6 accepted packed symmetry: future LOW sources only.
if sys.argv[1].startswith(('LowB01', 'LowB00')):
 import json
 decision=H/'results/round6-reuse-decision.json'
 if decision.exists() and json.loads(decision.read_text()).get('accepted'):
  subprocess.run([sys.executable,'-B',str(H/'split_physical_grams.py'),sys.argv[1]],check=True)
