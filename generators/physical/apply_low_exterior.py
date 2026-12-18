"""CERTIFIED use only proved shared recipes; unknown future forms retain old checks."""
from pathlib import Path
import json,sys,subprocess,hashlib
H=Path(__file__).resolve().parent
subprocess.run([sys.executable,'-B',str(H/'scan_exterior.py')],cwd=H,check=True)
scan=json.loads((H/'results/exterior-local-scan.json').read_text())
shared=json.loads((H/'results/exterior-shared-registry.json').read_text())
ready=shared['entries']
uses=[r for r in scan['occurrences'] if r['cache'] in ready]
registry=dict(label='CERTIFIED',scope='only fully audited shared exact-form recipes; missing future forms retain original kernel checks',entries=ready,occurrences=uses,missing=scan['missing'])
(H/'results/exterior-cache-registry.json').write_text(json.dumps(registry,indent=2)+'\n')
# Validate the immutable shared source/object closure before every new use.
adoption=json.loads((H/'results/exterior-shared-adoption.json').read_text())
for r in adoption['audited_rows']:
    rel=r['module'].replace('.','/')
    assert hashlib.sha256((H/'lean'/(rel+'.lean')).read_bytes()).hexdigest()==r['source_sha256']
    for suffix,expected in ({} if __import__('os').environ.get('REGEN_SOURCE_ONLY') else r['artifacts']).items():  # REGEN: compiled artifacts are not part of source regeneration
        assert hashlib.sha256((H/'lean/.lake/build/lib/lean'/(rel+suffix)).read_bytes()).hexdigest()==expected
subprocess.run([sys.executable,'-B',str(H/'apply_exterior_caches.py'),'--low','--fresh-regeneration'],cwd=H,check=True)
