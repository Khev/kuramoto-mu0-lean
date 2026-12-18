"""CERTIFIED source-bound projection input loader; not a proof oracle."""
from pathlib import Path
import json,gzip,pickle,hashlib
import farpaths;H=farpaths.WORK
def load(ID):
 z=json.loads((H/'results/projection-registry.json').read_text())['projections'][ID]
 p=farpaths.archive(z['record']);assert hashlib.sha256(p.read_bytes()).hexdigest()==z['record_sha256']
 leaf=dict(json.loads(p.read_text())['projections'][z['index']],branch=[])
 blob=gzip.decompress((p.parent/leaf['raw']).read_bytes());assert hashlib.sha256(blob).hexdigest()==leaf['raw_sha256']
 D=pickle.loads((H/'results'/ID/'prepared.pkl').read_bytes())
 return z,leaf,json.loads(blob),D
