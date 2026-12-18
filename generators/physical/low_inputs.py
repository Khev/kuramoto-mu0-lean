from pathlib import Path
import json,gzip,pickle,hashlib
H=Path(__file__).resolve().parent
def load(ID):
 z=json.loads((H/'results/low-registry.json').read_text())['leaves'][ID];p=Path(z['record']);assert hashlib.sha256(p.read_bytes()).hexdigest()==z['record_sha256'];leaf=json.loads(p.read_text())['leaves'][z['index']];blob=gzip.decompress((p.parent/leaf['raw']).read_bytes());assert hashlib.sha256(blob).hexdigest()==leaf['raw_sha256'];D=pickle.loads(Path(z['prepared']).read_bytes());return z,leaf,json.loads(blob),D
