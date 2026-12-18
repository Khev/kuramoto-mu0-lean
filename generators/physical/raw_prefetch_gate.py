"""CERTIFIED serialize canonical source generation after queue-zero Raw prefetch."""
from pathlib import Path
import json, os, time

def wait_for_raw_prefetch(H, ID):
    request = H/'results'/('raw-prefetch-'+ID+'-request.json')
    if not request.exists():return
    z = json.loads(request.read_text());job=z['queue_job']
    Q=Path(os.environ.get('QUEUE_DIR','queue'))
    p=Q/'running'/(job+'.json')
    if p.exists():
        q=json.loads(p.read_text())
        if q['owner']=='cx_leanfar2' and q['pid']==os.getpgrp():
            assert q['cmd'][-2:]==[z.get('controller','physical/raw_prefetch_job.py'),ID]
            return
    announced=False
    while True:
        ready=H/'results'/('raw-prefetch-'+ID+'-canonical-ready.json')
        if ready.exists():
            r=json.loads(ready.read_text());q=json.loads((Q/'done'/(job+'.json')).read_text())
            assert r['queue_job']==job and q['rc']==0 and q['owner']=='cx_leanfar2'
            return
        p=Q/'done'/(job+'.json')
        if p.exists() and json.loads(p.read_text())['rc']!=0:
            raise RuntimeError(('Raw-only prefetch failed; repair before canonical generation',ID,job))
        if not announced:
            print('CERTIFIED waiting for raw-only queue-zero adoption',ID,job,flush=True);announced=True
        time.sleep(5)
