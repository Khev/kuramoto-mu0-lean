"""CERTIFIED prevent the canonical consumer racing an auxiliary seed producer."""
from pathlib import Path
import hashlib, json, os, time

def wait_for_seed(H, ID):
    p = H / 'results' / ('seed-ahead-' + ID + '-request.json')
    if not p.exists():
        return
    request = json.loads(p.read_text())
    job = request['queue_job']
    Q = Path(os.environ.get('QUEUE_DIR', 'queue'))
    running = Q / 'running' / (job + '.json')
    if running.exists():
        q = json.loads(running.read_text())
        if q['owner'] == 'cx_leanfar2' and q['pid'] == os.getpgrp():
            assert q['cores'] == 1 and q['cmd'][-2:] == ['physical/seed_ahead.py', ID]
            return
    # A canonical invocation has no permission to enter the producer namespace
    # until its exact auxiliary queue receipt and all checks have been adopted.
    ready = H / 'results' / ('seed-ahead-' + ID + '-canonical-ready.json')
    announced = False
    while True:
        if ready.exists():
            z = json.loads(ready.read_text())
            q = json.loads((Q / 'done' / (job + '.json')).read_text())
            assert z['queue_job'] == job and q['owner'] == 'cx_leanfar2' and q['rc'] == 0
            prep = H / 'results' / ID / 'own-preparation.json'
            assert hashlib.sha256(prep.read_bytes()).hexdigest() == z['own_preparation_sha256']
            return
        done = Q / 'done' / (job + '.json')
        if done.exists():
            q = json.loads(done.read_text())
            if q['rc'] != 0:
                raise RuntimeError(('Auxiliary LOW seed failed; repair before canonical adoption', ID, job, q['rc']))
        if not announced:
            print('CERTIFIED waiting for isolated seed queue-zero adoption', ID, job, flush=True)
            announced = True
        time.sleep(5)
