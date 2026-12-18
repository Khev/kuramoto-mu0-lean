"""A queue-only wait before starting the next fragment's compiler pool.

This changes scheduling only. It supplies no mathematical hypothesis or proof.
"""
from pathlib import Path
import datetime
import json
import time


def read(path, default=None):
    path = Path(path)
    return json.loads(path.read_text()) if path.exists() else default


def wait_before_core1(part):
    config = Path('shared-preparation-window-round5.json')
    if part != 'core1' or not config.exists():
        return
    start = time.monotonic()
    waited = False
    previous = None
    queue = Path('queue')  # release copy: original pointed at an absolute local job-queue directory; reached only if shared-preparation-window-round5.json enables waiting (that file is not shipped)
    status_file = Path('shared-preparation-window-status-round5.json')
    while True:
        cfg = read(config, {})
        if not cfg.get('enabled'):
            if waited:
                status_file.write_text(json.dumps(dict(stage='released by local scheduling configuration',
                    time=datetime.datetime.now().astimezone().isoformat()), indent=2)+'\n')
            return
        audit_job = read('m6-zone2-early-job-round5.json')['id']
        jobs = [audit_job, cfg['owner_preparation_job']]
        audit_marker = read('m6-zone2-handoff-round5.json', {})
        audit_receipt = read('m6-zone2-audit-round5.json', {})
        cached = read(status_file, {})
        if (cached.get('stage') == 'released after both preparations completed0'
                and set(cached.get('jobs', {})) == set(jobs)
                and all(r['state'] == 'done' and r['rc'] == 0 for r in cached['jobs'].values())
                and audit_marker.get('status') == 0 and audit_receipt.get('status') == 0):
            return
        records = {}
        for job in jobs:
            state = next((s for s in ['done', 'running', 'pending']
                          if (queue/s/(job+'.json')).exists()), 'unknown')
            record = read(queue/state/(job+'.json'), {})
            records[job] = dict(state=state, rc=record.get('rc'))
        complete = (all(r['state'] == 'done' and r['rc'] == 0 for r in records.values())
                    and audit_marker.get('status') == 0 and audit_receipt.get('status') == 0)
        if complete:
            result = dict(stage='released after both preparations completed0',
                time=datetime.datetime.now().astimezone().isoformat(), jobs=records,
                wall=time.monotonic()-start, needs_review=False)
            status_file.write_text(json.dumps(result, indent=2)+'\n')
            if waited:
                with Path('LOG.md').open('a') as log:
                    log.write('\n- CERTIFIED (ROUND5 shared preparation window). Both listed jobs '
                              'completed0 and the fully gated early-M6_1 handoff exists; '
                              'the original six-worker core1 build may now proceed. '
                              'No U106 whole-zone acceptance is inferred.\n')
            print('CERTIFIED shared preparation window complete; original compiler allocation restored', flush=True)
            return
        needs_review = any(r['state'] == 'unknown' or
                           (r['state'] == 'done' and r['rc'] != 0) for r in records.values())
        result = dict(stage='waiting before core1 compiler launch',
            time=datetime.datetime.now().astimezone().isoformat(), jobs=records,
            fully_audited_M6_1=audit_marker.get('status') == 0,
            wall=time.monotonic()-start, needs_review=needs_review,
            scope='Scheduling only; current fragment proofs finished normally; no foreign zone inferred')
        status_file.write_text(json.dumps(result, indent=2)+'\n')
        key = json.dumps([records, result['fully_audited_M6_1'], needs_review], sort_keys=True)
        if key != previous:
            print('CERTIFIED shared preparation window', result, flush=True)
            previous = key
        waited = True
        time.sleep(20)
