"""Require the preceding family receipt and recorded U106 production claim."""
from pathlib import Path
import json

def require_claim():
    assert json.loads(Path('h38-final-round4.json').read_text())['status'] == 0
    claim = json.loads(Path('u106-production-claim.json').read_text())
    assert claim['status'] == 'CLAIMED'
    return claim
