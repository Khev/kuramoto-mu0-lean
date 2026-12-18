"""Preserve identical private proposal files when resuming a long build."""
from pathlib import Path
_original=Path.write_text
def _stable_write(self,data,*args,**kwargs):
 try:
  enc=kwargs.get('encoding') or (args[0] if args else None) or 'utf-8'
  if self.is_file() and self.read_bytes()==data.encode(enc):return len(data)
 except (OSError,UnicodeError):pass
 return _original(self,data,*args,**kwargs)
if not getattr(Path.write_text,'_round5_stable',False):
 _stable_write._round5_stable=True
 Path.write_text=_stable_write
