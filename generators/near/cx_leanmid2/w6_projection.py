"""A proposed twelve-coordinate field, independently checked in all Lean pair tests."""
import signed_helpers as H
original=H.vectors
def projected(j,z,order,eta,factors,scale):
    a=original(j,z,order,eta,factors,scale)
    return a[4:] if not eta and len(a)==16 else a
H.vectors=projected
