rm -rf .lake
# also runs the checks in `RegionLifetimes/Basic.lean`
lake build
# the baseline tier on its own
LEAN_SINTER_META_LIB= lake env lean RegionLifetimes/Basic.lean
