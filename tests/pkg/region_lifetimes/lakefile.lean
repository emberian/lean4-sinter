import Lake
open Lake DSL

package region_lifetimes

@[default_target]
lean_lib RegionLifetimes where
  globs := #[.submodules `RegionLifetimes]
