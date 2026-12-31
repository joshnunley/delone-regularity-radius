import Delone

/-! Check both axioms and actual chains of dependencies. -/
open Lean Delone
run_cmd do
  let env ← getEnv
  let targets : List (Name × List Name) := [
    (``Delone.main_results, [``GreenAlternating, ``Delone.linear_bound, ``Delone.radius, ``radius_lower,
      ``scale_upper, ``maxDrops_lower, ``maxDrops_le, ``Delone.window]),
    (``Delone.order, [``GreenAlternating, ``Delone.scale_lower, ``Delone.scale_upper, ``Delone.linear_bound,
      ``lower_examples]),
    (``Delone.radius_lower, [``scale_lower, ``packed_degree, ``lower_examples_one, ``lower_examples_large,
      ``layered_exact, ``layered_types, ``layered_irregular, ``gapped_exact, ``gapped_types,
      ``gapped_irregular]),
    (``Delone.maxDrops_lower, [``lower_drops, ``lower_steps, ``layered_regular, ``strict_drop, ``packed_degree]),
    (``Delone.quadratic_radius, [``packed_cap, ``radius_at]),
    (``Delone.cap_finite, [``Delone.cost_changes]),
    (``Delone.Controls.lattice_window, [``Controls.lattice, ``Controls.translates, ``prescribed_window]),
    (``Delone.Controls.endpoints, [``K,``H,``q]),
    (``Delone.Controls.tangent, [``Match.shift]),
    (``Delone.Controls.missed_last, [``Controls.type_only]),
    (``Delone.Controls.decreasing, [``Controls.series]),
    (``Delone.Controls.unrelated, []),
    (``Delone.Controls.joint_only, [``Controls.labels]),
    (``Delone.Controls.forward_fails, [``Delone.Match]),
    (``Delone.Exec.reconstruct_correct, [``Exec.reconstruct, ``Exec.search_spec, ``Exec.stable_iff,
      ``Exec.sites_spec, ``Exec.moves_spec, ``Delone.stop, ``Delone.recover, ``Delone.generate, ``packed_degree]),
    (``Delone.Exec.observable, [``Data.patch_finite]),
    (``Delone.finite_search, [``Delone.Data.span,``Delone.Data.frame, ``Delone.accepted_finite,
      ``Delone.gram_all,``Delone.enumerate_matches,``Delone.safe_radius]),
    (``Delone.prescribed_window, [``Delone.packed_cap, ``Delone.packing, ``Delone.matrix_dimension,
      ``Delone.stop, ``Delone.generate, ``Delone.passes_restrict]),
    (``Delone.window, [``Delone.stop, ``Delone.recover, ``Delone.generate, ``Delone.test_iff,
      ``Delone.locate, ``Delone.selected_orbits, ``Delone.output_visible, ``Delone.stabilize_index,
      ``Delone.separation, ``Delone.can_link]),
    (``Delone.criterion, [``Delone.linear_bound, ``Delone.radius, ``transitivity, ``regular_drops]),
    (``Delone.linear_bound, [``GreenAlternating, ``primitive_linear, ``primitive_blocks, ``summands,
      ``near_dev, ``scalar_size, ``sector_close, ``perm_linear, ``projective_short]),
    (``Delone.primitive_linear, [``GreenAlternating, ``green_transport, ``alternating_short, ``scalar_index,
      ``natural_action, ``small_common, ``central_index, ``core_scalar, ``Primitive.irreducible,
      ``Primitive.scalar, ``exp_cost, ``few_copies, ``perm_linear]),
    (``Delone.perm_linear, [``split_large, ``uniprimitive_base, ``partition, ``Local.base, ``moves_many,
      ``not_highly, ``proper_cap, ``short_perm]),
    (``Delone.nearby_index, [``packing]),
    (``Delone.natural_action, [``auto_three, ``linked, ``generate_three, ``auto_inner]),
    (``Delone.central_index, [``core_index, ``two_cosets]),
    (``Delone.product_short, [``family_cap, ``Cap.extension, ``same_subgroup]),
    (``Delone.cap_card, [``chain_power, ``strict_card]),
    (``Delone.match_iff, [``Delone.Match, ``Delone.patch]),
    (``Delone.Data.local_commute, [``Data.faithful, ``Valid.comm, ``small_comm, ``move_comm,
      ``descent, ``short_cycle]),
    (``Delone.separation, [``Data.fixed_ne, ``Data.local_commute, ``fixed_point, ``Match.carry,
      ``common_index, ``all_centers, ``Data.joined, ``centered_bounded]),
    (``Delone.stabilize, [``type_cost, ``Few.refine, ``Few.reps, ``Match.transfer, ``cost_family]),
    (``Delone.radius, [``separation, ``FreeAt.cap_at, ``stabilize, ``radius_bound, ``Plateau.propagate,
      ``Plateau.other, ``Plateau.same, ``Plateau.rigid, ``Plateau.eq_orbits]),
    (``Delone.uniform_radius, [``Delone.radius]),
    (``Delone.transitivity, [``transitivity_at, ``radius_at, ``one_type]),
    (``Delone.regular_drops, [``regular_drops_at, ``separation, ``finite_drops, ``grid_step, ``cap_cost])]
  for (root, requirements) in targets do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected assumption {ax}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless (`Delone).isPrefixOf mod do continue
      count := count + 1
      let c ← getConstInfo n
      for dep in c.getUsedConstantsAsSet do
        todo := dep :: todo
    for n in requirements do
      unless seen.contains n do throwError "{root} missing expected dependency {n}"
    -- everything except the consequences of the linear bound is free of the cited input
    unless [``Delone.main_results, ``Delone.order, ``Delone.criterion, ``Delone.linear_bound,
        ``Delone.primitive_linear].contains root do
      if seen.contains ``GreenAlternating then throwError "unexpected dependency on Green's theorem"
    if [``Delone.prescribed_window, ``Delone.Exec.reconstruct_correct, ``Delone.quadratic_radius, ``Delone.radius_lower,
        ``Delone.maxDrops_lower].contains root then
      if seen.contains ``LinearBound then throwError "unexpected dependency on the linear bound"
    logInfo m!"checked {count} project constants for {root}, axioms {axioms}"
