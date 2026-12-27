import Delone

/-! Check both axioms and actual chains of dependencies. -/
open Lean Delone
run_cmd do
  let env ← getEnv
  let targets : List (Name × List Name) := [
    (``Delone.order, [``Delone.scale_lower, ``Delone.scale_upper, ``Delone.linear_bound]),
    (``Delone.cap_finite, [``Delone.cost_changes]),
    (``Delone.Controls.lattice_window, [``Controls.lattice, ``Controls.translates, ``prescribed_window]),
    (``Delone.Controls.endpoints, [``K,``H,``q]),
    (``Delone.Controls.tangent, [``Match.shift]),
    (``Delone.Controls.missed_last, [``Controls.type_only]),
    (``Delone.Controls.decreasing, [``Controls.series]),
    (``Delone.Controls.unrelated, []),
    (``Delone.Controls.joint_only, [``Controls.labels]),
    (``Delone.Controls.forward_fails, [``Delone.Match]),
    (``Delone.finite_search, [``Delone.Data.span,``Delone.Data.frame, ``Delone.accepted_finite,
      ``Delone.gram_all,``Delone.enumerate_matches,``Delone.safe_radius]),
    (``Delone.prescribed_window, [``Delone.packed_cap, ``Delone.packing, ``Delone.matrix_dimension,
      ``Delone.stop, ``Delone.generate, ``Delone.passes_restrict]),
    (``Delone.window, [``Delone.stop, ``Delone.recover, ``Delone.generate, ``Delone.test_iff,
      ``Delone.locate, ``Delone.selected_orbits, ``Delone.output_visible, ``Delone.stabilize_index,
      ``Delone.separation, ``Delone.can_link]),
    (``Delone.criterion, [``Delone.linear_bound, ``Delone.radius, ``transitivity, ``regular_drops]),
    (``Delone.linear_bound, [``primitive_linear, ``central_index, ``Delone.multiplicity, ``digit_bound,
      ``exp_cost, ``jordan_cost, ``spectral_size, ``sector_close, ``projective_short]),
    (``Delone.central_index, [``core_index, ``two_cosets]),
    (``Delone.product_short, [``family_cap, ``Cap.extension, ``same_subgroup]),
    (``Delone.cap_card, [``chain_power, ``strict_card]),
    (``Delone.match_iff, [``Delone.Match, ``Delone.patch]),
    (``Delone.Data.local_commute, [``Data.faithful, ``Valid.comm, ``small_comm, ``move_comm,
      ``descent, ``short_cycle]),
    (``Delone.separation, [``Data.fixed_ne, ``Data.local_commute, ``fixed_point, ``Match.carry,
      ``common_index, ``all_centers, ``Data.joined, ``centered_bounded]),
    (``Delone.stabilize, [``type_cost, ``Few.refine, ``Few.reps, ``Match.transfer, ``cost_family]),
    (``Delone.radius, [``separation, ``FreeAt.cap, ``stabilize, ``radius_bound, ``Plateau.propagate,
      ``Plateau.other, ``Plateau.same, ``Plateau.rigid, ``Plateau.eq_orbits]),
    (``Delone.uniform_radius, [``Delone.radius]),
    (``Delone.transitivity, [``Delone.radius, ``one_type]),
    (``Delone.regular_drops, [``separation, ``finite_drops, ``grid_step, ``cap_cost])]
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
    if root == ``Delone.prescribed_window then
      for n in [``Delone.LinearBound, ``Delone.PermutationBound, ``Delone.RepresentationInput] do
        if seen.contains n then throwError "unexpected dependency on {n}"
    logInfo m!"checked {count} project constants for {root}, axioms {axioms}"
