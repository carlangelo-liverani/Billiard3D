# Correspondence between the paper and the Lean code

Generated from the tags ``**Paper `label`**`` in the docstrings (2026-12-20).
A label is *proved* when the declarations that carry it are proved without `sorry`;
labels not listed here are not formalised (mixing, recalled in `rem:mixing`, is cited and is a hypothesis).

| Label | Status | Lean declarations |
|---|---|---|
| `app:E` | proved | `Billiard3D.Table.mixing_flat` |
| `app:density` | proved | `Billiard3D.ae_not_hasDensity_zero` |
| `ass:EN` | proved | `Billiard3D.Table.EquiAssumption` (part 1/2), `Billiard3D.assumption_of_mixing` (part 2/2) |
| `cor:children-graphs` | proved | `Billiard3D.Table.children_graphs` (partial), `Billiard3D.Table.children_graphs_cutting` |
| `cor:lorentz-D` | proved | `Billiard3D.Table.diffusion_posDef` (part 1/2), `Billiard3D.Table.diffusion_posDef_of_double` (part 2/2) |
| `cor:secant-block` | proved | `Billiard3D.Table.secant_block_flow_good`, `Billiard3D.Table.secant_block_flow` |
| `def:E` | proved | `Billiard3D.Table.Equi` |
| `def:W` | proved | `Billiard3D.WParams.pairW`, `Billiard3D.pairW_bounds` |
| `def:admissible-domain` | proved | `Billiard3D.Admissible` |
| `def:chart` | proved | `Billiard3D.Table.RefStep` |
| `def:children` | proved | `Billiard3D.Table.IsChild` (part 1/2), `Billiard3D.Table.Descends` (part 2/2) |
| `def:classes` | proved | `Billiard3D.Table.cls` |
| `def:close` | proved | `Billiard3D.Table.StayClose` |
| `def:coupled` | proved | `Billiard3D.Coupling` |
| `def:coupled-mass` | proved | `Billiard3D.Table.Built` (part 1/2), `Billiard3D.Table.coupled` (part 2/2) |
| `def:cutting-rule` | proved | `Billiard3D.Table.IsPieces` (part 1/5), `Billiard3D.Table.pieces_cutting` (part 2/5), `Billiard3D.Table.sideColl_props` (part 3/5), `Billiard3D.Table.cutting_meas_FT` (part 4/5), `Billiard3D.Table.cutting_meas_N` (part 5/5) |
| `def:decomposition` | proved | `Billiard3D.Table.Decomp` |
| `def:good-partner` | proved | `Billiard3D.Table.GoodPartner` |
| `def:initial` | proved | `Billiard3D.Table.IsInitialCoupling` |
| `def:local-cone` | proved | `Billiard3D.LocalCone` |
| `def:matdesc` | proved | `Billiard3D.Table.IsPair` |
| `def:mild-tangency` | proved | `Billiard3D.Table.mild_tangency` |
| `def:monotone` | proved | `Billiard3D.IsMonotoneSet` |
| `def:no-slits` | proved | `Billiard3D.NoSlits` |
| `def:partners` | proved | `Billiard3D.Table.IsPartner`, `Billiard3D.partner_unique` (partial) |
| `def:ready` | proved | `Billiard3D.Table.IsReady` |
| `def:sing` | proved | `Billiard3D.Table.Sing` |
| `def:standard-family` | proved | `Billiard3D.Params.IsStdFamily` (partial), `Billiard3D.Params.IsStdFamilyOf` |
| `def:standard-pairs` | proved | `Billiard3D.Params.IsStdPair` (partial), `Billiard3D.Params.IsStdPairOf` |
| `def:step` | proved | `Billiard3D.Table.IsStepOn` |
| `def:types` | proved | `Billiard3D.Table.TypeF` (part 1/3), `Billiard3D.Table.TypeT` (part 2/3), `Billiard3D.Table.TypeN` (part 3/3) |
| `def:update` | proved | `Billiard3D.Table.update` |
| `eq:B-evol` | proved | `Billiard3D.Kop_apply_pout`, `Billiard3D.B_evol`, `Billiard3D.B_evol_of_nonneg` |
| `eq:B-section` | proved | `Billiard3D.Table.IsPair.B_section` |
| `eq:BG-contr` | proved | `Billiard3D.Table.BG_contr` |
| `eq:BG-def` | proved | `Billiard3D.StdGraph.B` |
| `eq:Bbound` | proved | `Billiard3D.cones_matrices` |
| `eq:CLT-cov` | proved | `Billiard3D.Table.covM` |
| `eq:CLT-dec` | proved | `Billiard3D.Table.Setup.cov_decay` |
| `eq:CLT-rev` | proved | `Billiard3D.Table.PosVar.neg_corr` |
| `eq:CLT-var` | proved | `Billiard3D.Table.Setup.var_le` |
| `eq:CLT-zero` | proved | `Billiard3D.Table.Setup.two_sided_zero` |
| `eq:G-differ` | proved | `Billiard3D.StdGraph.G_differ` |
| `eq:Gamma-facts` | proved | `Billiard3D.Gamma_facts` |
| `eq:GcK` | proved | `Billiard3D.Kop`, `Billiard3D.Kop_eq`, `Billiard3D.Kop_eq'`, `Billiard3D.Uop` |
| `eq:Omega_def` | proved | `Billiard3D.Table.Omega`, `Billiard3D.Table.flow_mem_Omega` |
| `eq:S0-proj` | proved | `Billiard3D.Table.dir_projection` |
| `eq:bound` | proved | `Billiard3D.U_bound`, `Billiard3D.norm_le_norm_proj`, `Billiard3D.inner_Kop`, `Billiard3D.Kop_bound`, `Billiard3D.Uop_nonneg` |
| `eq:boundary` | proved | `Billiard3D.StdPair.layer` |
| `eq:chart-compare` | proved | `Billiard3D.Table.RefStep.chart_compare` |
| `eq:child-weight` | proved | `Billiard3D.Table.SideStep.child_weight_le` |
| `eq:coll` | proved | `Billiard3D.Table.IsCol` (partial), `Billiard3D.Table.post`, `Billiard3D.Table.flow`, `Billiard3D.colVel` |
| `eq:collder` | proved | `Billiard3D.reflOp`, `Billiard3D.projOp`, `Billiard3D.curvOp`, `Billiard3D.Hit.fderiv_colPoint`, `Billiard3D.Hit.fderiv_colVel` |
| `eq:cone_def` | proved | `Billiard3D.InfCone` |
| `eq:constraints` | proved | `Billiard3D.StdGraph.constraints` |
| `eq:contact` | proved | `Billiard3D.Table.flow_contact`, `Billiard3D.Table.flow_contact_of_finiteHorizon`, `Billiard3D.dPhiOne_image_contactV` (partial) |
| `eq:crofton` | proved | `Billiard3D.Params.IsGenStdPair.crofton` |
| `eq:crossing` | proved | `Billiard3D.IsUnitNormal.crossing` |
| `eq:crushing` | proved | `Billiard3D.Table.crushing_law` |
| `eq:crushing-all` | proved | `Billiard3D.Table.crushing_law` |
| `eq:curve-weight` | proved | `Billiard3D.Table.curve_weight`, `Billiard3D.Table.curve_weight_dir` (partial), `Billiard3D.Table.RefStep.curve_weight_dir` |
| `eq:density1` | proved | `Billiard3D.Table.image_sp` |
| `eq:dist-free` | proved | `Billiard3D.distances_free_sq` |
| `eq:dist-identity` | proved | `Billiard3D.Hit.dist_identity` |
| `eq:dqp-prop` | proved | `Billiard3D.StdGraph.dqp_prop` |
| `eq:eta-piu` | proved | `Billiard3D.eta_plus` |
| `eq:etaG` | proved | `Billiard3D.StdGraph.phase` |
| `eq:flat-cone` | proved | `Billiard3D.Table.IsPair.flat_cone` |
| `eq:g-bound` | proved | `Billiard3D.Hit.secantCone_g_bound` |
| `eq:gamma-hol-def` | proved | `Billiard3D.StdGraph.holderNorm` |
| `eq:good-mass` | proved | `Billiard3D.Table.good_mass` |
| `eq:h-lip` | proved | `Billiard3D.h_lip` (partial), `Billiard3D.Table.h_lip_pair` |
| `eq:half-hoelder` | proved | `Billiard3D.Hit.two_point` (partial), `Billiard3D.Table.two_point_pair` |
| `eq:hdef` | proved | `Billiard3D.tanH` |
| `eq:hole-free-ind` | proved | `Billiard3D.holeFree_iff_windingNumber` |
| `eq:immage_sp` | proved | `Billiard3D.Table.image_sp` |
| `eq:inverse-const` | proved | `Billiard3D.Table.inverse_const` (partial), `Billiard3D.Table.RefStep.inverse_const` |
| `eq:key-eta` | proved | `Billiard3D.norm_resolvent_eta_le` |
| `eq:layers` | proved | `Billiard3D.IsLayerSeq`, `Billiard3D.existsUnique_isLayerSeq` |
| `eq:level-curves` | proved | `Billiard3D.Table.RefStep.level_curves` |
| `eq:lines-close` | proved | `Billiard3D.Table.lines_close` |
| `eq:m-identity` | proved | `Billiard3D.Hit.secantCone_m_identity` |
| `eq:nablacos` | proved | `Billiard3D.tanCos_le` (partial), `Billiard3D.Table.NearTangent.tanCos_le` |
| `eq:near-regular` | proved | `Billiard3D.Table.regular_near` |
| `eq:new-idea` | proved | `Billiard3D.WParams.pairW`, `Billiard3D.Coll.W` |
| `eq:no-collision-global-cones` | proved | `Billiard3D.ItinChain.fm_le`, `Billiard3D.fm_flow0`, `Billiard3D.fl_flow0` |
| `eq:no_collisions` | proved | `Billiard3D.Table.flow`, `Billiard3D.Table.flow_eq_flow0` |
| `eq:old-new` | proved | `Billiard3D.Table.pOld` (part 1/3), `Billiard3D.Table.pOldDir` (part 2/3), `Billiard3D.Table.pNew` (part 3/3) |
| `eq:one-cut-W` | proved | `Billiard3D.Table.one_cut` |
| `eq:per-sing` | proved | `Billiard3D.Table.muFlat_near_singS` |
| `eq:piece-equi` | proved | `Billiard3D.Table.piece_equi` |
| `eq:proj` | proved | `Billiard3D.Table.expansion`, `Billiard3D.Table.ref_chart` |
| `eq:q-two` | proved | `Billiard3D.Table.flow_of_colBy` (partial), `Billiard3D.Table.flow_eq_hit_state`, `Billiard3D.flowOne` |
| `eq:qperp` | proved | `Billiard3D.norm_tanPerp_ge` (partial), `Billiard3D.Table.qperp_ge` |
| `eq:reg-gap` | proved | `Billiard3D.reg_gap` |
| `eq:rot-back` | proved | `Billiard3D.Table.back_to_pair` |
| `eq:rot-follow` | proved | `Billiard3D.Table.exists_follow` |
| `eq:rot-partner` | proved | `Billiard3D.Table.rotated_partner` |
| `eq:rot-push` | proved | `Billiard3D.push_le` |
| `eq:sXO` | proved | `Billiard3D.Table.image_curvature` |
| `eq:secant-cone` | proved | `Billiard3D.Hit.secant_cone`, `Billiard3D.secant_cone_free` |
| `eq:secant-ml` | proved | `Billiard3D.fm`, `Billiard3D.fl` |
| `eq:sp_manif` | proved | `Billiard3D.Params.Γ` (partial), `Billiard3D.Params.ΓOf` |
| `eq:sumck` | proved | `Billiard3D.sum_layers` |
| `eq:tau-def-here` | proved | `Billiard3D.Table.tau1` |
| `eq:tau-explicit` | proved | `Billiard3D.Hit.tau_explicit` |
| `eq:tauO` | proved | `Billiard3D.Table.tauO_sub_le` |
| `eq:tauder` | proved | `Billiard3D.fderiv_colTime_constraint`, `Billiard3D.Hit.fderiv_colTime` |
| `eq:theta-delta` | proved | `Billiard3D.Table.theta_delta` |
| `eq:thin-direction` | proved | `Billiard3D.Table.thin_direction` |
| `eq:two-fronts` | proved | `Billiard3D.Table.two_fronts` |
| `eq:u-const` | proved | `Billiard3D.Table.u_const` (partial), `Billiard3D.Table.RefStep.u_const` |
| `eq:varsigma` | proved | `Billiard3D.hasDerivAt_tanH_front` (partial), `Billiard3D.Table.gradient_hAt` |
| `eq:varsigma-hoelder` | proved | `Billiard3D.Table.varsigma_hoelder` |
| `lem:C2bound` | proved | `Billiard3D.StdGraph.C2bound` |
| `lem:CLT-cond` | proved | `Billiard3D.Table.Setup.cond_cls`, `Billiard3D.Table.Setup.cond_dyn`, `Billiard3D.Table.Setup.cond_cont` |
| `lem:CLT-equi` | proved | `Billiard3D.Table.Setup.equi_dyn`, `Billiard3D.Table.Setup.equi_cont` |
| `lem:CLT-thin` | proved | `Billiard3D.Table.thin_tube` |
| `lem:CLT-tube` | proved | `Billiard3D.Table.Setup.disc_tube` |
| `lem:E-images` | proved | `Billiard3D.Table.E_images` |
| `lem:aa` | proved | `Billiard3D.dpOne`, `Billiard3D.dPhiOne`, `Billiard3D.Hit.fderiv_flowOne` |
| `lem:average` | proved | `Billiard3D.Table.average_ready` |
| `lem:back` | proved | `Billiard3D.Table.piece_follows` |
| `lem:child-weight` | proved | `Billiard3D.Table.SideStep.children_weight` |
| `lem:close` | proved | `Billiard3D.Table.SchemeHyp.close` |
| `lem:collder-lemma` | proved | `Billiard3D.Hit.fderiv_colPoint` (part 1/2), `Billiard3D.Hit.fderiv_colVel` (part 2/2) |
| `lem:cones-matrices` | proved | `Billiard3D.cones_matrices`, `Billiard3D.cones_matrices_b_zero` |
| `lem:contraction` | proved | `Billiard3D.contraction` |
| `lem:counts` | proved | `Billiard3D.counts` |
| `lem:crushing` | proved | `Billiard3D.Table.crushing_law` |
| `lem:curv-gap` | proved | `Billiard3D.curv_gap` (partial), `Billiard3D.Table.curv_gap_pair` |
| `lem:curv-points` | proved | `Billiard3D.curv_points` (partial), `Billiard3D.Table.curv_points_pair` |
| `lem:cut-contribution` | proved | `Billiard3D.Table.new_boundary` |
| `lem:dir-projection` | proved | `Billiard3D.Table.dir_projection` |
| `lem:distances` | proved | `Billiard3D.distances_free` (partial), `Billiard3D.Hit.distances` (partial), `Billiard3D.ItinChain.distances` |
| `lem:domains` | proved | `Billiard3D.domains` |
| `lem:expansion` | proved | `Billiard3D.Table.expansion`, `Billiard3D.Table.ref_chart` |
| `lem:extension` | proved | `Billiard3D.Table.extension` |
| `lem:free-directions` | proved | `Billiard3D.Table.free_directions` (partial), `Billiard3D.Table.RefStep.free_directions`, `Billiard3D.Table.ChartStep.free_directions_pt` |
| `lem:graph_regularity` | proved | `Billiard3D.Table.graph_regularity` |
| `lem:grow` | proved | `Billiard3D.grow` |
| `lem:history` | proved | `Billiard3D.Table.history` |
| `lem:hole-free` | proved | `Billiard3D.holeFree_operations` |
| `lem:iso-layer` | proved | `Billiard3D.iso_layer` |
| `lem:jac-gap` | proved | `Billiard3D.jac_gap` (partial), `Billiard3D.Table.jac_gap_pair` |
| `lem:jacobian` | proved | `Billiard3D.Table.jacobian` |
| `lem:level-curves` | proved | `Billiard3D.Table.RefStep.level_curves`, `Billiard3D.Table.level_curves` (partial) |
| `lem:local-to-inf` | proved | `Billiard3D.local_to_inf` |
| `lem:logcos` | proved | `Billiard3D.Table.logcos_piece`, `Billiard3D.Table.logcos` (partial) |
| `lem:loss` | proved | `Billiard3D.loss_sets` |
| `lem:mismatch` | proved | `Billiard3D.mismatch` |
| `lem:monotone-inv` | proved | `Billiard3D.ItinChain.monotone_inv`, `Billiard3D.monotone_inv_image`, `Billiard3D.Hit.inner_state_le` (partial), `Billiard3D.Hit.monotone_inv` (partial), `Billiard3D.Table.SameItin` (partial), `Billiard3D.Table.SameItin.itinChain` (partial) |
| `lem:near-tangency` | proved | `Billiard3D.Table.near_tangency` |
| `lem:normal-map` | proved | `Billiard3D.Hit.normal_map` (partial), `Billiard3D.Table.normal_map_pair` |
| `lem:old-boundary` | proved | `Billiard3D.Table.old_boundary_colliding` (part 1/2), `Billiard3D.Table.old_boundary_free` (part 2/2) |
| `lem:one-collision` | proved | `Billiard3D.one_collision_pairs`, `Billiard3D.one_collision` (partial), `Billiard3D.taylor_state` |
| `lem:one-obstacle` | proved | `Billiard3D.Table.one_obstacle` |
| `lem:p=Bq` | proved | `Billiard3D.StdGraph.p_eq_Bq` |
| `lem:partner-exists` | proved | `Billiard3D.partner_exists` |
| `lem:partner-map` | proved | `Billiard3D.partner_map` |
| `lem:per-closing` | proved | `Billiard3D.Polygon.closing_polygon` |
| `lem:per-refl` | proved | `Billiard3D.Polygon.reflection` |
| `lem:per-shadow` | proved | `Billiard3D.Polygon.shadow_exp` |
| `lem:per-step` | proved | `Billiard3D.Polygon.step` |
| `lem:per-var` | proved | `Billiard3D.Polygon.exists_polygon` |
| `lem:periodic` | proved | `Billiard3D.Table.exists_periodic_of_double` (part 1/2), `Billiard3D.Table.exists_three_periodic_of_double` (part 2/2) |
| `lem:pers-couples` | proved | `Billiard3D.Table.couples_seq` |
| `lem:pers-second` | proved | `Billiard3D.Table.couples_dual` |
| `lem:phit_differential` | proved | `Billiard3D.projOp_comp_reflOp` (part 3/6), `Billiard3D.perpOp_comp_reflOp` (part 4/6), `Billiard3D.perpOp_comp_projOp` (part 5/6), `Billiard3D.projAdjOp_projOp_eq` (part 6/6), `Billiard3D.n_coord` (part 2/6), `Billiard3D.eta_plus` (part 1/6) |
| `lem:reg-balls` | proved | `Billiard3D.Table.RegBalls`, `Billiard3D.Table.reg_balls` |
| `lem:regular` | proved | `Billiard3D.Table.regular` |
| `lem:regular-points` | proved | `Billiard3D.Table.ready_piece` (part 2/2), `Billiard3D.Table.regular_follow` (part 1/2) |
| `lem:rotated` | proved | `Billiard3D.Table.moved_pre` (part 1/3), `Billiard3D.Table.rotated_pairs` (part 2/3), `Billiard3D.Table.exists_bdry_le` (part 3/3) |
| `lem:scheme` | proved | `Billiard3D.Table.exists_enters` (part 2/2), `Billiard3D.Table.SchemeHyp.scheme` (part 1/2) |
| `lem:secant` | proved | `Billiard3D.Hit.fm_le`, `Billiard3D.ItinChain.fm_le`, `Billiard3D.Hit.secant` |
| `lem:secant-cone` | proved | `Billiard3D.Hit.secant_cone`, `Billiard3D.secant_cone_free` |
| `lem:separation` | proved | `Billiard3D.Table.separation` (partial), `Billiard3D.Table.separation_star` |
| `lem:sing` | proved | `Billiard3D.Table.singular_sets_measure`, `Billiard3D.Table.singular_sets` (partial) |
| `lem:singularity` | proved | `Billiard3D.Table.singularity` |
| `lem:sources` | proved | `Billiard3D.sources` |
| `lem:step-exists` | proved | `Billiard3D.Table.step_exists` |
| `lem:sum-layers` | proved | `Billiard3D.sum_layers` |
| `lem:tangency-mass` | proved | `Billiard3D.tangency_mass` |
| `lem:two-fronts` | proved | `Billiard3D.Table.two_fronts` |
| `lem:two-point` | proved | `Billiard3D.Hit.two_point` (partial), `Billiard3D.Table.two_point_pair` |
| `lem:types` | proved | `Billiard3D.Table.types` |
| `lem:u-const` | proved | `Billiard3D.Table.u_const` (partial), `Billiard3D.Table.RefStep.u_const` |
| `lem:update` | proved | `Billiard3D.update_coupling` |
| `prop:W-step` | proved | `Billiard3D.Table.W_step` |
| `prop:children-densities` | proved | `Billiard3D.Table.children_densities` |
| `prop:first` | proved | `Billiard3D.first_encounter` |
| `prop:one-cut` | proved | `Billiard3D.Table.one_cut` |
| `prop:persistence` | proved | `Billiard3D.Table.persistence_initial` |
| `prop:two-families` | proved | `Billiard3D.two_families` |
| `sec:CLT` | proved | `Billiard3D.Table.DynHolderM`, `Billiard3D.Table.DynHolder` |
| `sec:pieces` | proved | `Billiard3D.Table.IsBdStar` (part 2/3), `Billiard3D.Table.children_boundary` (part 3/3), `Billiard3D.Table.curve_weight_boundary` (part 1/3) |
| `sec:proof-E` | proved | `Billiard3D.Table.exists_partition` (partial), `Billiard3D.Table.exists_innerSet` (partial), `Billiard3D.Table.equi_of_mixing_aux` |
| `sublem:tauYreg` | proved | `Billiard3D.Table.tauY_reg` |
| `thm:CLT` | proved | `Billiard3D.Table.Setup.clt_cls`, `Billiard3D.Table.clt`, `Billiard3D.Table.clt_corr`, `Billiard3D.tendsto_expSum` |
| `thm:CLT-var` | proved | `Billiard3D.Table.variance_periodic` |
| `thm:E` | proved | `Billiard3D.equi_of_mixing`, `Billiard3D.Table.equi_of_mixing_aux` |
| `thm:decay` | proved | `Billiard3D.decay_equi` |
| `thm:lorentz` | proved | `Billiard3D.Table.lorentz_clt` |
| `thm:main` | proved | `Billiard3D.exp_mixing` |
| `txt:2` | proved | `Billiard3D.Table.mu`, `Billiard3D.Table.mu_preimage_F`, `Billiard3D.Table.mem_config_iff`, `Billiard3D.Table.tau_le_of_isCol`, `Billiard3D.Table.M`, `Billiard3D.Table.post_mem_MPos`, `Billiard3D.Table.flow`, `Billiard3D.Table.flow_zero`, `Billiard3D.Table.exists_gapBound`, `Billiard3D.Table.exists_settled`, `Billiard3D.Table.exists_tau1_le`, `Billiard3D.Table.F`, `Billiard3D.Table.F_mem_MPos`, `Billiard3D.Table.GapBound.le_cTime`, `Billiard3D.Table.NCol.flow_eq`, `Billiard3D.Table.flow_add`, `Billiard3D.Table.flow_add_of_finiteHorizon`, `Billiard3D.Table`, `Billiard3D.Table.config`, `Billiard3D.Table.FiniteHorizon`, `Billiard3D.Table.tau`, `Billiard3D.Table.exists_gap`, `Billiard3D.Table.exists_uniform_horizon`, `Billiard3D.Table.sphere_subset_frontier`, `Billiard3D.Table.exists_hit`, `Billiard3D.Table.exists_tau_max`, `Billiard3D.Table.exists_tau_min'`, `Billiard3D.Table.exists_tau_min` |
| `txt:5.1` | proved | `Billiard3D.Table.Strata` (part 1/4), `Billiard3D.Table.Dc` (part 2/4), `Billiard3D.Table.Dm` (part 3/4), `Billiard3D.Table.NearTangent` (part 4/4) |
| `txt:5.2` | proved | `Billiard3D.Table.IsChild` (part 6/7), `Billiard3D.Table.Descends` (part 7/7), `Billiard3D.Table.IsStepOn` (part 1/7), `Billiard3D.Table.IsReady` (part 2/7), `Billiard3D.Table.TypeF` (part 3/7), `Billiard3D.Table.TypeT` (part 4/7), `Billiard3D.Table.TypeN` (part 5/7) |
| `txt:5.3` | proved | `Billiard3D.Table.image_graph` |
| `txt:5.4` | proved | `Billiard3D.gridSq` (part 4/5), `Billiard3D.topLayer` (part 2/5), `Billiard3D.layer` (part 3/5), `Billiard3D.Table.RefStep.straight_size` (part 5/5), `Billiard3D.Table.ref_chart` (part 1/5) |
| `txt:C.1` | proved | `Billiard3D.Polygon.Balls` (part 1/2), `Billiard3D.Polygon.Orbit` (part 2/2) |
| `txt:C.2` | proved | `Billiard3D.Table.exists_good` (part 1/3), `Billiard3D.Table.closing_lemma` (part 3/3), `Billiard3D.Table.recurrence` (part 2/3) |
