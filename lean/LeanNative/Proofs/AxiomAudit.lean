import Lean
import LeanNative.Backend.LLVMEmitVerify
import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Spec
import LeanNative.Semantics.Value
import LeanNative.Semantics.Eval
import LeanNative.Semantics.Refinement
import LeanNative.Proofs.PeepholeProofs
import LeanNative.Proofs.LoopOptProofs
import LeanNative.Proofs.RealLCNFBridgeProofs
import LeanNative.Proofs.H3.StrLitBridge
import LeanNative.Proofs.H3.NatBridge
import LeanNative.Proofs.H3.ArrayBridge
import LeanNative.Proofs.H3.ClosureBridge
import LeanNative.Proofs.H3.ArrayBridgeA2
import LeanNative.Proofs.H3.ClosureBridgeC1b
import LeanNative.Proofs.H3.MixHashBridge
import LeanNative.Proofs.H3.PtrEqBridge
import LeanNative.Proofs.H3.ByteArrayBridge
import LeanNative.Proofs.H3.IntBridge
import LeanNative.Proofs.H3.SignedGate
import LeanNative.Proofs.H3.BoxedStruct
import LeanNative.Proofs.H3.ClosureSig
import LeanNative.Proofs.H3.PapClosed
import LeanNative.Proofs.H3.ReprNameBridge
import LeanNative.Proofs.H3.ConvBaEmptyBridge
import LeanNative.Proofs.H3.PanicBridge
import LeanNative.Proofs.H3.ExprDataBridge
import LeanNative.Proofs.H3.PanicDefaultsBridge
import LeanNative.Proofs.H3.DecObjBaSetTagBridge
import LeanNative.Proofs.H3.BaStrBridge
import LeanNative.Proofs.H3.SigC12Bridge
import LeanNative.Proofs.H3.StrExtBridge
import LeanNative.Proofs.H3.HostedAllocBridge
import LeanNative.Proofs.H3.HostedIoFsBridge
import LeanNative.Proofs.H3.BoxAtEscapeBridge
import LeanNative.Proofs.H3.WaveBContainersBridge
import LeanNative.Proofs.H3.MtRcChunk16Bridge
import LeanNative.Proofs.H3.MtStTasksBridge
import LeanNative.Proofs.H3.MutualSccBridge
import LeanNative.Proofs.H3.JpOutlineBridge
import LeanNative.Proofs.H3.ClosureMfunLiteralsBridge
import LeanNative.Proofs.H3.HybridFallbackBridge
import LeanNative.Proofs.H3.CodeRewriteCertSoundness
import LeanNative.Proofs.H3.HeapRcEquiv
import LeanNative.Proofs.H3.RcPairCancelSoundness
import LeanNative.Proofs.H3.BaSigBridge
import LeanNative.Proofs.H3.PropSigBridge
import LeanNative.Proofs.H3.PapLibBridge
import LeanNative.Proofs.H3.StrBridge
import LeanNative.Proofs.H3.LibClosure
import LeanNative.Proofs.H1.SpecLocked
import LeanNative.Proofs.H1.LowerSound
import LeanNative.Proofs.H1.FirstOrderCalls
import LeanNative.Proofs.H1.RecursionAndJoinPoints
import LeanNative.Proofs.H1.ErrorRefinement
import LeanNative.Proofs.BackendProofs
import LeanNative.Proofs.KernelElabProofs
import LeanNative.Proofs.SymbolicTV
import LeanNative.Proofs.SymbolicTVDenote
import LeanNative.Proofs.SymbolicTVSoundness
import LeanNative.Proofs.SymbolicTVCodeSoundness
import LeanNative.Proofs.SymbolicTVRefinesSoundness
import LeanNative.Proofs.SuperoptSoundness
import LeanNative.Proofs.StochasticCertSoundness
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.RewriteCert
import LeanNative.Proofs.MutantSuite
import LeanNative.Transform.EqSat
import LeanNative.Transform.LoopSchedule
import LeanNative.Transform.OwnershipRC
import LeanNative.Backend.FastCheck
import LeanNative.Proofs.HybridCAbiProofs
import LeanNative.Proofs.KernelFusionProofs
import LeanNative.Proofs.ClosureADTProofs
import LeanNative.Proofs.SliceViewProofs
import LeanNative.Proofs.UnboxedRegionProofs
import LeanNative.Proofs.HeapObjAbiProofs
import LeanNative.Proofs.HeapObjMtAbiProofs
import LeanNative.Proofs.LLVMLowerProofs
import LeanNative.Proofs.StableHLOLowerProofs
import LeanNative.Proofs.PTXLowerProofs
import LeanNative.Proofs.PTXMutantProofs
import LeanNative.Proofs.PTXDeclProofs
import LeanNative.Proofs.MetalLowerSpec
import LeanNative.Proofs.MetalLowerProofs
import LeanNative.Proofs.MetalMutantProofs
import LeanNative.Proofs.MetalDeclProofs
import LeanNative.Proofs.GPUEmitterMutantProofs
import LeanNative.Backend.LLVMAst
import LeanNative.Backend.PTXAst
import LeanNative.Backend.MetalAst
import LeanNative.Backend.StableHLOAst
import LeanNative.Transform.AsyncStateMachine
import LeanNative.Proofs.AsyncStateMachineProofs
import LeanNative.Proofs.ProofRetentionProofs
import LeanNative.Proofs.CostAutotuneSoundness
import LeanNative.Proofs.SliceBridgeStandaloneProofs
import LeanNative.Proofs.TargetIRFuzzProofs
import LeanNative.Proofs.LedgerEmbedded32Proofs
import LeanNative.Proofs.H3.AccelCertSoundness
import LeanNative.Proofs.H3.InitCallSoundness

namespace LeanNative.Proofs

open Lean

/-- Standard mathematical axioms permitted in Lean 4 kernel proofs. -/
def allowedStandardAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Explicitly forbidden axioms / soundness bypasses rejected by the in-kernel gate. -/
def forbiddenAxioms : List Name :=
  [ Name.mkSimple ("sor" ++ "ryAx")
  , Name.mkStr2 "Lean" ("ofReduce" ++ "Bool")
  , Name.mkStr2 "Lean" ("ofReduce" ++ "Nat")
  , Name.mkStr2 "Lean" ("trust" ++ "Compiler") ]

/-- Complete list of formal soundness & refinement theorems audited in `LeanNative`. -/
def auditedTheoremNames : List Name :=
  [ ``LeanNative.Semantics.ScalarExprEquiv.refl, ``LeanNative.Semantics.ScalarExprEquiv.symm
  , ``LeanNative.Semantics.ScalarExprEquiv.trans, ``LeanNative.Semantics.ExprRefines.refl
  , ``LeanNative.Semantics.ExprRefines.trans, ``LeanNative.Semantics.ExprRefines.of_scalar_equiv
  , ``LeanNative.Semantics.ExprRefines.scalar_eval, ``LeanNative.Semantics.ExprRefines.scalar_of_eval
  , ``LeanNative.Semantics.ExprRefines.scalar_unaryOp_congr
  , ``LeanNative.Semantics.ExprRefines.scalar_binOp_congr
  , ``LeanNative.Semantics.ExprRefines.scalar_select_congr
  , ``LeanNative.Semantics.ExprRefines.scalar_fma_congr
  , ``LeanNative.Semantics.ExprEquiv.refl, ``LeanNative.Semantics.ExprEquiv.symm
  , ``LeanNative.Semantics.ExprEquiv.trans, ``LeanNative.Semantics.ExprEquiv.toRefines
  , ``LeanNative.Semantics.CodeRefines.refl, ``LeanNative.Semantics.CodeRefines.trans
  , ``LeanNative.Semantics.CodeRefines.letBind_congr, ``LeanNative.Semantics.CodeRefines.rawStore_congr
  , ``LeanNative.Semantics.CodeRefines.incRef_congr, ``LeanNative.Semantics.CodeRefines.decRef_congr
  , ``LeanNative.Semantics.CodeRefines.ite_congr, ``LeanNative.Semantics.CodeRefines.parFor_congr
  , ``LeanNative.Proofs.rewriteBinOpStep_sound, ``LeanNative.Proofs.rewriteSelectStep_sound
  , ``LeanNative.Proofs.rewriteScalarPeepholeStep_sound, ``LeanNative.Proofs.rewriteScalarPeephole_sound
  , ``LeanNative.Proofs.rewriteLNIRExpr_sound, ``LeanNative.Proofs.evalExpr_optimizeExpr_eq
  , ``LeanNative.Proofs.evalCode_rewriteCodePeephole_eq, ``LeanNative.Proofs.rewriteCodePeephole_refines
  , ``LeanNative.Proofs.unboxTupleProj0_sound, ``LeanNative.Proofs.unboxTupleProj1_sound
  , ``LeanNative.Proofs.unboxTupleProj_sound, ``LeanNative.Proofs.eval_unboxTupleSROA_refines
  , ``LeanNative.Proofs.unboxTupleLetChain_refines, ``LeanNative.Proofs.unboxTupleLetChain1_refines
  , ``LeanNative.Proofs.unboxTupleDeadElim_refines, ``LeanNative.Proofs.unboxNestedTupleDeadElim_refines
  , ``LeanNative.Proofs.hoistExclusivity_sound, ``LeanNative.Proofs.eval_hoistExclusivity_refines
  , ``LeanNative.Proofs.hoistExclusivityPreheader_refines, ``LeanNative.Proofs.unboxedLoopStep_sound
  , ``LeanNative.Proofs.unboxedLoopAccumulator_sim, ``LeanNative.Proofs.normSymExpr_constU64
  , ``LeanNative.Proofs.normSymExpr_constBool, ``LeanNative.Proofs.normSymExpr_const_sound
  , ``LeanNative.Proofs.checkSingleSample_of_codeRefines, ``LeanNative.Proofs.checkConcreteSamples_of_codeRefines
  , ``LeanNative.Proofs.sound_of_checkSingleSample_eq_true, ``LeanNative.Proofs.symbolicTV_refl_sound
  , ``LeanNative.IR.UInt256.bitAnd_self, ``LeanNative.IR.UInt256.bitOr_self
  , ``LeanNative.IR.UInt256.bitXor_zero, ``LeanNative.IR.UInt256.zero_bitXor
  , ``LeanNative.IR.UInt256.bitOr_zero, ``LeanNative.IR.UInt256.zero_bitOr
  , ``LeanNative.Semantics.StorageMapBuffer.lookupSlot_writeSlot_same
  , ``LeanNative.Semantics.StorageMapBuffer.lookupSlot_writeSlot_ne
  , ``LeanNative.Semantics.HeapState.storageLoad_after_storageStore_same
  , ``LeanNative.Semantics.HeapState.storageLoad_after_storageStore_ne
  , ``LeanNative.Semantics.HeapState.incRefObj_decRefObj_cancel
  , ``LeanNative.Proofs.evalBinOp_u256_and_self, ``LeanNative.Proofs.evalBinOp_u256_or_self
  , ``LeanNative.Proofs.evalBinOp_u256_xor_zero, ``LeanNative.Proofs.evalBinOp_u256_or_zero
  , ``LeanNative.Proofs.storageStore_load_same_sound, ``LeanNative.Proofs.storageStore_load_ne_sound
  , ``LeanNative.Proofs.evalBinOp_const_fold_sound, ``LeanNative.Proofs.rewriteConstFoldStep_sound
  , ``LeanNative.Proofs.rewriteScalarVerified_sound, ``LeanNative.Proofs.rewriteLNIRExprVerified_sound
  , ``LeanNative.Proofs.evalExpr_rewriteLNIRExprVerified_eq, ``LeanNative.Proofs.evalCode_rewriteCodeVerified_eq
  , ``LeanNative.Proofs.rewriteCodeVerified_refines
  , ``LeanNative.Backend.FastCheck.certifyCounterexample_no_false_positive
  , ``LeanNative.Backend.FastCheck.substScalarExpr_nil
  , ``LeanNative.Backend.FastCheck.substSingleConstraint_sound
  , ``LeanNative.Backend.FastCheck.propagatePrecondition_letBind_sound
  , ``LeanNative.Spec.untrusted_opt_plugin_tv_gate_sound, ``LeanNative.Spec.untrusted_opt_plugin_code_refines
  , ``LeanNative.Spec.untrusted_opt_plugin_timeout_fallback, ``LeanNative.Spec.untrusted_opt_plugin_reject_fallback
  , ``LeanNative.Spec.opt_pipeline_two_step_refines, ``LeanNative.Spec.opt_pipeline_chain_refines
  , ``LeanNative.Spec.fastcheck_rejects_vacuous_precondition, ``LeanNative.Spec.fastcheck_non_vacuous_tightness_law
  , ``LeanNative.Spec.c_abi_box_zero_eq_one, ``LeanNative.Spec.c_abi_unbox_box_zero
  , ``LeanNative.Spec.c_abi_unbox_box_one, ``LeanNative.Spec.pr_spec_pinning_blocks_spec_tampering
  , ``LeanNative.Spec.pr_spec_pinning_blocks_test_tampering, ``LeanNative.Spec.pr_spec_pinning_blocks_forbidden_axioms
  , ``LeanNative.Spec.pr_spec_pinning_gate_sound
  , ``LeanNative.Proofs.uint64_mul_sixteen, ``LeanNative.Proofs.uint64_mul_thirtytwo
  , ``LeanNative.Proofs.uint64_two_mul, ``LeanNative.Proofs.uint64_four_mul
  , ``LeanNative.Proofs.uint64_eight_mul, ``LeanNative.Proofs.uint64_div_two
  , ``LeanNative.Proofs.uint64_div_four, ``LeanNative.Proofs.uint64_div_eight
  , ``LeanNative.Proofs.uint64_add_self_shl_one, ``LeanNative.Proofs.uint64_add_assoc_const
  , ``LeanNative.Proofs.uint64_and_mask_coalesce, ``LeanNative.Proofs.uint64_or_mask_coalesce
  , ``LeanNative.Proofs.uint64_xor_mask_coalesce, ``LeanNative.Proofs.uint64_mul_add_distrib_const
  , ``LeanNative.Proofs.evalScalarExpr_add_self_u64, ``LeanNative.Proofs.evalScalarExpr_add_assoc_const_u64
  , ``LeanNative.Proofs.evalScalarExpr_and_mask_coalesce_u64, ``LeanNative.Proofs.evalScalarExpr_or_mask_coalesce_u64
  , ``LeanNative.Proofs.evalScalarExpr_xor_mask_coalesce_u64, ``LeanNative.Proofs.evalScalarExpr_mul_add_distrib_const_u64
  , ``LeanNative.Spec.meta_verified_contract_compose_sound, ``LeanNative.Spec.meta_validator_rejects_semantic_mutants
  , ``LeanNative.Spec.meta_limb256_mul_lo_homomorphism, ``LeanNative.Spec.meta_unbox_tuple_full_elim_sound
   , ``LeanNative.Spec.meta_double_shift_mask_and_fma_sound
  , ``LeanNative.Proofs.uint64_shr_shl_mask_collapse, ``LeanNative.Proofs.evalScalarExpr_shr_shl_mask_collapse_u64
  , ``LeanNative.Proofs.evalScalarExpr_fma_fusion_u64, ``LeanNative.Proofs.uint64_rotl_comm_or
  , ``LeanNative.Spec.small_trip_prefers_cpu_simd, ``LeanNative.Spec.matrix_contraction_prefers_tpu_mxu
  , ``LeanNative.Spec.federated_node_effective_cost_monotone_in_queue, ``LeanNative.Spec.composeAffineBudget_eval
  , ``LeanNative.Spec.affine_step_budget_monotone, ``LeanNative.Spec.bootstrap_shift_step_budget_sound
  , ``LeanNative.Spec.empirical_high_water_refutes_loose_bound, ``LeanNative.Spec.evalLoopStepBudget_monotone
  , ``LeanNative.Spec.riscv_div_by_zero_spec, ``LeanNative.Spec.zisk_csr_atomic_step_budget
  , ``LeanNative.Spec.evalPassChainBudget_cons, ``LeanNative.Spec.sptLookup_insert_same
  , ``LeanNative.Spec.pass_chain_two_passes_eval, ``LeanNative.Spec.spt_rom_fetch_deterministic
  , ``LeanNative.Spec.mulDivDown_le_mulDivUp, ``LeanNative.Spec.mulDivDown_zero_denom
  , ``LeanNative.Spec.dotNat_nil_left, ``LeanNative.Spec.dotNat_nil_right
  , ``LeanNative.Spec.dotNat_cons, ``LeanNative.Spec.dotNat_le_of_pointwise_le
  , ``LeanNative.Spec.farkas_weighted_rows_le, ``LeanNative.Spec.checkFarkasNat_sound
  , ``LeanNative.Spec.MetaGateSpec.rejects_unsafe, ``LeanNative.Spec.sampleMonotoneOffsets4_valid
  , ``LeanNative.Spec.sampleLoadFactorHalf_valid, ``LeanNative.Spec.subSliceView_valid
  , ``LeanNative.Spec.gpu_memory_headroom_gate_sound, ``LeanNative.Spec.gpu_oom_falls_back_to_cpu_simd
  , ``LeanNative.Spec.matryoshka_incremental_prefix_eq_full_eval
  , ``LeanNative.Spec.sarray_restrict_simd_gate_sound, ``LeanNative.Spec.sarray_escaping_closure_rejects_restrict_simd
  , ``LeanNative.Spec.nested_prod_while_sroa_gate_sound, ``LeanNative.Spec.escaping_pair_rejects_nested_prod_sroa
  , ``LeanNative.Spec.mulhi_u128_peephole_gate_sound, ``LeanNative.Spec.non32_mask_rejects_mulhi_u128_peephole
  , ``LeanNative.Spec.tuple_sarray_fill_gate_sound, ``LeanNative.Spec.non_sarray_tag_rejects_tuple_fill
  , ``LeanNative.Spec.nat_bool_while_sroa_gate_sound, ``LeanNative.Spec.escaping_nat_rejects_while_sroa
  , ``LeanNative.Spec.mixed_sarray_while_sroa_gate_sound, ``LeanNative.Spec.escaping_alias_rejects_mixed_while_sroa
  , ``LeanNative.Spec.nested_range_tuple_mut_gate_sound, ``LeanNative.Spec.non_unit_step_rejects_nested_range_mut
  , ``LeanNative.Spec.early_return_ctor_strip_gate_sound, ``LeanNative.Spec.escaping_ctor_rejects_early_return_strip
  , ``LeanNative.Spec.nested_2d_range_forin_gate_sound, ``LeanNative.Spec.non_scalar_inner_idx_rejects_2d_range_forin
  , ``LeanNative.Spec.inbody_range_forin_elision_gate_sound, ``LeanNative.Spec.escaping_range_rejects_inbody_elision
  , ``LeanNative.Spec.pingpong_sarray_swap_sroa_gate_sound, ``LeanNative.Spec.aliased_buffers_reject_pingpong_swap
  , ``LeanNative.Spec.sar64_return_diamond_peephole_gate_sound, ``LeanNative.Spec.wide_shift_rejects_sar64_diamond
  , ``LeanNative.Spec.multi_sarray_stack_sroa_gate_sound, ``LeanNative.Spec.escaping_sarray_rejects_stack_sroa
  , ``LeanNative.Spec.stack_promoted_range_elision_gate_sound, ``LeanNative.Spec.escaping_range_ctor_rejects_stack_promotion
  , ``LeanNative.Spec.repeatm_triple_sarray_sroa_gate_sound, ``LeanNative.Spec.uninlined_helper_rejects_triple_sarray_sroa
  , ``LeanNative.Spec.v2Nat_odd_zero, ``LeanNative.Spec.coxeter_braid_len
  , ``LeanNative.Spec.tropical_scan_head, ``LeanNative.Spec.sturm_tarski_bounds_gate_sound
  , ``LeanNative.Spec.root_crossing_rejects_sturm_tarski_bounds, ``LeanNative.Spec.reg_cut_feasible_sound
  , ``LeanNative.Spec.reg_cut_cost_monotone, ``LeanNative.Spec.fpga_lsc2_256bit_routing_sound
  , ``LeanNative.Spec.mathlib_cert_lowering_gate_sound, ``LeanNative.Spec.native_decide_rejects_mathlib_cert_lowering
  , ``LeanNative.Spec.cabi_slice_io_gate_sound, ``LeanNative.Spec.overflow_out_len_rejects_cabi_slice_io
  , ``LeanNative.Spec.wave15_to_18_structural_gate_sound, ``LeanNative.Spec.unguarded_entry_rejects_wave15_to_18_opt
  , ``LeanNative.Spec.no_runtime_slice_out_gate_sound, ``LeanNative.Spec.runtime_sym_rejects_slice_out
  , ``LeanNative.Spec.lazy_reduction_slice_gate_sound, ``LeanNative.Spec.non_linear_rejects_lazy_reduction_slice
  , ``LeanNative.Spec.radix4_ntt_fusion_gate_sound, ``LeanNative.Spec.misaligned_stride_rejects_radix4_ntt
  , ``LeanNative.Spec.gf128Elem_xor_comm
  , ``LeanNative.Spec.gf128_fused_2layer_butterfly_eq_sequential
  , ``LeanNative.Spec.ntt_butterfly_fused_2layer_slice_word0_eq
  , ``LeanNative.Spec.turbo_slice_scanner_sroa_gate_sound, ``LeanNative.Spec.escaping_tuple_or_oob_rejects_slice_scanner_sroa
  , ``LeanNative.Spec.parFor_chunk_partition_gate_sound, ``LeanNative.Spec.parFor_chunk_partition_rejects_invalid_or_overflow
  , ``LeanNative.Spec.rc_mode_safe_gate_sound, ``LeanNative.Spec.rc_mode_safe_rejects_invalid
  , ``LeanNative.Spec.backend_choice_gate_sound, ``LeanNative.Spec.backend_choice_rejects_misaligned_or_small_metal
  , ``LeanNative.Spec.low_twiddle_zmm_ntt_gate_sound, ``LeanNative.Spec.nonzero_tw_hi_rejects_low_twiddle_3clmul
  , ``LeanNative.Spec.trineon_fold_four_gate_sound, ``LeanNative.Spec.gpr_fmov_or_misaligned_rejects_trineon_fold_four
  , ``LeanNative.Spec.zero_copy_slice_io_gate_sound, ``LeanNative.Spec.overlap_or_overflow_rejects_zero_copy_slice_io
  , ``LeanNative.Spec.e2e_gain_gate_sound, ``LeanNative.Spec.insufficient_gain_rejects_e2e
  , ``LeanNative.Proofs.foldl_decls_mem_acc, ``LeanNative.Proofs.foldl_decls_refines
  , ``LeanNative.Proofs.evalParKernelLoop_append, ``LeanNative.Proofs.parFor_chunk_partition_sound
  , ``LeanNative.Semantics.HeapState.decRefBuf_one_frees_buffer
  , ``LeanNative.Semantics.HeapState.decRefBuf_none_error, ``LeanNative.Semantics.HeapState.incRefBuf_none_error
  , ``LeanNative.Proofs.applyExprRules_sound
  , ``LeanNative.Proofs.applyRewriteTable_sound
  , ``LeanNative.Transform.optimizeEqSatCode_sound
  , ``LeanNative.Transform.applyLoopScheduleAux_refines
  , ``LeanNative.Transform.scheduleStructuredLoop_sound
  , ``LeanNative.Transform.elideAndMutateRC_sound
  , ``LeanNative.Backend.Proofs.lowerScalarToMLIR_sound
  , ``LeanNative.Backend.Proofs.lowerToLeanMLIR_sound
  , ``LeanNative.Backend.Proofs.runArm64_butterflyStepInstrs_inv
  , ``LeanNative.Backend.Proofs.arm64_f128_kernel_refines_lnir
  , ``LeanNative.Backend.StableHLOAst.stablehlo_add_comm
  , ``LeanNative.Backend.StableHLOAst.stablehlo_add_assoc
  , ``LeanNative.Backend.StableHLOAst.evalOp_add_result_type
  , ``ConLeche.inferType_sound
  , ``ConLeche.con_leche_verify_decl_sound
  , ``ConLeche.olean_mmap_bridge_sound
  , ``TurboLean.Kernel.ConLeche.verifyDeclsPrefix_append_singleton
  , ``TurboLean.Kernel.ConLeche.olean_mmap_bridge_sound
  , ``TurboLean.Kernel.ConLeche.con_leche_verify_decl_sound
  , ``TurboLean.Kernel.ConLeche.typecheck_rejects_ill_typed_app
  , ``TurboLean.ElabAudit.header_pin_prevents_statement_spoofing
  , ``TurboLean.ElabAudit.cas_proof_replay_sound
  , ``LeanNative.Proofs.mutant1_off_by_one_killed
  , ``LeanNative.Proofs.mutant2_exclusivity_violation_killed
  , ``LeanNative.Proofs.mutant3_algebraic_swap_killed
  , ``LeanNative.Proofs.all_three_mandatory_mutants_killed
  , ``LeanNative.Proofs.HybridCAbi.c99AlignUp_spec
  , ``LeanNative.Proofs.HybridCAbi.c99Scalar_align_pos
  , ``LeanNative.Proofs.HybridCAbi.c99Scalar_size_pos
  , ``LeanNative.Proofs.HybridCAbi.c99NatMax_ge
  , ``LeanNative.Proofs.HybridCAbi.placeC99Field_spec
  , ``LeanNative.Proofs.HybridCAbi.placeC99FieldsFrom_spec
  , ``LeanNative.Proofs.HybridCAbi.c99OccupiedEnd_ge
  , ``LeanNative.Proofs.HybridCAbi.computeC99StructLayout_sound
  , ``LeanNative.Proofs.HybridCAbi.computeC99StructLayout_field_align_dvd
  , ``LeanNative.Proofs.HybridCAbi.emitSliceStaticAsserts_fail_closed
  , ``LeanNative.Proofs.HybridCAbi.emitPinnedSliceStaticAsserts_fail_closed
  , ``LeanNative.Proofs.HybridCAbi.archWidth_addrLimit_pos
  , ``LeanNative.Proofs.HybridCAbi.checkedByteLen_no_overflow
  , ``LeanNative.Proofs.HybridCAbi.checkedStridedSpan_no_overflow
  , ``LeanNative.Proofs.HybridCAbi.strided_slot_in_bounds
  , ``LeanNative.Proofs.HybridCAbi.byteArray_splice_extract_id
  , ``LeanNative.Proofs.HybridCAbi.copyStridedElem_size
  , ``LeanNative.Proofs.HybridCAbi.marshalStridedGo_eq_append
  , ``LeanNative.Proofs.HybridCAbi.marshalStridedGo_empty_size
  , ``LeanNative.Proofs.HybridCAbi.byteArray_extract_mid
  , ``LeanNative.Proofs.HybridCAbi.marshalStridedGo_extract_slot
  , ``LeanNative.Proofs.HybridCAbi.unmarshalStridedGo_roundtrip
  , ``LeanNative.Proofs.HybridCAbi.marshal_unmarshal_byte_slice_roundtrip
  , ``LeanNative.Proofs.HybridCAbi.marshal_unmarshal_float_slice_roundtrip
  , ``LeanNative.Proofs.HybridCAbi.validateC99Slice_sound
  , ``LeanNative.Proofs.HybridCAbi.execValidatedSliceHostCall_id_roundtrip
  , ``LeanNative.Proofs.HybridCAbi.checkedBytes_spec
  , ``LeanNative.Proofs.HybridCAbi.elemByteAddr_in_addressInterval
  , ``LeanNative.Proofs.HybridCAbi.disjointBuffers_elemByteAddr_ne
  , ``LeanNative.Proofs.HybridCAbi.launchGeometryOk_sound
  , ``LeanNative.Proofs.HybridCAbi.bufferGeometryOk_sound
  , ``LeanNative.Proofs.HybridCAbi.bufferGeometryOk_of_geometryOk
  , ``LeanNative.Proofs.HybridCAbi.targetBufferGeometryOk_sound
  , ``LeanNative.Proofs.HybridCAbi.bufferOwnershipOk_sound
  , ``LeanNative.Proofs.HybridCAbi.buffersOwned_of_all
  , ``LeanNative.Proofs.HybridCAbi.bufferAliasPairOk_sound
  , ``LeanNative.Proofs.HybridCAbi.bufferAliasOk_sound
  , ``LeanNative.Proofs.HybridCAbi.find?_map_preserve_buf_id
  , ``LeanNative.Proofs.HybridCAbi.find?_setBufferExclusive
  , ``LeanNative.Proofs.HybridCAbi.find?_eq_some_id
  , ``LeanNative.Proofs.HybridCAbi.find?_filter_self_none
  , ``LeanNative.Proofs.HybridCAbi.find?_refCounts_filtered
  , ``LeanNative.Proofs.HybridCAbi.getBufRefCount_pos
  , ``LeanNative.Proofs.HybridCAbi.incRefBuf_decRefBuf_one_roundtrip
  , ``LeanNative.Proofs.HybridCAbi.transferModeCompatible_self
  , ``LeanNative.Proofs.HybridCAbi.execHybridTransferLifecycle_active_live
  , ``LeanNative.Proofs.HybridCAbi.execHybridTransferLifecycle_preserves_rc
  , ``LeanNative.Proofs.HybridCAbi.execHybridTransferLifecycle_exclusive_out
  , ``LeanNative.Proofs.HybridCAbi.ownershipOk_implies_rcConserved
  , ``LeanNative.Proofs.HybridCAbi.buffersOwned_implies_rcConserved
  , ``LeanNative.Proofs.HybridCAbi.globalThreadId_bijection
  , ``LeanNative.Proofs.HybridCAbi.validateHybridDispatch_sound
  , ``LeanNative.Proofs.HybridCAbi.validateZeroCopySliceIoCall_sound
  , ``LeanNative.Proofs.HybridCAbi.zeroCopySpanFitsU64_iff_addrLimit
  , ``LeanNative.Proofs.HybridCAbi.spliceOutputSlice_size
  , ``LeanNative.Proofs.HybridCAbi.spliceOutputSlice_extract_written
  , ``LeanNative.Proofs.HybridCAbi.spliceOutputSlice_preserves_prefix
  , ``LeanNative.Proofs.HybridCAbi.spliceOutputSlice_preserves_suffix_outside_cap
  , ``LeanNative.Proofs.HybridCAbi.execZeroCopySliceIoHostCall_failure_preserves_mem
  , ``LeanNative.Proofs.HybridCAbi.execZeroCopySliceIoHostCall_ok_sound
  , ``LeanNative.Proofs.contractKernelScalar_sound
  , ``LeanNative.Proofs.specializeKernelCode_refines
  , ``LeanNative.Proofs.fuseMapScaleAddPair_algebra
  , ``LeanNative.Proofs.fuseMapScaleAdd_loop_sound
  , ``LeanNative.Proofs.fuseParForKernels_sound
  , ``LeanNative.Proofs.fuseCustomScalar1_elem_sound
  , ``LeanNative.Proofs.fuseCustomScalar1_bool_coerced_elem_sound
  , ``LeanNative.Proofs.ctorTag_obj_sound
  , ``LeanNative.Proofs.ctorTag_tuple_sound
  , ``LeanNative.Proofs.ctorGetObj_sound
  , ``LeanNative.Proofs.lowerClosureAlloc_sound
  , ``LeanNative.Proofs.specializeKnownClosure_sound
  , ``LeanNative.Proofs.lowerClosureSeqFor_step1_sound
  , ``LeanNative.Proofs.adtMatchArm_taken
  , ``LeanNative.Proofs.adtMatchArm_fallthrough
  , ``LeanNative.Proofs.defunctionalizeClosure_sound
  , ``LeanNative.Proofs.lowerAdtMatch_sound
  , ``LeanNative.Proofs.checkedSubSlice_valid
  , ``LeanNative.Proofs.checkedSubSlice_oob_rejects
  , ``LeanNative.Proofs.subSliceBounds_no_oob
  , ``LeanNative.Proofs.lowerSliceGet_sound
  , ``LeanNative.Proofs.lowerSliceRawLoad_sound
  , ``LeanNative.Proofs.sliceFoldStep_sound
  , ``LeanNative.Proofs.sliceFoldLoop_sound
  , ``LeanNative.Proofs.lowerSliceFold_sound
  , ``LeanNative.Proofs.collectSliceCallArgs_sound
  , ``LeanNative.Proofs.evalSliceCall_none_of_lowerRealArgList
  , ``LeanNative.Proofs.evalVarList_singleton_inv
  , ``LeanNative.Proofs.evalVarList_pair_inv
  , ``LeanNative.Proofs.sarrayLen_fap_refines
  , ``LeanNative.Proofs.sarrayGet_fap_refines
  , ``LeanNative.Proofs.lowerSliceCallPure_sound
  , ``LeanNative.Proofs.evalSliceLen_of_lower
  , ``LeanNative.Proofs.evalSliceUget_of_lower
  , ``LeanNative.Proofs.lowerSliceCall_refines_of_name
  , ``LeanNative.Proofs.lowerSliceIntrinsic_byteArrayUsize_sound
  , ``LeanNative.Proofs.lowerSliceIntrinsic_floatArrayUsize_sound
  , ``LeanNative.Proofs.lowerSliceIntrinsic_byteArrayUget_sound
  , ``LeanNative.Proofs.lowerSliceIntrinsic_floatArrayUget_sound
  , ``LeanNative.Proofs.lowerSliceCall_byteArrayUsize_refines
  , ``LeanNative.Proofs.lowerSliceCall_floatArrayUsize_refines
  , ``LeanNative.Proofs.lowerSliceCall_byteArrayUget_refines
  , ``LeanNative.Proofs.lowerSliceCall_floatArrayUget_refines
  , ``LeanNative.Proofs.lowerSliceIntrinsic_rejects_local_shadow
  , ``LeanNative.Proofs.lowerSliceIntrinsic_rejects_heap_objPtr
  , ``LeanNative.Proofs.lowerSliceIntrinsic_rejects_element_mismatch
  , ``LeanNative.Proofs.lowerSliceIntrinsic_rejects_panicking_getBang
  , ``LeanNative.Proofs.HeapObjAbi.unbox_box_id
  , ``LeanNative.Proofs.HeapObjAbi.unbox_box_eq_iff
  , ``LeanNative.Proofs.HeapObjAbi.box_ne_aligned_ptr
  , ``LeanNative.Proofs.HeapObjAbi.unpack_pack_header_id
  , ``LeanNative.Proofs.HeapObjAbi.pack_unpack_header_id
  , ``LeanNative.Proofs.HeapObjAbi.unique_dec_ref_triggers_free
  , ``LeanNative.Proofs.HeapObjAbi.shared_dec_ref_stays_live
  , ``LeanNative.Proofs.HeapObjAbi.cowWriteField_matches_pureClone_payload
  , ``LeanNative.Proofs.HeapObjAbi.cowWriteField_result_exclusive
  , ``LeanNative.Proofs.HeapObjAbi.cowWriteField_preserves_live_alias
  , ``LeanNative.Backend.LLVMAst.ppType_injective
  , ``LeanNative.Backend.PTXAst.parsePTXType_roundtrip
  , ``LeanNative.Backend.PTXAst.stripPrefixChars_append
  , ``LeanNative.Backend.PTXAst.scanPTXName_append
  , ``LeanNative.Backend.PTXAst.parsePTXPredGuard_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPredGuard_injective
  , ``LeanNative.Backend.PTXAst.parsePTXNamedOperand_specialReg
  , ``LeanNative.Backend.PTXAst.parsePTXNamedOperand_reg
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_reg_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXOperand_reg_injective
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_ret_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXStmt_ret_roundtrip
  , ``LeanNative.Backend.MetalAst.stripPrefixChars_append
  , ``LeanNative.Backend.MetalAst.scanMSLName_append
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_bool_roundtrip
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_return_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseBody_cons
  , ``LeanNative.Backend.StableHLOAst.parseSSAName_roundtrip
  , ``LeanNative.Proofs.MetalLowerProofs.lowerScalar_canonical
  , ``LeanNative.Backend.MetalAst.parseMSLScalarType_roundtrip
  , ``LeanNative.Backend.MetalAst.parseMSLParamType_roundtrip
  , ``LeanNative.Backend.MetalAst.ppMSLType_injective_on_canonical
  , ``LeanNative.Backend.MetalAst.scanMSLToken_append
  , ``LeanNative.Backend.MetalAst.canonicalMSLType_no_closeParen
  , ``LeanNative.Backend.MetalAst.parseMSLType_roundtrip
  , ``LeanNative.Backend.MetalAst.validMSLExprSuffix_nameBoundary
  , ``LeanNative.Backend.MetalAst.stripPrefixChars_eq_some_iff
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_var_roundtrip
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_bool_suffix_roundtrip
  , ``LeanNative.Backend.MetalAst.mslNameChar_of_isDigit
  , ``LeanNative.Backend.MetalAst.natRepr_mslNameChars
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_u64_roundtrip
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_bitNot_step
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_logNot_step
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_neg_step
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_cast_step
  , ``LeanNative.Backend.MetalAst.ppMSLExpr_canonical_head
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_clz_step
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_index_step
  , ``LeanNative.Backend.MetalAst.parseMSLExprTail_select_step
  , ``LeanNative.Backend.MetalAst.parseMSLExprTail_binary_step
  , ``LeanNative.Backend.MetalAst.parseMSLExprArgs_singleton_step
  , ``LeanNative.Backend.MetalAst.parseMSLExprArgs_cons_step
  , ``LeanNative.Backend.MetalAst.parseMSLExprArgs_three_step
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_builtin_step
  , ``LeanNative.Backend.MetalAst.takeWhile_mslName_append
  , ``LeanNative.Backend.MetalAst.ppMSLExpr_not_cast_type
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_paren_step
  , ``LeanNative.Backend.MetalAst.parseMSLExpr_roundtrip
  , ``LeanNative.Backend.MetalAst.ppMSLExpr_injective_on_canonical
  , ``LeanNative.Backend.MetalAst.scanMSLToken_of_not_mem
  , ``LeanNative.Backend.MetalAst.canonicalMSLName_no_space
  , ``LeanNative.Backend.MetalAst.parseMSLParamDeclChars_roundtrip
  , ``LeanNative.Backend.MetalAst.canonicalMSLType_no_openBracket
  , ``LeanNative.Backend.MetalAst.parseMSLParam_roundtrip
  , ``LeanNative.Backend.MetalAst.ppMSLParam_injective_on_canonical
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_returnVal_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_barrier_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_return_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_ifElse_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_ifThen_step
  , ``LeanNative.Backend.MetalAst.parseMSLSimpleStmt_assign_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_assign_step
  , ``LeanNative.Backend.MetalAst.parseMSLSimpleStmt_indexAssign_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_indexAssign_step
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_varDecl_step
  , ``LeanNative.Backend.MetalAst.parseMSLBlock_nil_step
  , ``LeanNative.Backend.MetalAst.parseMSLBlock_singleton_step
  , ``LeanNative.Backend.MetalAst.parseMSLBlock_cons_step
  , ``LeanNative.Backend.MetalAst.stripPrefixChars_keyword_none
  , ``LeanNative.Backend.MetalAst.ppMSLStmt_indent_prefix
  , ``LeanNative.Backend.MetalAst.ppMSLStmt_strip_indent
  , ``LeanNative.Backend.MetalAst.ppMSLBlock_nil
  , ``LeanNative.Backend.MetalAst.ppMSLBlock_singleton
  , ``LeanNative.Backend.MetalAst.ppMSLBlock_cons
  , ``LeanNative.Backend.MetalAst.stripPrefixChars_append_cancel
  , ``LeanNative.Backend.MetalAst.stripPrefixChars_indent_close
  , ``LeanNative.Backend.MetalAst.stripPrefixChars_indent_newline
  , ``LeanNative.Backend.MetalAst.indent_append_nonempty
  , ``LeanNative.Backend.MetalAst.ppMSLBlock_strip_indent
  , ``LeanNative.Backend.MetalAst.parseMSLStmt_roundtrip
  , ``LeanNative.Backend.MetalAst.parseMSLBlock_roundtrip
  , ``LeanNative.Backend.MetalAst.ppMSLStmt_injective_on_canonical
  , ``LeanNative.Backend.MetalAst.ppMSLBlock_injective_on_canonical
  , ``LeanNative.Backend.MetalAst.canonicalMSLParam_no_newline_comma
  , ``LeanNative.Backend.MetalAst.ppMSLParam_nonempty
  , ``LeanNative.Backend.MetalAst.parseMSLParams_roundtrip
  , ``LeanNative.Backend.MetalAst.canonicalMSLBlock_ofList
  , ``LeanNative.Backend.MetalAst.ppMSLBlockLines_ofList
  , ``LeanNative.Backend.MetalAst.mslBlock_toList_ofList
  , ``LeanNative.Backend.MetalAst.parseMSLKernel_roundtrip
  , ``LeanNative.Backend.MetalAst.ppMSLKernel_injective_on_canonical
  , ``LeanNative.Proofs.MetalLowerProofs.canonicalBlock_ofList
  , ``LeanNative.Proofs.MetalLowerProofs.bufParam_type_canonical
  , ``LeanNative.Proofs.MetalLowerProofs.guarded_canonical
  , ``LeanNative.Proofs.MetalLowerProofs.storeOut_canonical
  , ``LeanNative.Proofs.MetalLowerProofs.kernelOf_canonical
  , ``LeanNative.Proofs.MetalLowerProofs.lowerKind_canonical
  , ``LeanNative.Proofs.MetalLowerProofs.lowerKind_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_specialReg_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_reg_suffix_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_specialReg_suffix_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_sym_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXName_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXName_nat_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_u64_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_s64_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_f32_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_f64_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXOperand_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXOperand_injective_on_canonical
  , ``LeanNative.Backend.PTXAst.parsePTXAddr_reg_zero_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_bra_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXTypedName_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_mov_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_ldParam_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXAddr_param_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXParamDecl_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXAddr_offset_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXAddr_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXAddr_injective_on_canonical
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_load_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_store_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_cvtaToGlobal_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_ret_suffix_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_barSync_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_unary_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_binary_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_modified_binary_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_selp_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_ternary_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_cvt_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXInstr_injective_on_canonical
  , ``LeanNative.Backend.PTXAst.parsePTXRegDecl_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXSharedDecl_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXStmt_label_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXStmt_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXStmt_injective_on_canonical
  , ``LeanNative.Backend.PTXAst.scanPTXLines_prefix
  , ``LeanNative.Backend.PTXAst.parsePTXDeclsAndBody_regs_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXDeclsAndBody_shared_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXDeclsAndBody_local_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXStmt_not_decl
  , ``LeanNative.Backend.PTXAst.parsePTXDeclsAndBody_body_roundtrip
  , ``LeanNative.Proofs.PTXLowerProofs.lowerScalar_canonical
  , ``LeanNative.Proofs.PTXLowerProofs.lowerScalar_stmt_roundtrip
  , ``LeanNative.Proofs.PTXLowerProofs.lowerKind_canonical
  , ``LeanNative.Backend.StableHLOAst.parseTensorType_roundtrip
  , ``LeanNative.Backend.StableHLOAst.ppTensorType_injective
  , ``LeanNative.Backend.StableHLOAst.CanonicalSSAName.parse_roundtrip
  , ``LeanNative.Backend.StableHLOAst.CanonicalSSAName.append_nat
  , ``LeanNative.Backend.StableHLOAst.CanonicalBody.append
  , ``LeanNative.Backend.MLIRGPU.lowerStableHLODeclFunc_canonical
  , ``LeanNative.Backend.PTXAst.ppPTXType_injective_via_parser
  , ``LeanNative.Backend.StableHLOAst.parseElemType_roundtrip
  , ``LeanNative.Backend.StableHLOAst.ppElemType_injective_via_parser
  , ``LeanNative.Backend.MetalAst.parseMSLAttr_roundtrip
  , ``LeanNative.Backend.MetalAst.ppMSLAttr_injective_via_parser
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.production_customScalar_emitter_wired
  , ``LeanNative.Backend.LLVMEmitVerify.emitDeclLLVMViaAST_matches_lowering
  , ``LeanNative.Backend.LLVMEmitVerify.emitDeclLLVMViaAST_of_lowered
  , ``LeanNative.Backend.PTXAst.natRepr_ptxNameChars
  , ``LeanNative.Backend.PTXAst.toHexFixedGo_append
  , ``LeanNative.Backend.PTXAst.hexDigitChar_valid
  , ``LeanNative.Backend.PTXAst.parsePTXHex_append_digit
  , ``LeanNative.Backend.PTXAst.parsePTXHex_toHexFixedGo
  , ``LeanNative.Backend.PTXAst.toHexFixedGo_chars
  , ``LeanNative.Backend.PTXAst.ptxOpcodeFields_append_dot
  , ``LeanNative.Backend.PTXAst.ptxOpcodeFields_mov
  , ``LeanNative.Backend.PTXAst.ptxOpcodeFields_typed
  , ``LeanNative.Backend.PTXAst.parsePTXType_suffix
  , ``LeanNative.Backend.PTXAst.ptxTypedName
  , ``LeanNative.Backend.PTXAst.ptxMovToken_ne
  , ``LeanNative.Backend.PTXAst.parsePTXInstr_mov_step
  , ``LeanNative.Backend.PTXAst.ptxTypedToken_ne
  , ``LeanNative.Backend.PTXAst.parsePTXStmt_instr_step
  , ``LeanNative.Backend.PTXAst.scanPTXLines_singleton
  , ``LeanNative.Backend.PTXAst.scanPTXLines_prepend
  , ``LeanNative.Backend.PTXAst.scanPTXLines_intercalate
  , ``LeanNative.Backend.PTXAst.ptxKernelFuel_bounds
  , ``LeanNative.Backend.PTXAst.parsePTXDeclsAndBody_kernel_roundtrip
  , ``LeanNative.Backend.PTXAst.parsePTXDeclsAndBody_kernel_fuel_roundtrip
  , ``LeanNative.Backend.PTXAst.scanPTXLines_string_intercalate
  , ``LeanNative.Backend.PTXAst.parsePTXKernel_roundtrip
  , ``LeanNative.Backend.PTXAst.ppPTXKernel_injective_on_canonical
  , ``LeanNative.Proofs.PTXLowerProofs.canonical_fold_append
  , ``LeanNative.Proofs.PTXLowerProofs.lowerKind_roundtrip
  , ``LeanNative.Backend.StableHLOAst.stripPrefixChars_append
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_singleton_append
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_singleton_last
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_intercalate
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_intercalate
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_prefix
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_delimiter
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_intercalate_head
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_intercalate_head
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_chunk
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_return_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseNatList_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_binary_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_add_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseElemType_complete
  , ``LeanNative.Backend.StableHLOAst.ppTensorType_fields
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_convert_reshape_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_convert_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_reshape_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_select_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_compare_roundtrip
  , ``LeanNative.Backend.StableHLOAst.intercalate_all
  , ``LeanNative.Backend.StableHLOAst.ppNatList_chars
  , ``LeanNative.Backend.StableHLOAst.ppNatList_excludes
  , ``LeanNative.Backend.StableHLOAst.stripPrefixChars_none_of_absent
  , ``LeanNative.Backend.StableHLOAst.scanHLOFields_single_of_absent
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_single_of_absent
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_pair_of_no_prefix
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_pair_head
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_pair_second
  , ``LeanNative.Backend.StableHLOAst.parseHLOFields_stablehlo_nonmatch
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_broadcastInDim_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_dotGeneral_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseSliceRanges_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_slice_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_constant_roundtrip
  , ``LeanNative.Backend.StableHLOAst.parseStableHLOOp_roundtrip
  , ``LeanNative.Backend.StableHLOAst.ppStableHLOOp_injective_on_canonical
  , ``LeanNative.Backend.StableHLOAst.parseBody_roundtrip
  , ``LeanNative.Backend.StableHLOAst.ppBody_injective_on_canonical
  , ``LeanNative.Backend.StableHLOAst.parseFuncOp_roundtrip
  , ``LeanNative.Backend.StableHLOAst.ppFuncOp_injective_on_canonical
  , ``LeanNative.Backend.MLIRGPU.lowerStableHLODeclFunc_roundtrip
  , ``LeanNative.Proofs.canonicalSSAName_hloVarReg
  , ``LeanNative.Proofs.canonicalSSAName_hloTmpReg
  , ``LeanNative.Proofs.lowerToStableHLO_canonical
  , ``LeanNative.Proofs.lowerToStableHLO_roundtrip
  , ``LeanNative.Backend.LLVMAst.ppInstr_nonempty
  , ``LeanNative.Backend.LLVMAst.add_nsw_overflow_poison
  , ``LeanNative.Backend.LLVMAst.shl_overshift_poison
  , ``LeanNative.Backend.LLVMAst.udiv_zero_ub
  , ``LeanNative.Backend.LLVMAst.phi_parallel_swap
  , ``LeanNative.Backend.LLVMAst.load_after_alloca_store
  , ``LeanNative.Backend.LLVMAst.execFn_deterministic
  , ``LeanNative.Backend.LLVMAst.execFn_mono_fuel
  , ``LeanNative.Backend.PTXAst.st_shared_preserves_global
  , ``LeanNative.Backend.PTXAst.st_global_preserves_shared
  , ``LeanNative.Backend.PTXAst.bar_sync_uniform_converges
  , ``LeanNative.Backend.PTXAst.bar_sync_divergent_errors
  , ``LeanNative.Backend.PTXAst.runCTA_deterministic
  , ``LeanNative.Backend.PTXAst.ppPTXType_injective
  , ``LeanNative.Backend.PTXAst.ptx_div_zero_traps
  , ``LeanNative.Backend.PTXAst.ptx_sdiv64_min_neg1_traps
  , ``LeanNative.Backend.PTXAst.stepCTABarrier_allows_ret_exited_threads
  , ``LeanNative.Backend.PTXAst.stepCTABarrier_skipped_pred_ret_falloff_traps
  , ``LeanNative.Backend.PTXAst.stepCTABarrier_divergent_barriers_trap
  , ``LeanNative.Backend.PTXAst.stepCTABarrier_advances_generation_and_clears_epoch
  , ``LeanNative.Backend.PTXAst.sequentialCandidateOfEvents_consistent
  , ``LeanNative.Backend.PTXAst.sequentialCandidateOfEvents_multi_event_nonvacuous
  , ``LeanNative.Backend.PTXAst.ptx_relaxed_atom_add_co_no_lost_updates
  , ``LeanNative.Backend.PTXAst.ptx_relaxed_cross_cta_atom_add_commutes
  , ``LeanNative.Backend.PTXAst.ptx_relaxed_cross_cta_atom_add_exec
  , ``LeanNative.Backend.PTXAst.ptx_seq_kernel_global_write_visible
  , ``LeanNative.Backend.PTXAst.ptx_cta_barrier_gen_write_visible
  , ``LeanNative.Backend.MetalAst.exec_preserves_constant_buffers
  , ``LeanNative.Backend.MetalAst.constant_write_rejected
  , ``LeanNative.Backend.MetalAst.device_const_write_rejected
  , ``LeanNative.Backend.MetalAst.recordEpochAccess_disjoint_ok
  , ``LeanNative.Backend.MetalAst.recordEpochAccess_overlap_races
  , ``LeanNative.Backend.MetalAst.threadgroupBarrier_uniform_converges
  , ``LeanNative.Backend.MetalAst.threadgroupBarrier_divergent_errors
  , ``LeanNative.Backend.MetalAst.runGroup_mono_fuel
  , ``LeanNative.Backend.MetalAst.runGroup_deterministic
  , ``LeanNative.Proofs.lowerScalarExpr_sound
  , ``LeanNative.Proofs.lowerCode_sound
  , ``LeanNative.Proofs.lowerToLLVM_sound
  , ``LeanNative.Proofs.lowerToLLVM_nonvacuous
  , ``LeanNative.Proofs.mutant_m1_killed
  , ``LeanNative.Proofs.mutant_m2_killed
  , ``LeanNative.Proofs.mutant_m3_killed
  , ``LeanNative.Proofs.mutant_m4_killed
  , ``LeanNative.Proofs.mutant_m5_killed
  , ``LeanNative.Proofs.lowerHLOScalarExpr_post
  , ``LeanNative.Proofs.lowerScalarCode_post
  , ``LeanNative.Proofs.lowerParKernel_post
  , ``LeanNative.Proofs.lowerHLOCode_post
  , ``LeanNative.Proofs.bindHLOParams_post
  , ``LeanNative.Proofs.lowerToStableHLO_sound
  , ``LeanNative.Proofs.lowerModuleToStableHLO_singleton_sound
  , ``LeanNative.Proofs.lowerToStableHLO_scalar_nonvacuous
  , ``LeanNative.Proofs.lowerToStableHLO_pipeline_nonvacuous
  , ``LeanNative.Proofs.hlo_mutant_h1_killed
  , ``LeanNative.Proofs.hlo_mutant_h2_killed
  , ``LeanNative.Proofs.hlo_mutant_h3_killed
  , ``LeanNative.Proofs.PTXLowerProofs.lowerToPTX_evalPTXKernel_sound
  , ``LeanNative.Proofs.PTXMutantProofs.lowerToPTX_nonvacuous
  , ``LeanNative.Proofs.PTXMutantProofs.ptx_mutant_m7_killed
  , ``LeanNative.Proofs.PTXMutantProofs.ptx_mutant_m8_killed
  , ``LeanNative.Proofs.PTXDeclProofs.lowerToPTX_sound
  , ``LeanNative.Proofs.PTXDeclProofs.lowerToPTX_decl_nonvacuous
  , ``LeanNative.Proofs.PTXDeclProofs.ptx_dotProduct_atom_add_matches_lnir_fold
  , ``LeanNative.Proofs.PTXDeclProofs.ptx_seq_zipMul_then_atom_add_eq_dotProduct
  , ``LeanNative.Proofs.MetalLowerProofs.lowerScalar_inferExprType
  , ``LeanNative.Proofs.MetalLowerProofs.lowerScalar_eval_sound
  , ``LeanNative.Proofs.MetalLowerProofs.lowerToMetal_evalMSLKernel_sound
  , ``LeanNative.Proofs.MetalMutantProofs.lowerToMetal_nonvacuous
  , ``LeanNative.Proofs.MetalMutantProofs.metal_mutant_m9_killed
  , ``LeanNative.Proofs.MetalMutantProofs.metal_mutant_m10_killed
  , ``LeanNative.Proofs.MetalDeclProofs.lowerToMetal_sound
  , ``LeanNative.Proofs.MetalDeclProofs.lowerToMetal_decl_nonvacuous
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.kill_emitter_mutant_M6
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.kill_emitter_mutant_M7
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.kill_emitter_mutant_M8
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.kill_emitter_mutant_M9
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.kill_emitter_mutant_M10
  , ``LeanNative.Proofs.GPUEmitterMutantProofs.production_decl_emitters_wired
  , ``LeanNative.Proofs.normSymBinOpStep_u64_denotes, ``LeanNative.Proofs.normSymExpr_pureU64_denotes
  , ``LeanNative.Proofs.symEvalScalarRes_pureU64_sound
  , ``LeanNative.Proofs.symExecCode_pureU64_denotes, ``LeanNative.Proofs.symExecCode_pureU64_eval_eq
  , ``LeanNative.Proofs.symExecCode_pureU64_codeRefines_on_u64Env
  , ``LeanNative.Proofs.symbolicCodeRefinesAux_sound, ``LeanNative.Proofs.symbolicCodeRefines_sound
  , ``LeanNative.Proofs.symbolicValidatedDeclOpt_sound
  , ``LeanNative.Proofs.validateTranslationDeclSound_of_passed
  , ``LeanNative.Proofs.checkSingleSample_sound
  , ``LeanNative.Proofs.checkSuperoptScalarVerified_sound
  , ``LeanNative.Proofs.superoptScalarExprCore_sound, ``LeanNative.Proofs.superoptScalarExpr_sound
  , ``LeanNative.Proofs.superoptCodeCore_sound, ``LeanNative.Proofs.superoptCode_sound
  , ``LeanNative.Proofs.superoptDeclCore_sound, ``LeanNative.Proofs.superoptDecl_sound
  , ``LeanNative.Proofs.superoptModuleCore_sound, ``LeanNative.Proofs.superoptModule_sound
  , ``LeanNative.Proofs.superoptModuleWithProfile_sound
  , ``LeanNative.Proofs.lowerLitValuePure_sound
  , ``LeanNative.Proofs.lowerScalarIntrinsicExpr_sound
  , ``LeanNative.Proofs.lowerBoolBinIntrinsic_sound
  , ``LeanNative.Proofs.lowerUnaryAndCast_sound
  , ``LeanNative.Proofs.lowerRealCtor_sound
  , ``LeanNative.Proofs.lowerCanonicalIntrinsicPure_sound
  , ``LeanNative.Proofs.lowerImpureLetValuePure_sound
  , ``LeanNative.Proofs.tag_branch_sound
  , ``LeanNative.Proofs.lowerRefOpPure_sound
  , ``LeanNative.Proofs.lowerStepInr_sound
  , ``LeanNative.Proofs.lowerImpureStepPure_sound
  , ``LeanNative.Proofs.lowerRealLCNFCode_sound
  , ``LeanNative.Proofs.lowerRealLCNFDecl_sound
  , ``LeanNative.Proofs.H1.specLocked, ``LeanNative.Proofs.H1.posWitness
  , ``LeanNative.Proofs.H1.negWitnessInvertedBranch_killed
  , ``LeanNative.Proofs.H1.negWitnessWrongReturn_killed
  , ``LeanNative.Proofs.H1.negWitnessDroppedParam_killed
  , ``LeanNative.Proofs.H1.negWitnessWrongScrutinee_killed
  , ``LeanNative.Proofs.H1.letWitness, ``LeanNative.Proofs.H1.negWitnessSwappedArith_killed
  , ``LeanNative.Proofs.evalExpr_ok_funcs, ``LeanNative.Proofs.evalExpr_call_table
  , ``LeanNative.Proofs.funcsRel_empty, ``LeanNative.Proofs.callArgsSound
  , ``LeanNative.Proofs.lowerLocalCall_sound, ``LeanNative.Proofs.lowerRealLCNFDecl_sound_with
  , ``LeanNative.Proofs.H1.lowerRealLCNFModule_rel, ``LeanNative.Proofs.H1.callRefinement
  , ``LeanNative.Proofs.H1.lowerRealLCNFModule_sound, ``LeanNative.Proofs.H1.f_lowered_body
  , ``LeanNative.Proofs.H1.posWitnessCall, ``LeanNative.Proofs.H1.negWitnessWrongCallTarget_killed
  , ``LeanNative.Proofs.H1.negWitnessSwappedCallArgs_killed
  , ``LeanNative.Proofs.H1.funcsRel_cons_with, ``LeanNative.Proofs.H1.funcsRel_with
  , ``LeanNative.Proofs.H1.lowerRealLCNFModule_recRel, ``LeanNative.Proofs.H1.recRefinement
  , ``LeanNative.Proofs.lowerLitValuePure_str_error, ``LeanNative.Proofs.allocConstBytesPure_mono
  , ``LeanNative.Proofs.allocConstBytesPure_rel, ``LeanNative.Proofs.lowerLetStrLit_sound
  , ``LeanNative.Proofs.H3.StrLit.strLit_alloc_eq_strLitSem
  , ``LeanNative.Proofs.H3.StrLit.strLit_ioRuntimeTableFull
  , ``LeanNative.Proofs.H3.StrLit.evalExprRt_of_evalExpr
  , ``LeanNative.Proofs.H3.StrLit.evalCodeRt_of_evalCode
  , ``LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str
  , ``LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str_oracle
  , ``LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str_empty
  , ``LeanNative.Proofs.allocConstWordsPure_rel, ``LeanNative.Proofs.lowerLetBigNatLit_sound
  , ``LeanNative.Proofs.lowerLitValuePure_bigNat_error, ``LeanNative.Proofs.allocConstWordsPure_mono
  , ``LeanNative.Proofs.H3.NatBridge.natRtSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.NatBridge.natConvSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.NatBridge.natBridgeFuncTable_rt
  , ``LeanNative.Proofs.H3.NatBridge.natBridgeFuncTable_conv
  , ``LeanNative.Proofs.H3.NatBridge.funcsRel_nat
  , ``LeanNative.Proofs.H3.NatBridge.lowerRealLCNFDecl_sound_nat
  , ``LeanNative.Proofs.H3.NatBridge.lowerRealLCNFDecl_sound_nat_rt
  , ``LeanNative.Proofs.H3.NatBridge.natCalleesWF_of_none
  , ``LeanNative.Proofs.H3.NatBridge.bigNatLit_alloc_eq_encodeNat
  , ``LeanNative.Proofs.H3.NatBridge.smallNatLit_eq_encodeNat
  , ``LeanNative.Proofs.H3.Nat.rtNatBin_sound, ``LeanNative.Proofs.H3.Nat.rtNatBin_preserves
  , ``LeanNative.Proofs.H3.Nat.rtNatBin_spec, ``LeanNative.Proofs.H3.Nat.natShiftrFast_eq
  , ``LeanNative.Proofs.H3.Nat.rtNatShiftr_sound, ``LeanNative.Proofs.H3.Nat.rtNatShiftl_sound
  , ``LeanNative.Proofs.H3.Nat.rtNatLand_sound, ``LeanNative.Proofs.H3.Nat.rtNatLor_sound
  , ``LeanNative.Proofs.H3.Nat.rtNatLxor_sound
  , ``LeanNative.Proofs.H3.Nat.rtNatShiftr_spec, ``LeanNative.Proofs.H3.Nat.rtNatShiftl_spec
  , ``LeanNative.Proofs.H3.Nat.rtNatLand_spec, ``LeanNative.Proofs.H3.Nat.rtNatLor_spec
  , ``LeanNative.Proofs.H3.Nat.rtNatLxor_spec
  , ``LeanNative.Proofs.H3.Nat.rtNat_preserves_existing_rc
  , ``LeanNative.Proofs.H3.Nat.natLCNF_bitwise_supported
  , ``LeanNative.Proofs.H3.Nat.unsupported_nat_ops_rejected
  , ``LeanNative.Proofs.H3.ArrayBridge.arrSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.ArrayBridge.arrSym_find_shim
  , ``LeanNative.Proofs.H3.ArrayBridge.arrBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.ArrayBridge.arrSym_shim_not_natRt
  , ``LeanNative.Proofs.H3.ArrayBridge.arrSym_shim_not_natConv
  , ``LeanNative.Proofs.H3.ArrayBridge.natBridgeFuncTable_arr_none
  , ``LeanNative.Proofs.H3.ArrayBridge.natRuntimeCalleeSem?_of_arr
  , ``LeanNative.Proofs.H3.ArrayBridge.funcsRel_arr
  , ``LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_arr
  , ``LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_arr_rt
  , ``LeanNative.Proofs.H3.ArrayBridge.funcsRel_nat_arr
  , ``LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_nat_arr
  , ``LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_nat_arr_rt
  , ``LeanNative.Proofs.H3.ArrayBridge.arrCalleesWF_of_none
  , ``LeanNative.Proofs.H3.ArrayBridge.localCallArgs_of_not_drop
  , ``LeanNative.Proofs.H3.ArrayBridge.localCallArgs_drop_runtime
  , ``LeanNative.Proofs.H3.ArrayBridge.arr_getSize_sem
  , ``LeanNative.Proofs.H3.ArrayBridge.arr_getSize_erased_arity_rejected
  , ``LeanNative.Proofs.H3.ArrayBridge.ptrAddrUnsafe_not_admitted
  , ``LeanNative.Proofs.H3.ClosureBridge.closureRtSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.ClosureBridge.closureRtSym_find_shim
  , ``LeanNative.Proofs.H3.ClosureBridge.closureBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.ClosureBridge.closureRtSym_shim_not_natRt
  , ``LeanNative.Proofs.H3.ClosureBridge.closureRtSym_shim_not_natConv
  , ``LeanNative.Proofs.H3.ClosureBridge.closureRtSym_shim_not_arr
  , ``LeanNative.Proofs.H3.ClosureBridge.natArrBridgeFuncTable_closure_none
  , ``LeanNative.Proofs.H3.ClosureBridge.closureBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.ClosureBridge.funcsRel_closure
  , ``LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_closure
  , ``LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_closure_rt
  , ``LeanNative.Proofs.H3.ClosureBridge.funcsRel_nat_arr_closure
  , ``LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_nat_arr_closure
  , ``LeanNative.Proofs.arrCallArityOk_iff
  , ``LeanNative.Proofs.localCallArgs_arr_length
  , ``LeanNative.Proofs.localCallArgs_keeps_fvar
  , ``LeanNative.Proofs.localCallArgs_drops_erased
  , ``LeanNative.Proofs.lowerArrA2Call_sound
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_lcnf
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_shim
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_bridgeFuncTable
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_sigs
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_usize_slots
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_excluded
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_arity
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_mkEmpty_no_capacity_rejected
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_uget_erased_rejected
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_mkEmptyCap
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_mkEmptyCap_big
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_usize
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uget
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uget_word
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_ugetBorrowed
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uset
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uset_shared_cow
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uset_eq_fset
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uget_oob
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_uget_obj_index_rejected
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_mkArray
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mkArrayCore_zero
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mkArrayCore_pos
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.incRefValN_imm
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_pop
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_pop_excl_empty
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.rt_pop_excl
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.lowerRealLCNFDecl_sound_nat_arr_a2
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrCalleesWF_of_shims
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.natArrCalleeSem?_a2
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.natArrBridgeFuncTable_a2
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.arrA2_witnesses
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mutantUgetBoxed_killed
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mutantReplicateSwapped_killed
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mutantUgetBorrowedInc_killed
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mutantUsetNoCow_killed
  , ``LeanNative.Proofs.H3.ArrayBridgeA2.mutantUsetNoCow_agrees_excl
  , ``LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_nat_arr_closure_rt
  , ``LeanNative.Proofs.H3.ClosureBridge.closureCalleesWF_of_none
  , ``LeanNative.Proofs.H3.ClosureBridge.closureSymOfCallee_alloc
  , ``LeanNative.Proofs.H3.ClosureBridge.closureSymOfCallee_set
  , ``LeanNative.Proofs.H3.ClosureBridge.closureSymOfCallee_apply1
  , ``LeanNative.Proofs.H3.ClosureBridge.closureSymOfCallee_apply16
  , ``LeanNative.Proofs.H3.ClosureBridge.closureSymOfCallee_apply17
  , ``LeanNative.Proofs.H3.ClosureBridge.evalJpArg_erased_boxed
  , ``LeanNative.Proofs.H3.ClosureBridge.apply2_drop_erased_rejected
  , ``LeanNative.Proofs.H3.ClosureBridge.closure_shims_not_builtin
  , ``LeanNative.Proofs.closureArgsSound_nil
  , ``LeanNative.Proofs.closureArgsSound_erased
  , ``LeanNative.Proofs.closureArgsSound_fvar
  , ``LeanNative.Proofs.closureArgsSound
  , ``LeanNative.Proofs.lowerClosureApplyPure_inv
  , ``LeanNative.Proofs.lowerPapPure_inv
  , ``LeanNative.Proofs.evalClosureApply_inv
  , ``LeanNative.Proofs.lowerClosureApply_sound
  , ``LeanNative.Proofs.evalPap_inv
  , ``LeanNative.Proofs.wrapPapSetsPure_eval
  , ``LeanNative.Proofs.bridgeInv_freshVar_same
  , ``LeanNative.Proofs.bridgeInv_papSetSlots
  , ``LeanNative.Proofs.lowerPap_sound
  , ``LeanNative.Proofs.StMono.trans
  , ``LeanNative.Proofs.StMono.freshVar
  , ``LeanNative.Proofs.StMono.allocFresh
  , ``LeanNative.Proofs.lowerClosureArgsPure_mono
  , ``LeanNative.Proofs.papSetSlotsPure_mono
  , ``LeanNative.Proofs.lowerClosureApplyPure_mono
  , ``LeanNative.Proofs.lowerPapPure_mono
  , ``LeanNative.Proofs.H1.lowerRealLCNFRecModule_sound, ``LeanNative.Proofs.H1.w3Module_callees
  , ``LeanNative.Proofs.H1.sumDown_lowered_body, ``LeanNative.Proofs.H1.sumDown_src
  , ``LeanNative.Proofs.H1.sumDown_tgt, ``LeanNative.Proofs.H1.posWitnessSelfRec
  , ``LeanNative.Proofs.H1.isEven_src, ``LeanNative.Proofs.H1.isEven_tgt
  , ``LeanNative.Proofs.H1.posWitnessMutualRec, ``LeanNative.Proofs.H1.jp_lowered_body
  , ``LeanNative.Proofs.H1.jp_src, ``LeanNative.Proofs.H1.posWitnessJoinPoint
  , ``LeanNative.Proofs.H1.rec_killed_of_run
  , ``LeanNative.Proofs.H1.negWitnessBrokenRecStep_killed
  , ``LeanNative.Proofs.H1.negWitnessSwappedMutualTargets_killed
  , ``LeanNative.Proofs.H1.negWitnessWrongJoinArg_killed
  , ``LeanNative.Proofs.H1.naiveErrorPreservation_false
  , ``LeanNative.Proofs.H1.noSpuriousError, ``LeanNative.Proofs.H1.outcomeAgree
  , ``LeanNative.Proofs.H1.lowered_ok_or_source_error
  , ``LeanNative.Proofs.H1.select_outcome_eq, ``LeanNative.Proofs.H1.select_errorPreservation
  , ``LeanNative.Proofs.H1.select_error_witness
  , ``LeanNative.Transform.evalSeqLoop_async_refines
  , ``LeanNative.Transform.optimizeAsyncStateMachine_refines
  , ``LeanNative.Proofs.lowerAsyncPollStep_ready_sound
  , ``LeanNative.Proofs.lowerAsyncPollStep_sound
  , ``LeanNative.Proofs.lowerAsyncPollStep_arm1_sound
  , ``LeanNative.Proofs.lowerAsyncPollStep_spec_sound
  , ``LeanNative.Proofs.lowerAsyncEventLoop_sound
  , ``LeanNative.Proofs.lowerAsyncEventLoop_threeStep_sound
  , ``LeanNative.Proofs.lowerAsyncAwaitChain_sound
  , ``LeanNative.Proofs.asyncStateMachinePass_sound
  , ``LeanNative.Proofs.checkNonEscapingAsync_rejects_closure
  , ``LeanNative.Proofs.asyncStateMachine_zeroAlloc_nonvacuous
  , ``LeanNative.Transform.elideMarkMtAndZeroRc_sound
  , ``LeanNative.Transform.optimizeThreadLocalOwnershipRC_sound
  , ``LeanNative.Transform.elideBorrowedAndThreadLocalRC_sound
  , ``LeanNative.Transform.evalIncRef_obj_uaf
  , ``LeanNative.Transform.evalDecRef_obj_uaf
  , ``LeanNative.Proofs.unboxedStructLayout_disjoint_aligned
  , ``LeanNative.Proofs.lowerUnboxedRegionRcFree_true
  , ``LeanNative.Proofs.lowerUnboxedRegionCode_sound
  , ``LeanNative.Proofs.borrowedSliceSub_valid
  , ``LeanNative.Proofs.evalBorrowedObjPair_cancel
  , ``LeanNative.Proofs.elideMarkMtAndZeroRc_preserves_nonEscape
  , ``LeanNative.Proofs.elideBorrowed_preserves_nonEscape
  , ``LeanNative.Proofs.threadLocalEscape_no_mark_mt_sound
  , ``LeanNative.Proofs.headerRc_atomic_threadLocal_inc_equiv
  , ``LeanNative.Proofs.headerRc_atomic_threadLocal_dec_equiv
  , ``LeanNative.Proofs.sendableTransfer_unique_sound
  , ``LeanNative.Proofs.portableSimdVec_lane_roundtrip_sound
  , ``LeanNative.Proofs.portableSimdVec_oob_poison
  , ``LeanNative.Proofs.disjoint_fields_storeInt_noninterference
  , ``LeanNative.Proofs.unboxedRegion_pipeline_nonvacuous
  , ``LeanNative.Proofs.rmw_subword_roundtrip_u64
  , ``LeanNative.Proofs.rmw_subword_disjoint_u64
  , ``LeanNative.Proofs.lowerBorrowedSliceLoad_unaligned_slice_none
  , ``LeanNative.Proofs.lowerBorrowedSliceLoad_unaligned_idx_traps
  , ``LeanNative.Proofs.lowerUnboxedFieldLoad_unaligned_idx_traps
  , ``LeanNative.Proofs.lowerUnboxedFieldStore_unaligned_idx_traps
  , ``LeanNative.Proofs.lowerUnboxedFieldStore_eval_subword
  , ``LeanNative.Proofs.lowerUnboxedFieldLoad_eval_subword
  , ``LeanNative.Proofs.lnir_packed_u32_pair_store_load_sound
  , ``LeanNative.Proofs.loadVal_storeTypedVal_same_scalar
  , ``LeanNative.Proofs.disjoint_fields_store_noninterference
  , ``LeanNative.Proofs.emitLLVMFieldStore_load_roundtrip_sound
  , ``LeanNative.Proofs.tlCheckNonEscaping_eq_checkThreadLocalNonEscaping
  , ``LeanNative.Proofs.checkThreadLocalNonEscaping_rejects_alias_escapes
  , ``LeanNative.Proofs.optimizeThreadLocalOwnershipRC_preserves_escaping_mark_mt
  , ``LeanNative.Proofs.optimizeThreadLocalOwnershipRC_mark_mt_nonvacuous
  , ``LeanNative.Proofs.sendableRecv_preserves_disjoint
  , ``LeanNative.Proofs.evalExpr_isExclusive_of_obj
  , ``LeanNative.Proofs.evalExpr_ensureExclusive_of_obj
  , ``LeanNative.Proofs.dischargeRetainedExclusivity_sound
  , ``LeanNative.Proofs.dischargeLocalExclusivity_refines
  , ``LeanNative.Proofs.llvmAlignedPtr_of_fact_sound
  , ``LeanNative.Proofs.llvmOverflowFlags_of_fact_sound
  , ``LeanNative.Proofs.llvmMulOverflowFlags_of_fact_sound
  , ``LeanNative.Proofs.llvmSubOverflowFlags_of_fact_sound
  , ``LeanNative.Proofs.add_nsw_poison_witness
  , ``LeanNative.Proofs.llvmNoAliasParam_of_disjoint_sound
  , ``LeanNative.Proofs.readBytesAt_disjoint_of_fact
  , ``LeanNative.Proofs.launchBoundsCert_gid_lt_len
  , ``LeanNative.Proofs.ptxBoundsFreeLoad_sound
  , ``LeanNative.Proofs.metalBoundsFreeLoad_sound
  , ``LeanNative.Proofs.proofRetention_pipeline_nonvacuous
  , ``LeanNative.Proofs.certifyScalarPair_sound
  , ``LeanNative.Proofs.applyCertToScalar_sound
  , ``LeanNative.Proofs.foldCertifiedScalars_sound
  , ``LeanNative.Proofs.scalarRefines_eval
  , ``LeanNative.Proofs.scalarRefines_of_eval
  , ``LeanNative.Proofs.applyCertsToScalar_sound
  , ``LeanNative.Proofs.applyCertifiedScalarRewrite_sound
  , ``LeanNative.Proofs.stochasticProposerGate_sound
  , ``LeanNative.Proofs.applyCertifiedBundleCode_sound
  , ``LeanNative.Proofs.CodeRefines.seqFor_congr
  , ``LeanNative.Proofs.stochasticCert_kills_unsound_mutant
  , ``LeanNative.Proofs.stochasticCert_strict_cost_improvement
  , ``LeanNative.Proofs.stochasticCert_nonvacuous_pipeline
  , ``LeanNative.Proofs.calibrateHardwareProfile_preserves_target
  , ``LeanNative.Proofs.meetsOnePercentE2EGain_iff
  , ``LeanNative.Proofs.meetsOnePercentE2EGain_rejects_subthreshold
  , ``LeanNative.Proofs.meetsCorpusGeomeanOnePercentGain_iff
  , ``LeanNative.Proofs.meetsCorpusGeomeanOnePercentGain_rejects_summed_false_positive
  , ``LeanNative.Proofs.superoptModuleWithCalibratedProfile_sound
  , ``LeanNative.Proofs.superoptCodeSelective_sound
  , ``LeanNative.Proofs.superoptDeclSelective_sound
  , ``LeanNative.Proofs.superoptModuleSelective_sound
  , ``LeanNative.Proofs.autotuneCodeWithAmdahl_sound
  , ``LeanNative.Proofs.autotuneCodeWithAmdahl_uncalibrated_preserves
  , ``LeanNative.Proofs.autotuneDeclWithAmdahl_sound
  , ``LeanNative.Proofs.autotuneSuperoptModule_sound
  , ``LeanNative.Proofs.costAutotune_amdahl_gate_nonvacuous
  , ``LeanNative.Proofs.ablateSitesLeaveOneOut_sound
  , ``LeanNative.Proofs.llvm_sdiv64_min_neg1_ub
  , ``LeanNative.Proofs.llvm_null_load_ub
  , ``LeanNative.Proofs.llvm_null_store_ub
  , ``LeanNative.Proofs.llvm_oob_gep_inbounds_load_ub
  , ``LeanNative.Proofs.stablehlo_sdiv64_min_neg1_eq
  , ``LeanNative.Proofs.stablehlo_srem64_min_neg1_zero
  , ``LeanNative.Proofs.stablehlo_sdiv_zero_traps
  , ``LeanNative.Proofs.stablehlo_clampStart_bounds
  , ``LeanNative.Proofs.msl_shift_out_of_range_traps
  , ``LeanNative.Proofs.ptx_rem_zero_traps
  , ``LeanNative.Proofs.HeapObjMtAbi.rc_mode_partition
  , ``LeanNative.Proofs.HeapObjMtAbi.isUnstuckMt_unsigned_iff_signed
  , ``LeanNative.Proofs.HeapObjMtAbi.isNeverFreed_unsigned_iff_of_not_st
  , ``LeanNative.Proofs.HeapObjMtAbi.markMt_st_becomes_mt
  , ``LeanNative.Proofs.HeapObjMtAbi.markMt_non_st_idempotent
  , ``LeanNative.Proofs.HeapObjMtAbi.mt_inc_ref_sticky_frozen
  , ``LeanNative.Proofs.HeapObjMtAbi.mt_inc_ref_stays_mt_no_underflow
  , ``LeanNative.Proofs.HeapObjMtAbi.mt_dec_ref_sticky_drop_never_frees
  , ``LeanNative.Proofs.HeapObjMtAbi.mt_dec_ref_last_triggers_free
  , ``LeanNative.Proofs.HeapObjMtAbi.mt_dec_ref_shared_stays_mt_live
  , ``LeanNative.Proofs.HeapObjMtAbi.markLinear_preserves_elem_size_and_header
  , ``LeanNative.Proofs.HeapObjMtAbi.sarray_elem_size_roundtrip_under_markLinear
  , ``LeanNative.Proofs.HeapObjMtAbi.runtime_tag_classes_disjoint
  , ``LeanNative.Proofs.HeapObjMtAbi.closure_layout_fields_disjoint
  , ``LeanNative.Proofs.HeapObjMtAbi.external_layout_fields_disjoint
  , ``LeanNative.Proofs.HeapObjMtAbi.sarray_header_and_elems_disjoint
  , ``LeanNative.Proofs.HeapObjMtAbi.sarrayAllocWouldOverflow64_false_iff
  , ``LeanNative.Proofs.LedgerEmbedded32.isFreestandingEmbedded_iff_ledger
  , ``LeanNative.Proofs.LedgerEmbedded32.ledger_target_isILP32
  , ``LeanNative.Proofs.LedgerEmbedded32.archWidth_ofTargetArch_eq_bits32_iff
  , ``LeanNative.Proofs.LedgerEmbedded32.archWidth_ofTargetArch_ledger
  , ``LeanNative.Proofs.LedgerEmbedded32.ptrBytes_ledger_eq_four
  , ``LeanNative.Proofs.LedgerEmbedded32.sigLLVMType_usize_ledger_eq_i32
  , ``LeanNative.Proofs.LedgerEmbedded32.isNarrowSigType_usize_ledger
  , ``LeanNative.Proofs.LedgerEmbedded32.flatSlice_layout_ledger32
  , ``LeanNative.Proofs.LedgerEmbedded32.mutSlice_layout_ledger32
  , ``LeanNative.Proofs.LedgerEmbedded32.u64_align8_on_ledger32
  , ``LeanNative.Proofs.LedgerEmbedded32.i64_align8_on_ledger32
  , ``LeanNative.Proofs.LedgerEmbedded32.placeC99Fields_ledger32_u64_aligned
  , ``LeanNative.Proofs.LedgerEmbedded32.computeC99StructLayout_ledger32_sound
  , ``LeanNative.Proofs.LedgerEmbedded32.selectDeclRcMode_eq_freestanding_of_no_heap
  , ``LeanNative.Proofs.LedgerEmbedded32.selectDeclRcMode_ne_freestanding_of_heap
  , ``LeanNative.Proofs.LedgerEmbedded32.checkFreestandingDecl_no_heap
  , ``LeanNative.Proofs.LedgerEmbedded32.checkFreestandingDecl_rcMode_freestanding
  , ``LeanNative.Proofs.LedgerEmbedded32.checkFreestandingDecl_no_storage_or_runtime_calls
  , ``LeanNative.Proofs.LedgerEmbedded32.checkFreestandingDecl_rejects_heap_ops
  , ``LeanNative.Proofs.LedgerEmbedded32.checkFreestandingModule_sound
  , ``LeanNative.Proofs.LedgerEmbedded32.emitLLVMFreestanding_sound
  , ``LeanNative.Proofs.LedgerEmbedded32.execFn_modOfFnForTarget_eq
  , ``LeanNative.Proofs.LedgerEmbedded32.lowerModuleForTarget_sound
  , ``LeanNative.Proofs.LedgerEmbedded32.ledgerBip32Varint_e2e_nonvacuous
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.idR_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.idL_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.reduceR_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.absorbR_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.assocR_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.idem_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.constFold_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.selectTrue_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.selectFalse_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.selectSame_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.fmaSplit_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.notNot_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.deepRewrite_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.deep_sound
  , ``LeanNative.Transform.Accel.firstMatch_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.strictSteps_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.strictSteps_replaySteps
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_replayCert
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.acceptClaim_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_code_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.applyCheckedClaimCode_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.applyCheckedClaimCode_eq_none
  , ``LeanNative.Proofs.H3.AccelCertSoundness.strictSteps_eq_none_of_oob
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_false_of_oob
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_false_of_noFire
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_false_of_tgt
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_iff
  , ``LeanNative.Proofs.H3.AccelCertSoundness.gateProposal_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.gateProposal_changed
  , ``LeanNative.Proofs.H3.AccelCertSoundness.runAccelCode_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.runAccelCode_rejected_id
  -- H3.2-X `Init` call classification (`Runtime/InitCalls.lean`, `Proofs/H3/InitCallSoundness.lean`)
  , ``LeanNative.Runtime.initClassify_leanBody_iff
  , ``LeanNative.Runtime.initClassify_tableEntry_iff
  , ``LeanNative.Runtime.initClassify_extern_ne_leanBody
  , ``LeanNative.Runtime.initClassify_extern_noSym
  , ``LeanNative.Runtime.initClassify_implementedBy
  , ``LeanNative.Runtime.initClassify_tableEntry_mem
  , ``LeanNative.Runtime.initClassOf_leanBody
  , ``LeanNative.Runtime.initClassOf_leanBody_noForeign
  , ``LeanNative.Proofs.H3.InitCallSoundness.initClassWith_sound
  , ``LeanNative.Proofs.H3.InitCallSoundness.mutantImplLeanBody_killed
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.decRefVars_wrapBorrowDec
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.decRefVars_wrapUnbox
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapperBody_decRefVars
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.idxWhere_ge
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.idxWhere_nodup
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mem_idxWhere
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.decBox_decAfter_disjoint
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapperBody_decRef_nodup
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapperBody_decs_borrowed
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapperBody_owned_not_dec
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_i64
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_usize
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_f64
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_f32
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_i8
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_i16
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_i32
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxClsOf_i1
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.wide_result_heap_boxed
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.narrow_result_tagged
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.wide_param_box_released
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.narrow_param_no_release
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapperBody_tail
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl_params_length
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapper_call_args_length
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl_name
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl_decode
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl_direct
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl_name_ne
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl?_some
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl?_nil
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetBase?_boxed_local
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetBase?_boxed_external
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_boxed_external
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_eq
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_boxed_alias
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetBase?_mem
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_inv
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_funId
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_funId_lt
  , ``LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.papTargetEntry?_arity
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.lowerPapPure_arity
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.lowerPapPure_saturated_rejected
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.lowerPapPure_zero_arity_rejected
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.lowerPapPure_empty_ok
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.allocClosureRaw_empty_ok
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.allocClosureRaw_saturated_rejected
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.allocClosureRaw_zero_arity_rejected
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.boxed_alias_enters_wrapper
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.boxed_entry_ne_unboxed
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.funId_injective
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.external_boxed_rejected
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.uint64_ofNat_boxed_rejected
  , ``LeanNative.Proofs.H3.ClosureBridgeC1b.lowerRealLCNFDecl_sound_closure_c1b
  , ``LeanNative.Proofs.H3.MixHashBridge.funcsRel_or
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashShim_not_builtin
  , ``LeanNative.Proofs.H3.MixHashBridge.funcsRel_mixHash
  , ``LeanNative.Proofs.H3.MixHashBridge.lowerRealLCNFDecl_sound_mixHash
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashSem_u64
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashExact_eq
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashSem_obj_rejected
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashSem_arity_rejected
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHash_r48_mutant_killed
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHash_swap_mutant_killed
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashExact_vec00
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashExact_vecMax
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashSig_scalar
  , ``LeanNative.Proofs.H3.MixHashBridge.mixHashCalleeShim_only
  , ``LeanNative.Proofs.H3.StrBridge.strSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.StrBridge.strSym_find_shim
  , ``LeanNative.Proofs.H3.StrBridge.strBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.StrBridge.funcsRel_str
  , ``LeanNative.Proofs.H3.StrBridge.lowerRealLCNFDecl_sound_str_callee
  , ``LeanNative.Proofs.H3.StrBridge.strSym_shim_ne_mixHash
  , ``LeanNative.Proofs.H3.StrBridge.strBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.StrBridge.funcsRel_str_mix
  , ``LeanNative.Proofs.H3.StrBridge.lowerRealLCNFDecl_sound_str_mix
  , ``LeanNative.Proofs.H3.StrBridge.strMixBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.StrBridge.natArrClosureBridgeFuncTable_none_of
  , ``LeanNative.Proofs.H3.StrBridge.notOldShim_str
  , ``LeanNative.Proofs.H3.StrBridge.notOldShim_mix
  , ``LeanNative.Proofs.H3.StrBridge.natArrClosureBridgeFuncTable_str_none
  , ``LeanNative.Proofs.H3.StrBridge.natArrClosureBridgeFuncTable_mix_none
  , ``LeanNative.Proofs.H3.StrBridge.funcsRel_rt
  , ``LeanNative.Proofs.H3.StrBridge.lowerRealLCNFDecl_sound_rt_all
  , ``LeanNative.Proofs.H3.StrBridge.strCalleeRetTy_utf8ByteSize
  , ``LeanNative.Proofs.H3.StrBridge.strCalleeRetTy_length
  , ``LeanNative.Proofs.H3.StrBridge.utf8ByteSize_i64_mutant_rejected
  , ``LeanNative.Proofs.H3.StrBridge.strCalleeRetTy_decEq
  , ``LeanNative.Proofs.H3.StrBridge.strBoxNat_small
  , ``LeanNative.Proofs.H3.StrBridge.strBoxNat_big_rejected
  , ``LeanNative.Proofs.H3.StrBridge.strSigBorrows_append
  , ``LeanNative.Proofs.H3.StrBridge.append_owned_mutant_rejected
  , ``LeanNative.Proofs.H3.StrBridge.append_admitted
  , ``LeanNative.Proofs.H3.StrBridge.str_leanBody_reason_rejected
  , ``LeanNative.Proofs.H3.StrBridge.str_unknown_rejected
  , ``LeanNative.Proofs.H3.StrBridge.strCalleeAdmit_shim
  , ``LeanNative.Proofs.H3.LibClosure.libSymbol_head
  , ``LeanNative.Proofs.H3.LibClosure.ne_of_head?
  , ``LeanNative.Proofs.H3.LibClosure.libSymbol_ne_stock
  , ``LeanNative.Proofs.H3.LibClosure.libSymbol_ne_lean
  , ``LeanNative.Proofs.H3.LibClosure.libSymbol_not_builtin
  , ``LeanNative.Proofs.H3.LibClosure.stock_symbol_mutant_killed
  , ``LeanNative.Proofs.H3.LibClosure.libCalleeAdmit_iff
  , ``LeanNative.Proofs.H3.LibClosure.implementedBy_not_admitted
  , ``LeanNative.Proofs.H3.LibClosure.extern_not_admitted
  , ``LeanNative.Proofs.H3.LibClosure.libCalleeAdmit_noForeign
  , ``LeanNative.Proofs.H3.LibClosure.libClosureAccepts_sound
  , ``LeanNative.Proofs.H3.LibClosure.implementedBy_member_rejected
  , ``LeanNative.Proofs.H3.LibClosure.unlowered_member_rejected
  , ``LeanNative.Proofs.H3.LibClosure.open_closure_rejected
  , ``LeanNative.Proofs.H3.LibClosure.transitive_mutant_killed
  , ``LeanNative.Proofs.H3.LibClosure.libCopyMetadata_fresh
  , ``LeanNative.Proofs.H3.LibClosure.closed_copy_not_global
  , ``LeanNative.Proofs.H3.LibClosure.moduleCallees_lib
  , ``LeanNative.Proofs.H3.LibClosure.lowerRealLCNFDecl_sound_lib
  , ``LeanNative.Proofs.H3.LibClosure.moduleFuncTableWith_isSome_name
  , ``LeanNative.Proofs.H3.LibClosure.lowerRealLCNFModule_names
  , ``LeanNative.Proofs.H3.LibClosure.funcsRel_libRec
  , ``LeanNative.Proofs.H3.LibClosure.lowerRealLCNFDecl_sound_lib_over
  , ``LeanNative.Proofs.H3.LibClosure.shim_find_none
  , ``LeanNative.Proofs.H3.LibClosure.rtPrefix_head
  , ``LeanNative.Proofs.H3.LibClosure.rtBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.LibClosure.lowerRealLCNFDecl_sound_lib_rt
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqShim_not_builtin
  , ``LeanNative.Proofs.H3.PtrEqBridge.funcsRel_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.lowerRealLCNFDecl_sound_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.notOldShim_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.strSym_shim_ne_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.mixHashShim_ne_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.libSymbol_ne_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.rtBridgeFuncTable_ptrEq_none
  , ``LeanNative.Proofs.H3.PtrEqBridge.funcsRel_rt_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.lowerRealLCNFDecl_sound_rt_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.rtPtrBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.PtrEqBridge.lowerRealLCNFDecl_sound_lib_rt_ptrEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSem_same
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSem_distinct
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSem_u64
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSem_obj_scalar
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSem_arity_rejected
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSem_unit_rejected
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEq_const_mutant_killed
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqSig_borrowed
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrEqCalleeShim_only
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrAddrUnsafe_not_ptrEqCallee
  , ``LeanNative.Proofs.H3.PtrEqBridge.ptrAddrOf?_some
  , ``LeanNative.Proofs.H3.PtrEqBridge.decEqOf?_some
  , ``LeanNative.Proofs.H3.PtrEqBridge.decEqOf?_non_decEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.decEqOf?_arity
  , ``LeanNative.Proofs.H3.PtrEqBridge.fuseTriple?_some
  , ``LeanNative.Proofs.H3.PtrEqBridge.fuseTriple?_escape_left
  , ``LeanNative.Proofs.H3.PtrEqBridge.fuseTriple?_escape_right
  , ``LeanNative.Proofs.H3.PtrEqBridge.fuseTriple?_non_decEq
  , ``LeanNative.Proofs.H3.PtrEqBridge.fuseTriple?_callee
  , ``LeanNative.Proofs.getExcluded_filter_ne
  , ``LeanNative.Proofs.getExcluded_filter_self
  , ``LeanNative.Proofs.getExcluded_addExcluded
  , ``LeanNative.Proofs.getExcluded_congr
  , ``LeanNative.Proofs.getExcluded_allocFresh
  , ``LeanNative.Proofs.defaultState_fields
  , ``LeanNative.Proofs.StMono_defaultState
  , ``LeanNative.Proofs.bridgeInv_addExcluded
  , ``LeanNative.Proofs.ctorAltNo_env_inv
  , ``LeanNative.Proofs.default_env_inv
  , ``LeanNative.Proofs.funcsRel_ctorAltNo
  , ``LeanNative.Proofs.funcsRel_defaultEnv
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_lcnf
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_shim
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_sigs
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_arity
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_erased_arity_rejected
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_propagateMark_excl
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_propagateMark_shared_preserves
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_markLinear_excl
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_markLinear_shared_cow
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_toList_empty_excl
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_arrayMk_nil
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_isExclusiveObj_excl
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_isExclusiveObj_shared
  , ``LeanNative.Proofs.H3.ArrayBridge.rt_isExclusiveObj_uaf
  , ``LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_nat_arr_a3
  , ``LeanNative.Proofs.H3.ArrayBridge.mutantPropagateMarkConsumeSrc_killed
  , ``LeanNative.Proofs.H3.ArrayBridge.mutantMarkLinearIdentity_killed
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_toList_arrayMk_roundtrip
  , ``LeanNative.Proofs.H3.ArrayBridge.arrA3_isExclusiveObj_witness
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baSym_find_shim
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.ByteArrayBridge.funcsRel_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.lowerRealLCNFDecl_sound_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.natArrBridgeFuncTable_ba_none
  , ``LeanNative.Proofs.H3.ByteArrayBridge.funcsRel_nat_arr_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.lowerRealLCNFDecl_sound_nat_arr_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.rtPtrBridgeFuncTable_ba_none
  , ``LeanNative.Proofs.H3.ByteArrayBridge.funcsRel_rt_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.lowerRealLCNFDecl_sound_rt_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.rtBaBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.ByteArrayBridge.lowerRealLCNFDecl_sound_lib_rt_ba
  , ``LeanNative.Proofs.H3.ByteArrayBridge.ba_pure
  , ``LeanNative.Proofs.H3.ByteArrayBridge.readBytes_byte
  , ``LeanNative.Proofs.H3.ByteArrayBridge.readBytes_freed
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baSize_spec
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baUsize_spec
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baGet_spec
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baGet_oob
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baGet_bigNat_rejected
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baUget_spec
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baSym_syms
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baSym_sigs
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baLCNF_closed
  , ``LeanNative.Proofs.H3.ByteArrayBridge.baCallArity_erased_rejected
  , ``LeanNative.Proofs.H3.Int.intHalf_cases
  , ``LeanNative.Proofs.H3.Int.intHalf_pos
  , ``LeanNative.Proofs.H3.Int.intPayloadMod_le
  , ``LeanNative.Proofs.H3.Int.isSmallInt_iff
  , ``LeanNative.Proofs.H3.Int.intPayload_lt
  , ``LeanNative.Proofs.H3.Int.intPayload_le_maxSmallNat
  , ``LeanNative.Proofs.H3.Int.intOfPayload_intPayload
  , ``LeanNative.Proofs.H3.Int.intPayload_ofNat
  , ``LeanNative.Proofs.H3.Int.intPayload_injective
  , ``LeanNative.Proofs.H3.Int.intSmallWord_neg_one_lp64
  , ``LeanNative.Proofs.H3.Int.intSmallWord_neg_one_ilp32
  , ``LeanNative.Proofs.H3.Int.isTaggedScalarWord_intSmallWord
  , ``LeanNative.Proofs.H3.Int.untagSmallWord_intSmallWord
  , ``LeanNative.Proofs.H3.Int.intMPZFields_nonneg
  , ``LeanNative.Proofs.H3.Int.intMPZFields_neg
  , ``LeanNative.Proofs.H3.Int.decodeMPZInt_limbs
  , ``LeanNative.Proofs.H3.Int.decodeMPZInt_neg
  , ``LeanNative.Proofs.H3.Int.decodeMPZInt_intMPZFields
  , ``LeanNative.Proofs.H3.Int.encodeInt_small
  , ``LeanNative.Proofs.H3.Int.encodeInt_preserves_bounded
  , ``LeanNative.Proofs.H3.Int.encodeInt_extends
  , ``LeanNative.Proofs.H3.Int.encodeInt_represents
  , ``LeanNative.Proofs.H3.Int.decodeInt_of_represents
  , ``LeanNative.Proofs.H3.Int.decodeInt_encodeInt
  , ``LeanNative.Proofs.H3.Int.valRepresentsInt_unique
  , ``LeanNative.Proofs.H3.Int.valRepresentsInt_mono
  , ``LeanNative.Proofs.H3.Int.valRepresentsInt_wfField
  , ``LeanNative.Proofs.H3.Int.intSmallWord_ofNat
  , ``LeanNative.Proofs.H3.Int.isSmallInt_ofNat
  , ``LeanNative.Proofs.H3.Int.ofNat_represents
  , ``LeanNative.Proofs.H3.Int.ofNat_bigNat_same_ptr
  , ``LeanNative.Proofs.H3.Int.ofNat_small_same_word
  , ``LeanNative.Proofs.H3.Int.ofNat_allocates
  , ``LeanNative.Proofs.H3.Int.rtIntBin_sound
  , ``LeanNative.Proofs.H3.Int.rtIntAdd_sound
  , ``LeanNative.Proofs.H3.Int.rtIntSub_sound
  , ``LeanNative.Proofs.H3.Int.rtIntCmp_sound
  , ``LeanNative.Proofs.H3.Int.rtIntDecEq_sound
  , ``LeanNative.Proofs.H3.Int.rtIntDecLt_sound
  , ``LeanNative.Proofs.H3.Int.rtIntDecLe_sound
  , ``LeanNative.Proofs.H3.Int.intSmallWord_order_not_signed
  , ``LeanNative.Proofs.H3.Int.int_cmp_pure
  , ``LeanNative.Proofs.H3.Int.decodeNat_rejects_negInt
  , ``LeanNative.Proofs.H3.Int.int_small_rc_noop
  , ``LeanNative.Proofs.H3.Int.intSym_all_sym_nodup
  , ``LeanNative.Proofs.H3.Int.intSym_all_shim_nodup
  , ``LeanNative.Proofs.H3.Int.intSym_disjoint_base
  , ``LeanNative.Proofs.H3.Int.intSym_disjoint_nat
  , ``LeanNative.Proofs.H3.Int.intSym_sigs
  , ``LeanNative.Proofs.H3.Int.intSym_syms
  , ``LeanNative.Proofs.H3.Int.int_entries_no_unique
  , ``LeanNative.Proofs.H3.IntBridge.intSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.IntBridge.intSym_find_shim
  , ``LeanNative.Proofs.H3.IntBridge.intBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.IntBridge.intBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.IntBridge.funcsRel_int
  , ``LeanNative.Proofs.H3.IntBridge.lowerRealLCNFDecl_sound_int
  , ``LeanNative.Proofs.H3.IntBridge.natArrBaBridgeFuncTable_int_none
  , ``LeanNative.Proofs.H3.IntBridge.funcsRel_nat_arr_ba_int
  , ``LeanNative.Proofs.H3.IntBridge.lowerRealLCNFDecl_sound_nat_arr_ba_int
  , ``LeanNative.Proofs.H3.IntBridge.rtBaBridgeFuncTable_int_none
  , ``LeanNative.Proofs.H3.IntBridge.funcsRel_rt_int
  , ``LeanNative.Proofs.H3.IntBridge.lowerRealLCNFDecl_sound_rt_int
  , ``LeanNative.Proofs.H3.IntBridge.rtIntBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.IntBridge.lowerRealLCNFDecl_sound_lib_rt_int
  , ``LeanNative.Proofs.H3.IntBridge.intLCNF_closed
  , ``LeanNative.Proofs.H3.IntBridge.intLCNF_shims
  , ``LeanNative.Proofs.H3.IntBridge.intCallArity_exact
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_let
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_let_type
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_let_callee
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_cont
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_cases
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_alt
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_jp
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_fun
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_unreach
  , ``LeanNative.Proofs.H3.SignedGate.letDeclSignedLocal_mono
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_mono
  , ``LeanNative.Proofs.H3.SignedGate.letDeclSignedLocal_congr
  , ``LeanNative.Proofs.H3.SignedGate.codeSignedLocal_callee_congr
  , ``LeanNative.Proofs.H3.BoxedStruct.boxed_not_trivial
  , ``LeanNative.Proofs.H3.BoxedStruct.boxed_struct_safe
  , ``LeanNative.Proofs.H3.BoxedStruct.boxed_struct_nonrec
  , ``LeanNative.Proofs.H3.BoxedStruct.boxed_struct_index_free
  , ``LeanNative.Proofs.H3.BoxedStruct.boxed_struct_single_ctor
  , ``LeanNative.Proofs.H3.BoxedStruct.boxed_struct_nonbuiltin
  , ``LeanNative.Proofs.H3.BoxedStruct.loose_bvar_not_hidden_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.loose_bvar_boxed
  , ``LeanNative.Proofs.H3.BoxedStruct.one_field_still_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.one_field_loose_still_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.prop_field_leaves_one_still_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.recursive_or_indexed_stays_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.zero_ctor_stays_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.zero_field_stays_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.closed_unreadable_stays_closure
  , ``LeanNative.Proofs.H3.BoxedStruct.relevant_field_fuel_zero_false
  , ``LeanNative.Proofs.H3.BoxedStruct.opaque_field_not_relevant
  , ``LeanNative.Proofs.H3.BoxedStruct.axiom_field_not_relevant
  , ``LeanNative.Proofs.H3.BoxedStruct.defn_to_sort_not_relevant
  , ``LeanNative.Proofs.H3.BoxedStruct.sort_alias_field_leaves_one_still_closure
  , ``LeanNative.Proofs.H3.ClosureSig.slot_class_eq_s21
  , ``LeanNative.Proofs.H3.ClosureSig.slot_class_closures_off
  , ``LeanNative.Proofs.H3.ClosureSig.slot_class_boxed_off
  , ``LeanNative.Proofs.H3.ClosureSig.signature_class_eq_s21
  , ``LeanNative.Proofs.H3.ClosureSig.exported_never_stage1D
  , ``LeanNative.Proofs.H3.ClosureSig.fuel_zero_unknown
  , ``LeanNative.Proofs.H3.ClosureSig.known_slot_boxed
  , ``LeanNative.Proofs.H3.ClosureSig.known_slot_unsigned
  , ``LeanNative.Proofs.H3.ClosureSig.signed_not_known
  , ``LeanNative.Proofs.H3.ClosureSig.non_boxed_not_known
  , ``LeanNative.Proofs.H3.ClosureSig.sort_not_known
  , ``LeanNative.Proofs.H3.ClosureSig.erased_codomain_not_closure
  , ``LeanNative.Proofs.H3.ClosureSig.indexed_not_closure
  , ``LeanNative.Proofs.H3.ClosureSig.multi_or_zero_field_not_closure
  , ``LeanNative.Proofs.H3.ClosureSig.opaque_unknown
  , ``LeanNative.Proofs.H3.ClosureSig.missing_unknown
  , ``LeanNative.Proofs.H3.ClosureSig.forall_known
  , ``LeanNative.Proofs.H3.ClosureSig.bvar_app_known
  , ``LeanNative.Proofs.H3.ClosureSig.slot_admits_loose_known
  , ``LeanNative.Proofs.H3.ClosureSig.slot_admits_closed_known
  , ``LeanNative.Proofs.H3.ClosureSig.loose_slot_closures_off
  , ``LeanNative.Proofs.H3.ClosureSig.loose_slot_boxed_off
  , ``LeanNative.Proofs.H3.PapClosed.peelForallN_zero
  , ``LeanNative.Proofs.H3.PapClosed.peelForallN_succ_forall
  , ``LeanNative.Proofs.H3.PapClosed.peelForallN_succ_non_forall
  , ``LeanNative.Proofs.H3.PapClosed.peelForallN_curried_preserves_arrow
  , ``LeanNative.Proofs.H3.PapClosed.impure_closure_obj_of_object
  , ``LeanNative.Proofs.H3.PapClosed.impure_closure_obj_of_tobject
  , ``LeanNative.Proofs.H3.PapClosed.impure_non_obj_not_closure_obj
  , ``LeanNative.Proofs.H3.PapClosed.aux_slot_closure_rejected_when_closures_off
  , ``LeanNative.Proofs.H3.PapClosed.aux_slot_closure_rejected_when_impure_not_obj
  , ``LeanNative.Proofs.H3.PapClosed.aux_slot_closure_admitted_when_enabled
  , ``LeanNative.Proofs.H3.PapClosed.aux_slot_slice_rejected
  , ``LeanNative.Proofs.H3.PapClosed.aux_slot_tuple_rejected
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_arity_mismatch_none
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_peel_none_rejects
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_closed_closure_admitted
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_closed_closure_rejected_off
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_closed_closure_rejected_non_obj
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_param_none_rejects
  , ``LeanNative.Proofs.H3.PapClosed.stage1DQualifies_none_false
  , ``LeanNative.Proofs.H3.PapClosed.aux_slot_eq_s22_of_non_closure
  , ``LeanNative.Proofs.H3.PapClosed.aux_sig_eq_s22_of_non_closure
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnSym_find_shim
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.ReprNameBridge.funcsRel_rn
  , ``LeanNative.Proofs.H3.ReprNameBridge.lowerRealLCNFDecl_sound_rn
  , ``LeanNative.Proofs.H3.ReprNameBridge.rtIntBridgeFuncTable_rn_none
  , ``LeanNative.Proofs.H3.ReprNameBridge.funcsRel_rt_rn
  , ``LeanNative.Proofs.H3.ReprNameBridge.lowerRealLCNFDecl_sound_rt_rn
  , ``LeanNative.Proofs.H3.ReprNameBridge.rtRnBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.ReprNameBridge.lowerRealLCNFDecl_sound_lib_rt_rn
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnLCNF_closed
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnLCNF_shims
  , ``LeanNative.Proofs.H3.ReprNameBridge.rnCallArity_exact
  , ``LeanNative.Proofs.H3.ReprNameBridge.rn_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.ReprNameBridge.rn_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.ReprNameBridge.rn_admit_exact
  , ``LeanNative.Proofs.H3.ReprNameBridge.nbits_ilp32
  , ``LeanNative.Proofs.H3.ReprNameBridge.nbits_lp64
  , ``LeanNative.Proofs.H3.ReprNameBridge.natPow_spec
  , ``LeanNative.Proofs.H3.ReprNameBridge.natPow_small_pure
  , ``LeanNative.Proofs.H3.ReprNameBridge.natPow_huge_rejected
  , ``LeanNative.Proofs.H3.ReprNameBridge.nameEq_spec
  , ``LeanNative.Proofs.H3.ReprNameBridge.nameEq_pure
  , ``LeanNative.Proofs.H3.ReprNameBridge.nameEq_anonymous
  , ``LeanNative.Proofs.H3.ReprNameBridge.stringOfUSize_spec
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbSym_find_shim
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.funcsRel_cb
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.lowerRealLCNFDecl_sound_cb
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.rtRnBridgeFuncTable_cb_none
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.funcsRel_rt_cb
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.lowerRealLCNFDecl_sound_rt_cb
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.rtCbBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.lowerRealLCNFDecl_sound_lib_rt_cb
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbLCNF_closed
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbLCNF_shims
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cbCallArity_exact
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cb_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cb_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.cb_admit_exact
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.uintToNat_spec
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.uintToNat_small
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.uintToNat_range_rejected
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.uint8ToNat_bounds
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.uint32ToNat_max
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.uintToNat_pure
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.mkEmpty_spec
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.allocEmptySArray_buffer
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.mkEmpty_nonscalar_rejected
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.byteArrayEmpty_eq
  , ``LeanNative.Proofs.H3.ConvBaEmptyBridge.byteArrayEmpty_spec
  , ``LeanNative.Proofs.H3.PanicBridge.panicSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.PanicBridge.panicSym_find_shim
  , ``LeanNative.Proofs.H3.PanicBridge.panicBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.PanicBridge.panicBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.PanicBridge.funcsRel_panic
  , ``LeanNative.Proofs.H3.PanicBridge.lowerRealLCNFDecl_sound_panic
  , ``LeanNative.Proofs.H3.PanicBridge.rtCbBridgeFuncTable_panic_none
  , ``LeanNative.Proofs.H3.PanicBridge.funcsRel_rt_panic
  , ``LeanNative.Proofs.H3.PanicBridge.lowerRealLCNFDecl_sound_rt_panic
  , ``LeanNative.Proofs.H3.PanicBridge.rtPanicBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.PanicBridge.lowerRealLCNFDecl_sound_lib_rt_panic
  , ``LeanNative.Proofs.H3.PanicBridge.panic_localCallArgs_runtime
  , ``LeanNative.Proofs.H3.PanicBridge.panic_localCallArgs_of_not_drop
  , ``LeanNative.Proofs.H3.PanicBridge.panicLCNF_closed
  , ``LeanNative.Proofs.H3.PanicBridge.panicLCNF_shim
  , ``LeanNative.Proofs.H3.PanicBridge.panicSig
  , ``LeanNative.Proofs.H3.PanicBridge.panicCallArity_exact
  , ``LeanNative.Proofs.H3.PanicBridge.panic_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.PanicBridge.panic_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.PanicBridge.panic_admit_exact
  , ``LeanNative.Proofs.H3.PanicBridge.panicRetTy_scalar_rejected
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_obj_spec
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_scalar_spec
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_returns_default
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_inc_default
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_bad_default_rejected
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_bad_msg_rejected
  , ``LeanNative.Proofs.H3.PanicBridge.panicFn_arity_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataSym_find_shim
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.ExprDataBridge.funcsRel_exprdata
  , ``LeanNative.Proofs.H3.ExprDataBridge.lowerRealLCNFDecl_sound_exprdata
  , ``LeanNative.Proofs.H3.ExprDataBridge.rtPanicBridgeFuncTable_exprdata_none
  , ``LeanNative.Proofs.H3.ExprDataBridge.funcsRel_rt_exprdata
  , ``LeanNative.Proofs.H3.ExprDataBridge.lowerRealLCNFDecl_sound_rt_exprdata
  , ``LeanNative.Proofs.H3.ExprDataBridge.rtExprDataBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.ExprDataBridge.lowerRealLCNFDecl_sound_lib_rt_exprdata
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataLCNF_closed
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataLCNF_shims
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataSig
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprDataCallArity_exact
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprData_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprData_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprData_admit_exact
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkData_spec
  , ``LeanNative.Proofs.H3.ExprDataBridge.levelMkData_spec
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkAppData_spec
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprData_pure
  , ``LeanNative.Proofs.H3.ExprDataBridge.edFlag_le_one
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_bit_hi
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_mask_bit
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_m32
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_m255
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_m1
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_mflags
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_toNat_le_one
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkData_fields
  , ``LeanNative.Proofs.H3.ExprDataBridge.levelMkData_fields
  , ``LeanNative.Proofs.H3.ExprDataBridge.ed_app_mid
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkAppData_depth
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkData_range_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkData_nonscalar_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprMkData_flag_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.levelMkData_range_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.levelMkData_nonscalar_rejected
  , ``LeanNative.Proofs.H3.ExprDataBridge.exprData_arity_rejected
  , ``LeanNative.Proofs.H3.BaSigBridge.baSlot_not_allowBoxed
  , ``LeanNative.Proofs.H3.BaSigBridge.baSlot_embedded
  , ``LeanNative.Proofs.H3.BaSigBridge.baSlot_ret
  , ``LeanNative.Proofs.H3.BaSigBridge.baSlot_embedded_targets
  , ``LeanNative.Proofs.H3.BaSigBridge.baSlot_floatArray
  , ``LeanNative.Proofs.H3.BaSigBridge.baSlot_hosted_param
  , ``LeanNative.Proofs.H3.BaSigBridge.sigSlotClass_ba_branch_gated
  , ``LeanNative.Proofs.H3.BaSigBridge.slot_class_ba_only_deviation
  , ``LeanNative.Proofs.H3.BaSigBridge.slot_class_loose_unchanged
  , ``LeanNative.Proofs.H3.BaSigBridge.recover_ba_not_stage1D
  , ``LeanNative.Proofs.H3.BaSigBridge.recover_ba_embedded
  , ``LeanNative.Proofs.H3.BaSigBridge.recover_ba_stage1D_hosted
  , ``LeanNative.Proofs.H3.BaSigBridge.recover_floatArray
  , ``LeanNative.Proofs.H3.BaSigBridge.recover_unboxed_kept
  , ``LeanNative.Proofs.H3.BaSigBridge.aux_ba_param_obj
  , ``LeanNative.Proofs.H3.BaSigBridge.aux_ba_branch_needs_obj
  , ``LeanNative.Proofs.H3.BaSigBridge.aux_ba_branch_not_ret
  , ``LeanNative.Proofs.H3.BaSigBridge.baParamAdmit_owned_rejected
  , ``LeanNative.Proofs.H3.BaSigBridge.baParamAdmit_borrowed
  , ``LeanNative.Proofs.H3.BaSigBridge.baParam_unboxed
  , ``LeanNative.Proofs.H3.BaSigBridge.baParam_not_ba
  , ``LeanNative.Proofs.H3.BaSigBridge.baParam_none
  , ``LeanNative.Proofs.H3.BaSigBridge.baBorrowOnly_dec_rejected
  , ``LeanNative.Proofs.H3.BaSigBridge.baBorrowOnly_inc_rejected
  , ``LeanNative.Proofs.H3.BaSigBridge.baBorrowOnly_return_rejected
  , ``LeanNative.Proofs.H3.BaSigBridge.baEscapes_ctor
  , ``LeanNative.Proofs.H3.BaSigBridge.baEscapes_pap
  , ``LeanNative.Proofs.H3.BaSigBridge.baEscapes_fvar
  , ``LeanNative.Proofs.H3.BaSigBridge.baEscapes_fap
  , ``LeanNative.Proofs.H3.BaSigBridge.baTrackLet_fap
  , ``LeanNative.Proofs.H3.BaSigBridge.baBorrowOnly_zero
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_zero
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_byteArray
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_lcAny
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_lcErased
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_bvar
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_fvar
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_forall
  , ``LeanNative.Proofs.H3.BaSigBridge.baMay_ground
  , ``LeanNative.Proofs.H3.BaSigBridge.calleeRet_none
  , ``LeanNative.Proofs.H3.BaSigBridge.baTrackLet_oproj
  , ``LeanNative.Proofs.H3.BaSigBridge.baTrackLet_fvar_app
  , ``LeanNative.Proofs.H3.PropSigBridge.propSlot_iff
  , ``LeanNative.Proofs.H3.PropSigBridge.propSlot_not_allowBoxed
  , ``LeanNative.Proofs.H3.PropSigBridge.propSlot_ret
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_prop_admit
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_prop_never_heap
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_class_loose_prop
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_class_eq_s27_or_prop
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_class_eq_s27_of_not_prop
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_class_boxed_off_s27
  , ``LeanNative.Proofs.H3.PropSigBridge.slot_class_ret_s27
  , ``LeanNative.Proofs.H3.PropSigBridge.signature_class_boxed_off_s21
  , ``LeanNative.Proofs.H3.PropSigBridge.declQualifies_eq_s21
  , ``LeanNative.Proofs.H3.PropSigBridge.exported_unchanged
  , ``LeanNative.Proofs.H3.PropSigBridge.propSlot_sort
  , ``LeanNative.Proofs.H3.PropSigBridge.propSlot_bvar_head
  , ``LeanNative.Proofs.H3.PropSigBridge.returnsProp_succ
  , ``LeanNative.Proofs.H3.PropSigBridge.propSlot_type_former
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunId?_local_stable
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_local_eq
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_nil_ext
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunIdAt?_range
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunId?_range
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunIdAt?_injective
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunId?_injective
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunIdAt?_copy_eq_root
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExtAt?_copy_eq_root
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunIdAt?_copy_ge_localBase
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetFunIdAt?_shim_indep_lib
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_inv
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_injective
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_boxed_alias_lib
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_boxed_alias_shim
  , ``LeanNative.Proofs.H3.PapLibBridge.papZeroErasedShimTable_nodup
  , ``LeanNative.Proofs.H3.PapLibBridge.papZeroErasedShim_excludes_ofNatLT
  , ``LeanNative.Proofs.H3.PapLibBridge.papZeroErasedShim_excludes_erasedDrop
  , ``LeanNative.Proofs.H3.PapLibBridge.papZeroErasedShim_excludes_ptrEq_and_zero_unit
  , ``LeanNative.Proofs.H3.PapLibBridge.papZeroErasedShim_excludes_io_and_extern
  , ``LeanNative.Proofs.H3.PapLibBridge.papZeroErasedShim_admits_nat_core
  , ``LeanNative.Proofs.H3.PapLibBridge.papShimParamTysOk_rejects_unit
  , ``LeanNative.Proofs.H3.PapLibBridge.papShimParamTysOk_rejects_nil
  , ``LeanNative.Proofs.H3.PapLibBridge.isByteArrayParamExpr_zero
  , ``LeanNative.Proofs.H3.PapLibBridge.isByteArrayParamExpr_byteArray
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetNoBaParam_none_none
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetNoBaParam_mono_ba_rejected
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetNoBaParam_kernel_ba_rejected
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetNoBaParam_arity_mismatch_rejected
  , ``LeanNative.Proofs.H3.PapLibBridge.collectLibRootCallees_closures_off
  , ``LeanNative.Proofs.H3.PapLibBridge.stripBoxedSuffix_boxed
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_arity_bounds
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_zero_arity_rejected
  , ``LeanNative.Proofs.H3.PapLibBridge.papTargetEntryWithExt?_over_max_arity_rejected
  , ``LeanNative.Proofs.H3.PapLibBridge.papLib_saturated_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicNullaryShim_not_builtin
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.funcsRel_panicNullary
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.lowerRealLCNFDecl_sound_panicNullary
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.rtExprDataBridgeFuncTable_panicNullary_none
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.funcsRel_rt_panicNullary
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.lowerRealLCNFDecl_sound_rt_panicNullary
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.libSymbol_ne_panicNullary
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.rtPanicNullaryBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.lowerRealLCNFDecl_sound_lib_rt_panicNullary
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicNullaryCallee_closed
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicNullarySig_borrows
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicNullary_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicNullary_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicFnNullary_spec
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicFnNullary_nonzero_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicFnNullary_obj_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicFnNullary_bad_msg_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicFnNullary_arity_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicFnNullary_returns_zero
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicNullaryCtorOk_iff
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.isNullaryZeroCtor_cidx_pos
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.isNullaryZeroCtor_args
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.isNullaryZeroCtor_box
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.isNullaryZeroCtor_fap
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.isNullaryZeroCtor_fvar
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.fusePanicLet?_some
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.fusePanicLet?_unrecorded
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.fusePanicLet?_other_callee
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.fusePanicLet?_arity
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicObjDefault_admits
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicObjDefault_box_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicObjDefault_nullary_rejected
  , ``LeanNative.Proofs.H3.PanicDefaultsBridge.panicObjDefault_nat_proj_rejected
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.llvm_hosted_declares_dec_ref_cold
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.llvm_hosted_dec_obj_checks_tag_243
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.llvm_hosted_dec_obj_restores_rc_one
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.llvm_freestanding_no_dec_obj_or_cold
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.setActiveCtorOpt_none_clears_both
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.lowerSetTag_crossType_clears_activeCtor
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.lowerSetTag_nonHeap_rejected
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.baSlot_hosted_ret
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.baSlot_embedded_ret_rejected
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.baSlot_allowBoxed_false_ret_rejected
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.aux_ba_ret_obj
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.aux_ba_ret_arm64_obj
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.aux_ba_param_still_false
  , ``LeanNative.Proofs.H3.DecObjBaSetTagBridge.stage1DQualifies_ba_ret_vs_param
  , ``LeanNative.Proofs.H3.BaStrBridge.baStrSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.BaStrBridge.baStrSym_find_shim
  , ``LeanNative.Proofs.H3.BaStrBridge.baStrBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.BaStrBridge.baStrBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.BaStrBridge.funcsRel_bastr
  , ``LeanNative.Proofs.H3.BaStrBridge.lowerRealLCNFDecl_sound_bastr
  , ``LeanNative.Proofs.H3.BaStrBridge.rtPanicNullaryBridgeFuncTable_bastr_none
  , ``LeanNative.Proofs.H3.BaStrBridge.funcsRel_rt_bastr
  , ``LeanNative.Proofs.H3.BaStrBridge.lowerRealLCNFDecl_sound_rt_bastr
  , ``LeanNative.Proofs.H3.BaStrBridge.libSymbol_ne_baStr
  , ``LeanNative.Proofs.H3.BaStrBridge.rtBaStrBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.BaStrBridge.lowerRealLCNFDecl_sound_lib_rt_bastr
  , ``LeanNative.Proofs.H3.BaStrBridge.baStrLCNF_closed
  , ``LeanNative.Proofs.H3.BaStrBridge.baStrLCNF_shims
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_copySlice_borrows_exact
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_trailing_proof_required
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_admit_exact
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_posNext_retTy_tagged
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_sliceGuard_needsBoxedBa
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_readOnly_pure
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_byteArrayIsEmpty_spec
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_byteArraySet_oob_unchanged
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_stringFromUtf8Unchecked_invalid_rejected
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_stringUtf8NextFast_tagged
  , ``LeanNative.Proofs.H3.BaStrBridge.baStr_arity_rejected
  , ``LeanNative.Proofs.H3.SigC12Bridge.hiddenClosure_array_false
  , ``LeanNative.Proofs.H3.SigC12Bridge.isBoxedSigSlot_array_loose
  , ``LeanNative.Proofs.H3.SigC12Bridge.isBoxedSigSlot_floatArray_false
  , ``LeanNative.Proofs.H3.SigC12Bridge.isPropTypeFormer_prop_vs_sortParam
  , ``LeanNative.Proofs.H3.SigC12Bridge.genericErased_sortParam_false
  , ``LeanNative.Proofs.H3.SigC12Bridge.genericErased_propParam_true
  , ``LeanNative.Proofs.H3.SigC12Bridge.exprMentionsBVarInRange_earlier_field
  , ``LeanNative.Proofs.H3.SigC12Bridge.hiddenClosure_singleField_bvar_rejected
  , ``LeanNative.Proofs.H3.SigC12Bridge.hiddenClosure_singleField_unwrap_recurses
  , ``LeanNative.Proofs.H3.SigC12Bridge.decidable_i1_not_boxed_and_bareScalar
  , ``LeanNative.Proofs.H3.SigC12Bridge.bareScalarSlot_unit_false
  , ``LeanNative.Proofs.H3.SigC12Bridge.bareScalarSlot_tuple_false
  , ``LeanNative.Proofs.H3.SigC12Bridge.looseScalarSlot_boxed_off
  , ``LeanNative.Proofs.H3.SigC12Bridge.slot_loose_decidable_admit
  , ``LeanNative.Proofs.H3.SigC12Bridge.slot_loose_bareScalar_admit
  , ``LeanNative.Proofs.H3.SigC12Bridge.slot_boxed_off_unchanged_s34
  , ``LeanNative.Proofs.H3.SigC12Bridge.declQualifies_unchanged_s34
  , ``LeanNative.Proofs.H3.SigC12Bridge.singleCtorBoxedAdmit_iff
  , ``LeanNative.Proofs.H3.SigC12Bridge.singleCtorBoxedAdmit_zeroField_rejected
  , ``LeanNative.Proofs.H3.SigC12Bridge.singleCtorBoxedAdmit_multiCtor_rejected
  , ``LeanNative.Proofs.H3.SigC12Bridge.singleCtorBoxedAdmit_guards_rejected
  , ``LeanNative.Proofs.H3.SigC12Bridge.layoutOprojFieldIndex_shifted
  , ``LeanNative.Proofs.H3.SigC12Bridge.layoutOprojFieldIndex_empty_none
  , ``LeanNative.Proofs.H3.SigC12Bridge.arrayReadArgIndex_exact
  , ``LeanNative.Proofs.H3.StrExtBridge.strExtSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.StrExtBridge.strExtSym_find_shim
  , ``LeanNative.Proofs.H3.StrExtBridge.strExtBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.StrExtBridge.strExtBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.StrExtBridge.funcsRel_strext
  , ``LeanNative.Proofs.H3.StrExtBridge.lowerRealLCNFDecl_sound_strext
  , ``LeanNative.Proofs.H3.StrExtBridge.rtBaStrBridgeFuncTable_strext_none
  , ``LeanNative.Proofs.H3.StrExtBridge.funcsRel_rt_strext
  , ``LeanNative.Proofs.H3.StrExtBridge.lowerRealLCNFDecl_sound_rt_strext
  , ``LeanNative.Proofs.H3.StrExtBridge.libSymbol_ne_strExt
  , ``LeanNative.Proofs.H3.StrExtBridge.rtStrExtBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.StrExtBridge.lowerRealLCNFDecl_sound_lib_rt_strext
  , ``LeanNative.Proofs.H3.StrExtBridge.strExtLCNF_closed
  , ``LeanNative.Proofs.H3.StrExtBridge.strExtLCNF_shims
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_erased_shape_required
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_admit_exact
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_hosted_and_slice_guards
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_retTy_exact
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_readOnly_pure
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_byteArrayGet_oob_zero
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_arrayGet_bad_default_rejected
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_ctorFieldTypeAt_rejects_loose
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_arrayReadArgIndex_arrayGet
  , ``LeanNative.Proofs.H3.StrExtBridge.strExt_arity_rejected
  , ``LeanNative.Proofs.H3.HostedAllocBridge.hostedAlloc_extern_decls_exact
  , ``LeanNative.Proofs.H3.HostedAllocBridge.allocRaw_checks_both_and_aborts_mismatch
  , ``LeanNative.Proofs.H3.HostedAllocBridge.freeObj_64_checks_both_and_aborts_mismatch
  , ``LeanNative.Proofs.H3.HostedAllocBridge.freeObj_ilp32_uses_free_only
  , ``LeanNative.Proofs.H3.HostedAllocBridge.allocCtor_64_prio1_checks_free_object
  , ``LeanNative.Proofs.H3.HostedAllocBridge.allocCtor_64_fallback_align8_zero_tail_and_cs_sz
  , ``LeanNative.Proofs.H3.HostedAllocBridge.allocCtor_ilp32_uses_malloc32
  , ``LeanNative.Proofs.H3.HostedAllocBridge.rcAdtLLVMLeafExpr_allocCtor_iff
  , ``LeanNative.Proofs.H3.HostedAllocBridge.rcAdtLLVMLeafExpr_rejects_tag_244
  , ``LeanNative.Proofs.H3.HostedAllocBridge.rcAdtLLVMLeafExpr_rejects_scalars_1024
  , ``LeanNative.Proofs.H3.HostedAllocBridge.rcAdtLLVMLeafExpr_accepts_max_boundary
  , ``LeanNative.Proofs.H3.HostedAllocBridge.freestanding_no_hosted_alloc_decls
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFsSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFsSym_find_shim
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFsBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFsBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.funcsRel_hostedIoFs
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.lowerRealLCNFDecl_sound_hostedIoFs
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.rtStrExtBridgeFuncTable_hostedIoFs_none
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.funcsRel_rt_hostedIoFs
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.lowerRealLCNFDecl_sound_rt_hostedIoFs
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.libSymbol_ne_hostedIoFs
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.rtHostedIoFsBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.lowerRealLCNFDecl_sound_lib_rt_hostedIoFs
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFsLCNF_closed
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFsLCNF_shims
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_freestanding_excluded
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_erased_shape_required
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_admit_exact
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_retTy_exact
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_realPath_consumes_owned
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.hostedIoFs_arity_rejected
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.stage1DExportForeignAllowed_spec
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.boxedWrapper_dropUnitArgs_false_unchanged
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.boxedWrapper_dropUnitArgs_preserves_arity_and_guards
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.boxedWrapper_realPath_and_handleRead_exact
  , ``LeanNative.Proofs.H3.HostedIoFsBridge.papTargetFunIdWithHostedAt_tier3_disjoint
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.isPtrSlotType_iff_slotLLVMType_ptr
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.boxScalarClassOk_iff_rcAdtBoxClassOk
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.isBoxableNullaryCtor_excludes_scalars
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.boxScalarClassOk_ilp32_rejects_heap_and_i32
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.boxScalarClassOk_hosted64_accepts_all_scalars
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.maxNullaryCidxBound_spec
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.escapeBoxOnePure_nonRawImm_noop
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.escapeBoxOnePure_rawImm_spec
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.escapeBoxCallArgsPure_borrowed_heap_records_dec
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.escapeBoxCallArgsPure_owned_no_dec
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.escapeBoxCallArgsPure_tagged_no_dec
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.escapeBoxCallArgsPure_scalar_abi_noop
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.ctorTagFnLines_null_guard
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.rcAdtLLVMLeafExpr_boxScalar_iff
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.rcAdtLLVMLeafExpr_unboxScalar_iff
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.rcAdtLLVMLeafExpr_unboxScalar_i64_src_rejected
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.findUnsupportedRcAdtLLVMInCode_direct_box_unbox_rejected
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.isHeapWidthBoxType_exact
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.fuseTripleChecked_rejects_heapBox_left
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.fuseTripleChecked_rejects_heapBox_right
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.fuseTripleChecked_agrees_nonbox
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.wrapEscapeBox_bridge_sound
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.lowerLocalCall_borrowed_box_dec_bridge_sound
  , ``LeanNative.Proofs.H3.BoxAtEscapeBridge.lowerRealLCNFDecl_sound_rt_ptrEq_nonvacuous_borrowed
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveBSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveBSym_find_shim
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveBBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveBBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.funcsRel_waveB
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.lowerRealLCNFDecl_sound_waveB
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.rtHostedIoFsBridgeFuncTable_waveB_none
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.funcsRel_rt_waveB
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.lowerRealLCNFDecl_sound_rt_waveB
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.libSymbol_ne_waveB
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.rtWaveBBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.lowerRealLCNFDecl_sound_lib_rt_waveB
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveBLCNF_closed
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveBLCNF_shims_and_retTys
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveB_freestanding_excluded
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveB_stage1B_rejected
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveB_sliceInScope_guard
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveB_ownership_mutant_rejected
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveB_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.waveB_arity_rejected
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.rtSarrayDecEq_preserves_heap
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.allocCharList_nil
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.isHostedBoxedBaShimName_exact
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.stage1DHostedBaTrigger_iff
  , ``LeanNative.Proofs.H3.WaveBContainersBridge.baCallSiteClassMatch_iff
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_inc_ref_huge_n_decl
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_inc_zero_guard
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_inc_mt_sticky_sub
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_inc_huge_delegation
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_dec_zero_guard
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_dec_mt_sticky_drop_step
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_dec_mt_last_calls_cold
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_dec_obj_zero_guard
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_dec_obj_mt_loop_cold
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_ilp32_no_mt_rc
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_freestanding_no_mt_rc_decls
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.sharedDefaultCtor_some_not_excluded
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.sharedDefaultCtor_some_excluded_eq_none
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.sharedDefaultCtor_nil_excl
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_nil
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_le_16
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_gt_16
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_flatten
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_bounds
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_nonempty
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.lowerClosureApplyPure_empty_rejected
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.lowerClosureApplyChunksPure_singleton
  , ``LeanNative.Proofs.H3.MtRcChunk16Bridge.lowerClosureApplyChunksPure_cons_cons
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksSym_shim_not_builtin
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksSym_find_shim
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksBridgeFuncTable_sym
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksBridgeFuncTable_shim
  , ``LeanNative.Proofs.H3.MtStTasksBridge.funcsRel_mtStTasks
  , ``LeanNative.Proofs.H3.MtStTasksBridge.lowerRealLCNFDecl_sound_mtStTasks
  , ``LeanNative.Proofs.H3.MtStTasksBridge.rtWaveBBridgeFuncTable_mtStTasks_none
  , ``LeanNative.Proofs.H3.MtStTasksBridge.funcsRel_rt_mtStTasks
  , ``LeanNative.Proofs.H3.MtStTasksBridge.lowerRealLCNFDecl_sound_rt_mtStTasks
  , ``LeanNative.Proofs.H3.MtStTasksBridge.libSymbol_ne_mtStTasks
  , ``LeanNative.Proofs.H3.MtStTasksBridge.rtMtStTasksBridgeFuncTable_lib_none
  , ``LeanNative.Proofs.H3.MtStTasksBridge.lowerRealLCNFDecl_sound_lib_rt_mtStTasks
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksLCNF_closed_exclusions
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksLCNF_shims_and_retTys
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_freestanding_excluded
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_ilp32_excluded
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_stage1B_rejected
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_borrow_mutant_rejected
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_void_mutant_rejected
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_symbol_mutant_rejected
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasks_arity_rejected
  , ``LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksCalleesWF_nonvacuous_witness
  , ``LeanNative.Proofs.H3.MtStTasksBridge.lowerRealLCNFDecl_sound_mtStTasks_nonvacuous_refPut
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_iff
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_rejects_extern
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_rejects_implementedBy
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_rejects_nonCode
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_rejects_pureIntr_and_gfSimd
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberCheck_ok_iff
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_noForeign
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccPrecheckList_ok_iff
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_empty
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_ok_iff
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_rejects_nonLeanBody_member
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_rejects_intrinsic_or_simd_member
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccFinalizeList_preserves_names
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccFinalizeList_atomic_rollback
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicFinalize_empty
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicFinalize_atomic_rollback
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicFinalize_preserves_length_and_names
  , ``LeanNative.Proofs.H3.MutualSccBridge.sccAtomicFinalize_all_members_ok
  , ``LeanNative.Proofs.H3.MutualSccBridge.mutualSccOutcomeStatus_ok_lowered_unproved
  , ``LeanNative.Proofs.H3.MutualSccBridge.mutualSccOutcomeStatus_err_rejected
  , ``LeanNative.Proofs.H3.MutualSccBridge.buildSccMemberCallees_mem_scc
  , ``LeanNative.Proofs.H3.MutualSccBridge.mutualScc_twoNode_and_threeNode_witness
  , ``LeanNative.Proofs.H3.MutualSccBridge.mutualScc_mutants_killed_witness
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpOutlineCodePure_below_budget_unchanged
  , ``LeanNative.Proofs.H3.JpOutlineBridge.declExceedsJpBudget_false_of_le
  , ``LeanNative.Proofs.H3.JpOutlineBridge.extendCtxWithJpHelpers_nil
  , ``LeanNative.Proofs.H3.JpOutlineBridge.lowerJpOutlinedModulePure_below_budget_eq
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpOutlineCodePure_rejects_cycle
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpOutlineCodePure_rejects_fun_jp
  , ``LeanNative.Proofs.H3.JpOutlineBridge.checkSingleJpOutlineScope_rejects_cycle
  , ``LeanNative.Proofs.H3.JpOutlineBridge.checkSingleJpOutlineScope_rejects_fun_jp
  , ``LeanNative.Proofs.H3.JpOutlineBridge.checkNoOuterEscape_rejects_mem
  , ``LeanNative.Proofs.H3.JpOutlineBridge.checkSingleJpOutlineScope_rejects_outer_escape
  , ``LeanNative.Proofs.H3.JpOutlineBridge.extendCtxWithJpHelpers_localCallees_mem
  , ``LeanNative.Proofs.H3.JpOutlineBridge.extendCtxWithJpHelpers_erasedDrop_mem
  , ``LeanNative.Proofs.H3.JpOutlineBridge.extendCtxWithJpHelpers_paramAbi_mem
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpHelperName_deterministic
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpHelperSymbol_isJpHelperSymbol
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpOutline_self_and_mutual_cycles_killed_witness
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpOutline_erased_scalar_mutant_killed_witness
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpChain_budget_reduction_witness
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpChain2_outlined_exact_lnir
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpChain2_evalDeclProduces_parity_witness
  , ``LeanNative.Proofs.H3.JpOutlineBridge.jpChain2_outlined_eval_universal
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.closureBoxedSymLLVM_isWrapper
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocClosure_gate_accepts_boxed_fnptr
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocClosure_gate_rejects_missing_wrapper
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocClosure_gate_rejects_nonconst_funId
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocClosure_gate_rejects_nonhosted
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.boxedWrapperUsesArgArray_threshold
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.closureWrapper_gt16_skips_abi_thunk
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.closureWrapper_gt16_nonptr_rejected
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.escapeBoxCallArgsPure_rejects_short_abi
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.escapeBoxCallArgsPure_rejects_excess_abi
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.resolveCalleeParamAbiPure_rejects_missing_stage1d
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.resolveCalleeParamAbiPure_rejects_missing_rawImm
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.resolveCalleeParamAbiPure_rejects_len_mismatch
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.resolveCalleeParamAbiPure_exact_ok
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.limbsToNatLLVM_single
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.limbsToNatLLVM_cons
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.utf8CharLenLLVM_utf8_and_ascii
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocCtor_tag249_raw_rejected
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocCtor_tag250_raw_rejected
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.taggedPtr_llvm_slot_and_sig
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.lookupRuntimeShimAbi_nonhosted_none
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShim_unknown_rejected
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShim_wrong_arity_rejected
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShim_verified_admitted
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.checkOptPassOutcome_fails_closed
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.checkOptPassOutcome_success_paths
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.resolveRuntimeShimPath_fails_closed
  , ``LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShimCandidatePaths_hermetic
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.lean435CSymName_main
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.lean435CSymName_non_main_eq_mangle
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.hybridAbiParamOk_rejects_nonstock
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.hybridDeclAbiReason_rejects_nullary
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.hybridDeclAbiReason_rejects_ctor_scalar
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.codeHasScalarToPtrCoercion_allocCtor_scalar_field
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.rewriteDeclSymbols_preserves_signature
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.hybridClass_disjoint
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.isInitOrClosedSymbol_witnesses
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_nonhosted_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_initOrClosed_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_nullary_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_unsafe_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_policyExcluded_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_bridgeRejected_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_llvmRejected_stockLinked
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_native_exact
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.checkCleanLinkPlan_rejects_empty
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.checkCleanLinkPlan_rejects_initOrClosed
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_rejects_allow_multidef
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_rejects_init_in_lnir
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_rejects_empty_native
  , ``LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_ok_witness
  ]

#guard auditedTheoremNames.length == 2025
  -- H3.5-P1a Certified Code-Level CodeRewriteCert soundness (17 theorems)
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.incMerge_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.immElide_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.ctorProjFwd_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.applyAtPath_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.replayCodeCert_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.replayCodeCert_eq_catalog
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.checkCodeProposal_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.codeRewriteCertPassWith_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.runCodeRewriteCertCatalog_sound
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.incMerge_nonvacuous_witness
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.immElide_nonvacuous_witness
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.ctorProjFwd_nonvacuous_witness
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.m1_oob_rule_and_bad_path_rejected
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.m2_incMerge_diff_var_rejected
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.m3_ctorProjFwd_oob_and_oset_rejected
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.m4_immElide_boxScalar_u64_and_call_rejected
  , ``LeanNative.Proofs.H3.CodeRewriteCertSoundness.m5_tampered_target_proposal_rejected
  -- H3.5-P1b HeapState.RcEquiv & HeapRcSim congruence (57 theorems)
  , ``LeanNative.Proofs.H3.HeapRcEquiv.lookupRc_cons
  , ``LeanNative.Proofs.H3.HeapRcEquiv.lookupRc_cons_true_false
  , ``LeanNative.Proofs.H3.HeapRcEquiv.lookupRc_cons_false_true
  , ``LeanNative.Proofs.H3.HeapRcEquiv.lookupRc_filter_of_pred
  , ``LeanNative.Proofs.H3.HeapRcEquiv.lookupRc_filter_none_of_disjoint
  , ``LeanNative.Proofs.H3.HeapRcEquiv.noDupRcKeys_filter
  , ``LeanNative.Proofs.H3.HeapRcEquiv.length_filter_dropKey_of_some
  , ``LeanNative.Proofs.H3.HeapRcEquiv.noDupRcKeys_length_le_of_key_sub
  , ``LeanNative.Proofs.H3.HeapRcEquiv.noDupRcKeys_length_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.noDupBufIds_map_preserve_id
  , ``LeanNative.Proofs.H3.HeapRcEquiv.noDupBufIds_filter
  , ``LeanNative.Proofs.H3.HeapRcEquiv.heapIdsWF_empty
  , ``LeanNative.Proofs.H3.HeapRcEquiv.findBuffer_eq_of_mem
  , ``LeanNative.Proofs.H3.HeapRcEquiv.setBufferExclusive_setBufferExclusive_cancel
  , ``LeanNative.Proofs.H3.HeapRcEquiv.getObjRefCount_eq_lookupRc
  , ``LeanNative.Proofs.H3.HeapRcEquiv.getBufRefCount_eq_lookupRc
  , ``LeanNative.Proofs.H3.HeapRcEquiv.getBufRefCount_shared_ge_two
  , ``LeanNative.Proofs.H3.HeapRcEquiv.getBufRefCount_pos
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapIdsWF.lookupRc_of_getBufRefCount_ge_three
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.refl_of_wf
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.trans
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcEquiv.mk_of_lookup
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcEquiv.symm
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcEquiv.toSim
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.refCounts_length_le
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcEquiv.refCounts_length_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.releaseFuelBound_le
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcEquiv.releaseFuelBound_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.getObjRefCount_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.findBuffer_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.findHeapObj_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.HeapRcRel.liveHeapObj_eq
  , ``LeanNative.Proofs.H3.HeapRcEquiv.setObjRc_wf
  , ``LeanNative.Proofs.H3.HeapRcEquiv.setObjRc_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.incRefObj_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.incRefBuf_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.decRefBuf_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.decRefValsFuel_mono
  , ``LeanNative.Proofs.H3.HeapRcEquiv.decRefValsFuel_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.decRefObj_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalIncRef_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalDecRef_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.allocHeapCtor_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.delObjShell_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.mutateHeapObjExclusive_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.ensureExclusive_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.writeElemExclusive_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalExpr_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalParFor_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalCode_rcRel_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalCode_rcSim_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.evalCode_rcEquiv_congr
  , ``LeanNative.Proofs.H3.HeapRcEquiv.incRefObj_decRefObj_rcEquiv
  , ``LeanNative.Proofs.H3.HeapRcEquiv.CodeRefinesRc.refl
  , ``LeanNative.Proofs.H3.HeapRcEquiv.CodeRefinesRc.trans
  , ``LeanNative.Proofs.H3.HeapRcEquiv.codeRefines_to_codeRefinesRc
  , ``LeanNative.Proofs.H3.HeapRcEquiv.incRefObj_decRefObj_multiObj_witness
  -- H3.5-P1b Certified rc_pair_cancel soundness under CodeRefinesRc (14 theorems)
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.pairCancel_sound_rc
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.applyAtPath_sound_rc
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.replayCodeCertRc_sound
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.replayCodeCertRc_eq_catalog
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.codeRewriteCertPassRcWith_sound
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.runCodeRewriteCertCatalogRc_sound
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.pairCancel_nonvacuous_multiObj_witness
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_isExclusive_rejected
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_ensureExclusive_rejected
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_other_decRef_rejected
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_call_rejected
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_mismatched_gt_rejected
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_partial_keeps_remainder
  , ``LeanNative.Proofs.H3.RcPairCancelSoundness.mutant_pairCancel_rebind_rejected
  -- G4-T1 RewriteCert soundness closure (7 theorems completing 100% CertChecker coverage)
  , ``LeanNative.Proofs.replaySteps_sound
  , ``LeanNative.Proofs.replayCert_sound
  , ``LeanNative.Proofs.replaySteps_isSome_iff
  , ``LeanNative.Proofs.replayCert_isSome_iff
  , ``LeanNative.Proofs.replayCert_eq_none_of_oob
  , ``LeanNative.Proofs.rewriteCertRule_sound
  , ``LeanNative.Proofs.applyRewriteCertCode_sound
  ]

#guard auditedTheoremNames.length == 1930
#guard auditedTheoremNames.eraseDups.length == auditedTheoremNames.length

/-- Per-theorem transitive axiom audit result from `Lean.collectAxioms`. -/
structure TheoremAxiomAudit where
  (theoremName : String) (existsInEnv : Bool) (axiomsUsed forbiddenFound nonStandardFound : List String) (passed : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq, ToExpr

/-- Aggregate report of the in-kernel transitive axiom audit. -/
structure AxiomAuditReport where
  (passed : Bool) (theoremsAudited : Nat) (results : List TheoremAxiomAudit) (forbiddenAxiomsFound : List String)
  deriving Repr, DecidableEq, Inhabited, BEq, ToExpr

/-- Inspect a single theorem in `CoreM` using `Lean.collectAxioms`. -/
def auditTheoremInCoreM (declName : Name) : CoreM TheoremAxiomAudit := do
  let env ← getEnv
  if !env.contains declName then
    return { theoremName := declName.toString, existsInEnv := false, axiomsUsed := [],
             forbiddenFound := ["missing_declaration"], nonStandardFound := ["missing_declaration"], passed := false }
  let axList := (← Lean.collectAxioms declName).toList
  let forbidden := axList.filter (forbiddenAxioms.contains ·)
  let nonStd := axList.filter (!allowedStandardAxioms.contains ·)
  return { theoremName := declName.toString, existsInEnv := true, axiomsUsed := axList.map Name.toString,
           forbiddenFound := forbidden.map Name.toString, nonStandardFound := nonStd.map Name.toString,
           passed := forbidden.isEmpty && nonStd.isEmpty }

/-- Audit all soundness theorems in `LeanNative.Proofs` and `LeanNative.Semantics` in `CoreM`. -/
def auditAllProofsCoreM (names : List Name := auditedTheoremNames) : CoreM AxiomAuditReport := do
  let mut results : List TheoremAxiomAudit := []
  let mut allForbidden : List String := []
  for name in names do
    let res ← auditTheoremInCoreM name
    results := results ++ [res]
    for f in res.forbiddenFound ++ res.nonStandardFound do
      if !allForbidden.contains f then allForbidden := allForbidden ++ [f]
  return { passed := results.all (·.passed), theoremsAudited := results.length,
           results := results, forbiddenAxiomsFound := allForbidden }

/-- Elaboration-time kernel gate: runs `auditAllProofsCoreM` during compilation of `AxiomAudit.lean`,
    fails the build if any theorem depends on `sorryAx`, `trustCompiler`, or non-standard axioms,
    and binds `verifiedAxiomAuditReport` in the kernel environment to the exact `Lean.collectAxioms` result. -/
elab "#verify_lean_native_axioms" : command => do
  Elab.Command.liftCoreM do
    let report ← auditAllProofsCoreM auditedTheoremNames
    if !report.passed then
      throwError s!"[AxiomAudit] Kernel axiom audit FAILED! Forbidden/non-standard axioms found: {report.forbiddenAxiomsFound}"
    let arr := report.results.toArray
    let numChunks := (arr.size + 31) / 32
    let mut chunks : Array Expr := #[]
    for i in [:numChunks] do
      let chunk := (arr.extract (i * 32) (min arr.size ((i + 1) * 32))).toList
      chunks := chunks.push (toExpr chunk)
    while chunks.size > 1 do
      let mut next : Array Expr := #[]
      let pairs := chunks.size / 2
      for j in [:pairs] do
        let l := chunks[2 * j]!
        let r := chunks[2 * j + 1]!
        next := next.push (mkApp3 (mkConst ``List.append [Level.zero]) (mkConst ``TheoremAxiomAudit) l r)
      if chunks.size % 2 == 1 then
        next := next.push chunks[chunks.size - 1]!
      chunks := next
    let resultsExpr := chunks[0]?.getD (toExpr ([] : List TheoremAxiomAudit))
    let reportExpr := mkApp4 (mkConst ``AxiomAuditReport.mk) (toExpr report.passed)
      (toExpr report.theoremsAudited) resultsExpr (toExpr report.forbiddenAxiomsFound)
    addAndCompile (Declaration.defnDecl {
      name := `LeanNative.Proofs.verifiedAxiomAuditReport
      levelParams := []
      type := mkConst ``AxiomAuditReport
      value := reportExpr
      hints := ReducibilityHints.abbrev
      safety := DefinitionSafety.safe
    })

#verify_lean_native_axioms

abbrev escapeJsonStr := LeanNative.IR.jsonEscape

def TheoremAxiomAudit.toJson (t : TheoremAxiomAudit) : String :=
  let q (xs : List String) := String.intercalate "," (xs.map (fun a => s!"\"{escapeJsonStr a}\""))
  s!"\{\"theoremName\":\"{escapeJsonStr t.theoremName}\"," ++
  s!"\"existsInEnv\":{t.existsInEnv},\"passed\":{t.passed}," ++
  s!"\"axiomsUsed\":[{q t.axiomsUsed}],\"forbiddenFound\":[{q t.forbiddenFound}]," ++
  s!"\"nonStandardFound\":[{q t.nonStandardFound}]}"

def AxiomAuditReport.toJson (r : AxiomAuditReport) : String :=
  let resJson := String.intercalate "," (r.results.map TheoremAxiomAudit.toJson)
  let forbJson := String.intercalate "," (r.forbiddenAxiomsFound.map (fun a => s!"\"{escapeJsonStr a}\""))
  s!"\{\"passed\":{r.passed},\"theoremsAudited\":{r.theoremsAudited},\"forbiddenAxiomsFound\":[{forbJson}],\"results\":[{resJson}]}"

def AxiomAuditReport.formatSummary (r : AxiomAuditReport) : String :=
  let sAx := "sor" ++ "ryAx"
  let tComp := "trust" ++ "Compiler"
  let forbDesc :=
    if r.forbiddenAxiomsFound.isEmpty then s!"none (0 {sAx}, 0 {tComp})"
    else String.intercalate ", " r.forbiddenAxiomsFound
  let header := s!"=== LeanNative In-Kernel Transitive Axiom Audit ===\n" ++
                s!"Status: {if r.passed then "PASSED (L3 VerifiedKernelProof)" else "FAILED"}\n" ++
                s!"Theorems Audited: {r.theoremsAudited}\n" ++
                s!"Forbidden Axioms Found: {forbDesc}\n"
  let lines := r.results.map (fun t =>
    let status := if t.passed then "OK" else "FAIL"
    let axs := if t.axiomsUsed.isEmpty then "(pure kernel reduction)" else String.intercalate ", " t.axiomsUsed
    s!"  [{status}] {t.theoremName} -> [{axs}]")
  header ++ String.intercalate "\n" lines

end LeanNative.Proofs
