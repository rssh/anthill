//! Consolidated per-WI validation tests (WI-244). One submodule per historical wi### test file.

mod common;

// WI-20261002-E1WN0 — the generated families: a directory of its own, not a file of
// `include/`. Its run is `#[ignore]`d (`scripts/families.sh`); what the workspace run
// executes of it loads no program.
#[path = "families/mod.rs"]
mod families;

#[path = "include/parameterized_provides_block_test.rs"]
mod parameterized_provides_block_test;

#[path = "include/tuple_order_test.rs"]
mod tuple_order_test;

#[path = "include/wi638_named_tuple_field_test.rs"]
mod wi638_named_tuple_field_test;

#[path = "include/wi639_distributive_projection_test.rs"]
mod wi639_distributive_projection_test;

#[path = "include/wi009_phase3_builtins_test.rs"]
mod wi009_phase3_builtins_test;

#[path = "include/wi_s4d63_host_boundary_test.rs"]
mod wi_s4d63_host_boundary_test;

#[path = "include/wi_s4d63_rule_variable_type_test.rs"]
mod wi_s4d63_rule_variable_type_test;

#[path = "include/wi_dk0qj_generic_witness_rival_test.rs"]
mod wi_dk0qj_generic_witness_rival_test;
#[path = "include/wi_ftp2s_query_const_value_test.rs"]
mod wi_ftp2s_query_const_value_test;

#[path = "include/wi_s4d63_bridge_routing_test.rs"]
mod wi_s4d63_bridge_routing_test;

#[path = "include/wi_papx0_dot_receiver_split_test.rs"]
mod wi_papx0_dot_receiver_split_test;
#[path = "include/wi_papx0_written_type_member_test.rs"]
mod wi_papx0_written_type_member_test;
#[path = "include/wi_1y96b_eponymous_type_receiver_test.rs"]
mod wi_1y96b_eponymous_type_receiver_test;
#[path = "include/wi_a3fy2_rule_body_type_receiver_test.rs"]
mod wi_a3fy2_rule_body_type_receiver_test;
#[path = "include/wi_rxt6s_dotted_sort_type_value_test.rs"]
mod wi_rxt6s_dotted_sort_type_value_test;
#[path = "include/wi_r653s_paren_less_dot_test.rs"]
mod wi_r653s_paren_less_dot_test;
#[path = "include/wi_tcsgt_structural_bracket_entry_test.rs"]
mod wi_tcsgt_structural_bracket_entry_test;
#[path = "include/wi_qv5w5_sort_parameter_defaults_test.rs"]
mod wi_qv5w5_sort_parameter_defaults_test;
#[path = "include/wi_kpbvx_alias_carries_default_test.rs"]
mod wi_kpbvx_alias_carries_default_test;
#[path = "include/wi_ek43f_alias_variable_parameter_test.rs"]
mod wi_ek43f_alias_variable_parameter_test;
#[path = "include/wi_qk77s_type_member_through_a_denoting_value_test.rs"]
mod wi_qk77s_type_member_through_a_denoting_value_test;
#[path = "include/wi_qk77s_dotted_type_in_a_data_slot_test.rs"]
mod wi_qk77s_dotted_type_in_a_data_slot_test;
#[path = "include/wi_12nkg_arrow_and_tuple_cover_test.rs"]
mod wi_12nkg_arrow_and_tuple_cover_test;
#[path = "include/wi_0gyw1_arrow_provision_labels_test.rs"]
mod wi_0gyw1_arrow_provision_labels_test;
#[path = "include/provision_own_parameter_in_structural_type_test.rs"]
mod provision_own_parameter_in_structural_type_test;
#[path = "include/wi_3tfwv_body_less_bool_goal_test.rs"]
mod wi_3tfwv_body_less_bool_goal_test;
#[path = "include/wi_y6zcd_call_at_several_carriers_test.rs"]
mod wi_y6zcd_call_at_several_carriers_test;
#[path = "include/wi_34822_clause_parameter_one_spelling_test.rs"]
mod wi_34822_clause_parameter_one_spelling_test;
#[path = "include/wi_5jyh9_arrow_row_binding_test.rs"]
mod wi_5jyh9_arrow_row_binding_test;
#[path = "include/wi_jmmhq_value_dot_internal_test.rs"]
mod wi_jmmhq_value_dot_internal_test;
#[path = "include/wi_rm247_data_sort_equation_test.rs"]
mod wi_rm247_data_sort_equation_test;
#[path = "include/wi_4dyr6_every_sort_provides_itself_test.rs"]
mod wi_4dyr6_every_sort_provides_itself_test;
#[path = "include/wi_53w12_type_value_in_clause_test.rs"]
mod wi_53w12_type_value_in_clause_test;
#[path = "include/wi_t70a2_sort_goal_test.rs"]
mod wi_t70a2_sort_goal_test;
#[path = "include/wi_3hn0n_tuple_on_rhs_test.rs"]
mod wi_3hn0n_tuple_on_rhs_test;
#[path = "include/wi_7g99a_unit_is_the_empty_tuple_test.rs"]
mod wi_7g99a_unit_is_the_empty_tuple_test;
#[path = "include/wi_3hn0n_found_load_error_order_test.rs"]
mod wi_3hn0n_found_load_error_order_test;
#[path = "include/wi_cr6gd_clause_defined_call_test.rs"]
mod wi_cr6gd_clause_defined_call_test;
#[path = "include/wi_12vzb_constructor_named_out_of_order_test.rs"]
mod wi_12vzb_constructor_named_out_of_order_test;
#[path = "include/wi_12vzb_match_guard_stored_as_typed_test.rs"]
mod wi_12vzb_match_guard_stored_as_typed_test;
#[path = "include/wi_2s5fp_compound_expression_in_a_rule_body_test.rs"]
mod wi_2s5fp_compound_expression_in_a_rule_body_test;
#[path = "include/wi_2qz3f_const_declared_once_test.rs"]
mod wi_2qz3f_const_declared_once_test;
#[path = "include/wi_2qz3f_const_dotted_name_test.rs"]
mod wi_2qz3f_const_dotted_name_test;
#[path = "include/wi_2qz3f_const_receiver_test.rs"]
mod wi_2qz3f_const_receiver_test;
#[path = "include/wi_2qz3f_const_value_equation_test.rs"]
mod wi_2qz3f_const_value_equation_test;
#[path = "include/wi_hzvqa_alias_receiver_test.rs"]
mod wi_hzvqa_alias_receiver_test;
#[path = "include/wi_b6qya_constructor_bracket_test.rs"]
mod wi_b6qya_constructor_bracket_test;
#[path = "include/wi_b6qya_variant_at_its_sort_test.rs"]
mod wi_b6qya_variant_at_its_sort_test;
#[path = "include/wi_b6qya_bracket_hints_test.rs"]
mod wi_b6qya_bracket_hints_test;
#[path = "include/wi_xfd17_a_head_is_data_test.rs"]
mod wi_xfd17_a_head_is_data_test;
#[path = "include/wi_zy11j_alias_typed_value_test.rs"]
mod wi_zy11j_alias_typed_value_test;
#[path = "include/wi_zy11j_provision_at_receiver_test.rs"]
mod wi_zy11j_provision_at_receiver_test;
#[path = "include/wi_zy11j_type_display_order_test.rs"]
mod wi_zy11j_type_display_order_test;
#[path = "include/wi_2hjw8_recursive_alias_test.rs"]
mod wi_2hjw8_recursive_alias_test;

#[path = "include/wi206_is_modifiable_test.rs"]
mod wi206_is_modifiable_test;

#[path = "include/wi707_type_application_value_test.rs"]
mod wi707_type_application_value_test;

#[path = "include/wi709_type_arg_validation_test.rs"]
mod wi709_type_arg_validation_test;

#[path = "include/wi710_rule_body_type_arg_test.rs"]
mod wi710_rule_body_type_arg_test;

#[path = "include/wi708_body_type_arg_read_test.rs"]
mod wi708_body_type_arg_read_test;

#[path = "include/wi_rs2g4_receiver_bracket_binds_sort_params_test.rs"]
mod wi_rs2g4_receiver_bracket_binds_sort_params_test;
#[path = "include/wi_r541x_body_read_of_type_param_test.rs"]
mod wi_r541x_body_read_of_type_param_test;
#[path = "include/wi_h20yy_defaulted_member_override_test.rs"]
mod wi_h20yy_defaulted_member_override_test;
#[path = "include/wi_bqhgd_override_requires_subset_probe_test.rs"]
mod wi_bqhgd_override_requires_subset_probe_test;
#[path = "include/wi_ckd4j_concrete_dep_cover_test.rs"]
mod wi_ckd4j_concrete_dep_cover_test;
#[path = "include/wi_ckd4j_conditional_eq_derivation_test.rs"]
mod wi_ckd4j_conditional_eq_derivation_test;
#[path = "include/wi_1z3e7_provision_where_blocks_test.rs"]
mod wi_1z3e7_provision_where_blocks_test;
#[path = "include/wi_ckd4j_op_requires_subgoal_test.rs"]
mod wi_ckd4j_op_requires_subgoal_test;

#[path = "include/wi_wahb6_type_value_classification_test.rs"]
mod wi_wahb6_type_value_classification_test;

#[path = "include/wi716_optional_fact_none_fill_test.rs"]
mod wi716_optional_fact_none_fill_test;

#[path = "include/wi718_prelude_ctor_preregistration_test.rs"]
mod wi718_prelude_ctor_preregistration_test;

#[path = "include/wi714_relation_materialize_test.rs"]
mod wi714_relation_materialize_test;

#[path = "include/wi714_relation_reference_test.rs"]
mod wi714_relation_reference_test;

#[path = "include/wi714_where_test.rs"]
mod wi714_where_test;

#[path = "include/wi714_join_test.rs"]
mod wi714_join_test;

#[path = "include/wi730_boolean_condition_test.rs"]
mod wi730_boolean_condition_test;

#[path = "include/wi757_macro_diagnostic_test.rs"]
mod wi757_macro_diagnostic_test;

#[path = "include/wi901_macro_reject_span_test.rs"]
mod wi901_macro_reject_span_test;

#[path = "include/wi714_project_test.rs"]
mod wi714_project_test;

#[path = "include/wi714_drain_test.rs"]
mod wi714_drain_test;

#[path = "include/wi714_recursive_relation_test.rs"]
mod wi714_recursive_relation_test;

#[path = "include/wi741_spec_typed_column_test.rs"]
mod wi741_spec_typed_column_test;

#[path = "include/resolver_error_channel_test.rs"]
mod resolver_error_channel_test;

#[path = "include/gamma_verdict_three_valued_test.rs"]
mod gamma_verdict_three_valued_test;

#[path = "include/wi742_typed_relational_head_test.rs"]
mod wi742_typed_relational_head_test;

#[path = "include/wi743_finite_domain_test.rs"]
mod wi743_finite_domain_test;

#[path = "include/wi_9c2pz_per_application_type_params_test.rs"]
mod wi_9c2pz_per_application_type_params_test;

#[path = "include/wi738_operand_call_delay_test.rs"]
mod wi738_operand_call_delay_test;

#[path = "include/wi737_floundered_relation_test.rs"]
mod wi737_floundered_relation_test;

#[path = "include/wi739_guard_generator_delay_test.rs"]
mod wi739_guard_generator_delay_test;

#[path = "include/wi727_fix_test.rs"]
mod wi727_fix_test;

#[path = "include/wi1127_condition_param_test.rs"]
mod wi1127_condition_param_test;

#[path = "include/wi1129_rule_head_capture_test.rs"]
mod wi1129_rule_head_capture_test;

#[path = "include/wi734_abstract_operand_test.rs"]
mod wi734_abstract_operand_test;

#[path = "include/wi725_self_carried_spec_simp_test.rs"]
mod wi725_self_carried_spec_simp_test;

#[path = "include/wi723_row_lambda_binder_test.rs"]
mod wi723_row_lambda_binder_test;

#[path = "include/wi724_eq_int64_coherence_test.rs"]
mod wi724_eq_int64_coherence_test;

#[path = "include/wi023_quantified_constraint_test.rs"]
mod wi023_quantified_constraint_test;

#[path = "include/wi525_naf_allowedness_test.rs"]
mod wi525_naf_allowedness_test;

#[path = "include/wi526_equational_migration_test.rs"]
mod wi526_equational_migration_test;

#[path = "include/wi519_residual_honesty_test.rs"]
mod wi519_residual_honesty_test;

#[path = "include/wi419_same_spec_requires_test.rs"]
mod wi419_same_spec_requires_test;

#[path = "include/wi613_same_spec_direct_dispatch_test.rs"]
mod wi613_same_spec_direct_dispatch_test;

#[path = "include/wi275_hof_inference_test.rs"]
mod wi275_hof_inference_test;

#[path = "include/wi278_dot_chain_test.rs"]
mod wi278_dot_chain_test;

#[path = "include/wi492_transitive_provision_test.rs"]
mod wi492_transitive_provision_test;

#[path = "include/wi491_covariant_return_test.rs"]
mod wi491_covariant_return_test;

#[path = "include/wi173_type_print_test.rs"]
mod wi173_type_print_test;

#[path = "include/wi493_effect_row_tolerance_test.rs"]
mod wi493_effect_row_tolerance_test;

#[path = "include/wi495_non_stream_iterable_test.rs"]
mod wi495_non_stream_iterable_test;

#[path = "include/wi496_transitive_iterator_test.rs"]
mod wi496_transitive_iterator_test;

#[path = "include/wi364_mutable_stack_test.rs"]
mod wi364_mutable_stack_test;

#[path = "include/wi507_carrier_only_dispatch_test.rs"]
mod wi507_carrier_only_dispatch_test;

#[path = "include/wi508_nullary_carrier_dispatch_test.rs"]
mod wi508_nullary_carrier_dispatch_test;

#[path = "include/wi506_modify_field_coverage_test.rs"]
mod wi506_modify_field_coverage_test;

#[path = "include/wi4gbqv_ambient_resource_test.rs"]
mod wi4gbqv_ambient_resource_test;

#[path = "include/wi279_dot_dispatch_test.rs"]
mod wi279_dot_dispatch_test;

#[path = "include/wi902_dot_rule_macro_test.rs"]
mod wi902_dot_rule_macro_test;

#[path = "include/wi903_typed_bound_dot_rule_test.rs"]
mod wi903_typed_bound_dot_rule_test;
#[path = "include/wi906_unfold_tag_test.rs"]
mod wi906_unfold_tag_test;

#[path = "include/wi905_rewrite_reached_effect_test.rs"]
mod wi905_rewrite_reached_effect_test;

#[path = "include/wi_nfxpz_error_row_host_op_test.rs"]
mod wi_nfxpz_error_row_host_op_test;

#[path = "include/wi281_spec_dot_dispatch_test.rs"]
mod wi281_spec_dot_dispatch_test;

#[path = "include/wi282_rule_body_dot_test.rs"]
mod wi282_rule_body_dot_test;

#[path = "include/wi603_rule_body_var_typing_test.rs"]
mod wi603_rule_body_var_typing_test;

#[path = "include/wi487_op_body_param_symbol_test.rs"]
mod wi487_op_body_param_symbol_test;

#[path = "include/wi523_unify_test.rs"]
mod wi523_unify_test;

#[path = "include/wi483_rule_body_method_eval_test.rs"]
mod wi483_rule_body_method_eval_test;

#[path = "include/wi343_provider_requires_test.rs"]
mod wi343_provider_requires_test;

#[path = "include/wi363_provider_operations_test.rs"]
mod wi363_provider_operations_test;

#[path = "include/wi365_abstract_self_typing_test.rs"]
mod wi365_abstract_self_typing_test;

#[path = "include/wi345_warnings_channel_test.rs"]
mod wi345_warnings_channel_test;

#[path = "include/wi346_requires_shadow_test.rs"]
mod wi346_requires_shadow_test;

#[path = "include/wi347_override_refinement_test.rs"]
mod wi347_override_refinement_test;

#[path = "include/wi246_rule_body_desc_test.rs"]
mod wi246_rule_body_desc_test;

#[path = "include/wi304_native_op_body_occ_test.rs"]
mod wi304_native_op_body_occ_test;

#[path = "include/wi071_positional_sort_binding_test.rs"]
mod wi071_positional_sort_binding_test;

#[path = "include/wi182_fresh_var_test.rs"]
mod wi182_fresh_var_test;

#[path = "include/kb_query_test.rs"]
mod kb_query_test;

#[path = "include/wi531_solution_residual_test.rs"]
mod wi531_solution_residual_test;

#[path = "include/wi186_free_standing_parametric_test.rs"]
mod wi186_free_standing_parametric_test;

#[path = "include/wi202_retrieve_test.rs"]
mod wi202_retrieve_test;

#[path = "include/wi204_smoke_test.rs"]
mod wi204_smoke_test;

#[path = "include/wi204_let_ctor_env_test.rs"]
mod wi204_let_ctor_env_test;

#[path = "include/wi204_sort_param_test.rs"]
mod wi204_sort_param_test;

#[path = "include/wi205_cell_test.rs"]
mod wi205_cell_test;

#[path = "include/wi210_dispatch_test.rs"]
mod wi210_dispatch_test;

#[path = "include/wi066_division_effect_test.rs"]
mod wi066_division_effect_test;

#[path = "include/wi211_typing_test.rs"]
mod wi211_typing_test;

#[path = "include/wi218_static_dispatch_test.rs"]
mod wi218_static_dispatch_test;

#[path = "include/wi219_modify_transitivity_test.rs"]
mod wi219_modify_transitivity_test;

#[path = "include/wi221_defer_to_requirement_test.rs"]
mod wi221_defer_to_requirement_test;

#[path = "include/wi222_defer_rewrite_test.rs"]
mod wi222_defer_rewrite_test;

#[path = "include/wi223_apply_within_test.rs"]
mod wi223_apply_within_test;

#[path = "include/wi223_closure_requirements_test.rs"]
mod wi223_closure_requirements_test;

#[path = "include/wi223_requirement_value_forms_test.rs"]
mod wi223_requirement_value_forms_test;

#[path = "include/wi224_sld_resolution_test.rs"]
mod wi224_sld_resolution_test;

#[path = "include/wi226_caches_and_binding_test.rs"]
mod wi226_caches_and_binding_test;

#[path = "include/wi227_projection_search_test.rs"]
mod wi227_projection_search_test;

#[path = "include/wi228_tree_threaded_dispatch_test.rs"]
mod wi228_tree_threaded_dispatch_test;

#[path = "include/wi230_requires_tree_test.rs"]
mod wi230_requires_tree_test;

#[path = "include/wi231_req_insertion_pass_test.rs"]
mod wi231_req_insertion_pass_test;

#[path = "include/wi236_polymorphic_entry_test.rs"]
mod wi236_polymorphic_entry_test;

#[path = "include/wi237_diag_test.rs"]
mod wi237_diag_test;

#[path = "include/wi260_term_as_entity_test.rs"]
mod wi260_term_as_entity_test;

#[path = "include/wi261_result_in_effects_test.rs"]
mod wi261_result_in_effects_test;

#[path = "include/wi270_expected_type_test.rs"]
mod wi270_expected_type_test;

// WI-272's `wi272_op_type_args_frame_test` was DELETED by WI-20260921-28TAT along with
// the channel it observed. Its three rows asserted that `Frame.type_args` got FILLED —
// keyed `T`, per-call, inferred or explicit — and never that anything READ what they
// checked. By the time it was removed the channel's last reader was gone: value reads
// went through the `TypeValue` slot (WI-20260919-N31XX) and the reify boundary reads its
// payload sort out of a requirement dictionary, so the rows measured a channel that was
// written and then dropped. A test that asserts a value is stored, where nothing loads
// it, stays green through the removal of everything that made storing it worthwhile.

#[path = "include/wi284_min_sort_test.rs"]
mod wi284_min_sort_test;

#[path = "include/wi578_typed_value_test.rs"]
mod wi578_typed_value_test;

#[path = "include/wi285_unrec_test.rs"]
mod wi285_unrec_test;

#[path = "include/wi283_typeresult_node_test.rs"]
mod wi283_typeresult_node_test;

#[path = "include/wi283_typer_firing_test.rs"]
mod wi283_typer_firing_test;

#[path = "include/wi283_type_directed_guard_test.rs"]
mod wi283_type_directed_guard_test;

#[path = "include/wi596_container_guard_test.rs"]
mod wi596_container_guard_test;

#[path = "include/match_branch_join_test.rs"]
mod match_branch_join_test;

#[path = "include/if_branch_join_test.rs"]
mod if_branch_join_test;

#[path = "include/wi314_region_mask_test.rs"]
mod wi314_region_mask_test;

#[path = "include/wi320_bridge_fact_test.rs"]
mod wi320_bridge_fact_test;

#[path = "include/wi325_missing_requires_test.rs"]
mod wi325_missing_requires_test;

#[path = "include/wi_9wvt7_reify_typing_test.rs"]
mod wi_9wvt7_reify_typing_test;

#[path = "include/wi_9wvt7_error_reify_test.rs"]
mod wi_9wvt7_error_reify_test;

#[path = "include/wi_9wvt7_guarded_callback_row_test.rs"]
mod wi_9wvt7_guarded_callback_row_test;

#[path = "include/wi_9wvt7_reify_rule_body_test.rs"]
mod wi_9wvt7_reify_rule_body_test;

#[path = "include/wi_9wvt7_spliced_literal_test.rs"]
mod wi_9wvt7_spliced_literal_test;

#[path = "include/wi_9wvt7_bridged_scoped_kb_test.rs"]
mod wi_9wvt7_bridged_scoped_kb_test;

#[path = "include/wi_9wvt7_review5_test.rs"]
mod wi_9wvt7_review5_test;
#[path = "include/wi_9wvt7_review6_test.rs"]
mod wi_9wvt7_review6_test;
#[path = "include/wi_9wvt7_review7_test.rs"]
mod wi_9wvt7_review7_test;
#[path = "include/wi_9wvt7_qualified_constructor_test.rs"]
mod wi_9wvt7_qualified_constructor_test;
#[path = "include/wi_9wvt7_type_value_bracket_test.rs"]
mod wi_9wvt7_type_value_bracket_test;
#[path = "include/wi_9wvt7_value_position_alias_test.rs"]
mod wi_9wvt7_value_position_alias_test;
#[path = "include/wi_jb6rs_type_face_test.rs"]
mod wi_jb6rs_type_face_test;

#[path = "include/wi_wc18y_value_codec_test.rs"]
mod wi_wc18y_value_codec_test;
#[path = "include/wi_cmqj4_declared_type_shape_test.rs"]
mod wi_cmqj4_declared_type_shape_test;
#[path = "include/wi_sry02_declared_closed_type_test.rs"]
mod wi_sry02_declared_closed_type_test;
#[path = "include/wi_scpw9_set_map_spec_values_test.rs"]
mod wi_scpw9_set_map_spec_values_test;
#[path = "include/wi_zy2bq_map_equality_test.rs"]
mod wi_zy2bq_map_equality_test;
#[path = "include/wi_zy2bq_fact_bracket_on_an_occurrence_test.rs"]
mod wi_zy2bq_fact_bracket_on_an_occurrence_test;
#[path = "include/wi_qcj0b_set_providers_test.rs"]
mod wi_qcj0b_set_providers_test;
#[path = "include/wi_c77f3_sorted_set_provides_set_test.rs"]
mod wi_c77f3_sorted_set_provides_set_test;
#[path = "include/wi_dya44_set_literal_at_provider_test.rs"]
mod wi_dya44_set_literal_at_provider_test;
#[path = "include/wi_h6323_map_readable_test.rs"]
mod wi_h6323_map_readable_test;
#[path = "include/wi_n0xg2_no_absent_dictionary_test.rs"]
mod wi_n0xg2_no_absent_dictionary_test;
#[path = "include/wi_hhhcd_conditions_before_ranking_test.rs"]
mod wi_hhhcd_conditions_before_ranking_test;
#[path = "include/wi_41gh9_preferred_providers_test.rs"]
mod wi_41gh9_preferred_providers_test;
#[path = "include/wi_5azsk_as_instance_test.rs"]
mod wi_5azsk_as_instance_test;
#[path = "include/wi_aagb8_abstract_value_goal_test.rs"]
mod wi_aagb8_abstract_value_goal_test;
#[path = "include/wi_9wvt7_clock_handler_test.rs"]
mod wi_9wvt7_clock_handler_test;

#[path = "include/wi_2858g_reentrant_host_call_test.rs"]
mod wi_2858g_reentrant_host_call_test;
#[path = "include/wi_dv7dp_declaration_meta_test.rs"]
mod wi_dv7dp_declaration_meta_test;
#[path = "include/wi_g9ea9_meta_block_token_test.rs"]
mod wi_g9ea9_meta_block_token_test;

#[path = "include/wi_z73fx_visibility_reflect_test.rs"]
mod wi_z73fx_visibility_reflect_test;

#[path = "include/wi_w1ykh_term_accessor_carrier_test.rs"]
mod wi_w1ykh_term_accessor_carrier_test;

#[path = "include/wi_0v0f7_bridged_raise_test.rs"]
mod wi_0v0f7_bridged_raise_test;

#[path = "include/wi642_rule_body_requires_test.rs"]
mod wi642_rule_body_requires_test;

#[path = "include/wi645_float_nan_ieee_test.rs"]
mod wi645_float_nan_ieee_test;

#[path = "include/wi658_eq_noneq_exclusive_test.rs"]
mod wi658_eq_noneq_exclusive_test;

#[path = "include/wi664_composite_eq_test.rs"]
mod wi664_composite_eq_test;

#[path = "include/wi644_use_site_requires_test.rs"]
mod wi644_use_site_requires_test;

#[path = "include/wi835_use_site_requires_scope_test.rs"]
mod wi835_use_site_requires_scope_test;

#[path = "include/wi625_eval_semantic_eq_test.rs"]
mod wi625_eval_semantic_eq_test;

#[path = "include/wi625_sld_eval_bridge_test.rs"]
mod wi625_sld_eval_bridge_test;

#[path = "include/wi351_callback_place_test.rs"]
mod wi351_callback_place_test;

#[path = "include/wi352_flow_derive_test.rs"]
mod wi352_flow_derive_test;

#[path = "include/wi341_callback_modify_test.rs"]
mod wi341_callback_modify_test;
#[path = "include/wi357_element_typing_test.rs"]
mod wi357_element_typing_test;

#[path = "include/wi365_effect_grounding_test.rs"]
mod wi365_effect_grounding_test;

#[path = "include/wi413_effect_self_recursion_test.rs"]
mod wi413_effect_self_recursion_test;

#[path = "include/wi375_effect_row_surface_test.rs"]
mod wi375_effect_row_surface_test;

#[path = "include/wi377_effect_row_absent_fold_test.rs"]
mod wi377_effect_row_absent_fold_test;

#[path = "include/wi478_guarded_effect_test.rs"]
mod wi478_guarded_effect_test;

#[path = "include/wi067_guard_discharge_test.rs"]
mod wi067_guard_discharge_test;

#[path = "include/wi592_constructor_arg_discharge_test.rs"]
mod wi592_constructor_arg_discharge_test;

#[path = "include/wi573_eq_override_discharge_test.rs"]
mod wi573_eq_override_discharge_test;

#[path = "include/wi539_call_site_contracts_test.rs"]
mod wi539_call_site_contracts_test;

#[path = "include/wi557_rule_body_precondition_scope_test.rs"]
mod wi557_rule_body_precondition_scope_test;

#[path = "include/wi622_rule_body_dot_obligations_test.rs"]
mod wi622_rule_body_dot_obligations_test;

#[path = "include/wi366_value_in_type_facts_test.rs"]
mod wi366_value_in_type_facts_test;

#[path = "include/wi348_operation_info_queryable_test.rs"]
mod wi348_operation_info_queryable_test;

#[path = "include/wi087_operation_meta_test.rs"]
mod wi087_operation_meta_test;

#[path = "include/wi379_inference_order_test.rs"]
mod wi379_inference_order_test;

#[path = "include/wi368_iterator_threading_test.rs"]
mod wi368_iterator_threading_test;

#[path = "include/wi376_projection_test.rs"]
mod wi376_projection_test;

#[path = "include/wi485_find_dot_call_test.rs"]
mod wi485_find_dot_call_test;

#[path = "include/wi397_compound_projection_test.rs"]
mod wi397_compound_projection_test;

#[path = "include/wi398_cross_param_projection_test.rs"]
mod wi398_cross_param_projection_test;

#[path = "include/wi425_dotapply_view_isomorphism_test.rs"]
mod wi425_dotapply_view_isomorphism_test;

#[path = "include/wi429_unresolved_type_name_test.rs"]
mod wi429_unresolved_type_name_test;

#[path = "include/wi399_let_projection_test.rs"]
mod wi399_let_projection_test;

#[path = "include/wi400_body_projection_test.rs"]
mod wi400_body_projection_test;

#[path = "include/wi401_escape_free_return_test.rs"]
mod wi401_escape_free_return_test;

#[path = "include/wi402_manifest_provider_test.rs"]
mod wi402_manifest_provider_test;

#[path = "include/wi402_existential_return_test.rs"]
mod wi402_existential_return_test;

#[path = "include/wi405_uniform_subtype_test.rs"]
mod wi405_uniform_subtype_test;

#[path = "include/wi428_rigid_projection_test.rs"]
mod wi428_rigid_projection_test;

#[path = "include/wi430_carrier_precise_projection_test.rs"]
mod wi430_carrier_precise_projection_test;

#[path = "include/wi391_binding_extractability_test.rs"]
mod wi391_binding_extractability_test;

#[path = "include/wi383_op_type_param_projection_test.rs"]
mod wi383_op_type_param_projection_test;

#[path = "include/wi383_hk_application_test.rs"]
mod wi383_hk_application_test;

#[path = "include/wi427_bidirectional_flow_test.rs"]
mod wi427_bidirectional_flow_test;

#[path = "include/wi392_op_type_param_rigid_test.rs"]
mod wi392_op_type_param_rigid_test;

#[path = "include/wi385_arg_field_validation_test.rs"]
mod wi385_arg_field_validation_test;

#[path = "include/wi510_typeerror_origin_test.rs"]
mod wi510_typeerror_origin_test;

#[path = "include/wi381_alias_resolution_test.rs"]
mod wi381_alias_resolution_test;

#[path = "include/wi407_provider_edges_test.rs"]
mod wi407_provider_edges_test;

#[path = "include/wi431_instance_fact_coverage_test.rs"]
mod wi431_instance_fact_coverage_test;

#[path = "include/wi450_witness_dispatch_test.rs"]
mod wi450_witness_dispatch_test;

#[path = "include/wi451_sort_type_param_binders_test.rs"]
mod wi451_sort_type_param_binders_test;

#[path = "include/wi452_marked_param_backing_var_test.rs"]
mod wi452_marked_param_backing_var_test;

#[path = "include/wi453_hk_concrete_fill_test.rs"]
mod wi453_hk_concrete_fill_test;

#[path = "include/wi454_per_statement_binders_test.rs"]
mod wi454_per_statement_binders_test;

#[path = "include/wi457_join_escape_gate_test.rs"]
mod wi457_join_escape_gate_test;

#[path = "include/wi480_destructure_escape_gate_test.rs"]
mod wi480_destructure_escape_gate_test;

#[path = "include/wi488_producer_component_escape_test.rs"]
mod wi488_producer_component_escape_test;

#[path = "include/wi424_iterable_members_test.rs"]
mod wi424_iterable_members_test;

#[path = "include/wi439_iterable_filter_test.rs"]
mod wi439_iterable_filter_test;

#[path = "include/wi440_callback_lacks_test.rs"]
mod wi440_callback_lacks_test;

#[path = "include/wi441_iterable_arrow_pred_test.rs"]
mod wi441_iterable_arrow_pred_test;
#[path = "include/wi443_identifier_dot_call_test.rs"]
mod wi443_identifier_dot_call_test;

#[path = "include/wi280_dot_field_test.rs"]
mod wi280_dot_field_test;

#[path = "include/wi262_type_level_projection_test.rs"]
mod wi262_type_level_projection_test;

#[path = "include/wi408_some_coercion_test.rs"]
mod wi408_some_coercion_test;

#[path = "include/wi445_named_subpattern_test.rs"]
mod wi445_named_subpattern_test;

#[path = "include/wi374_expansion_test.rs"]
mod wi374_expansion_test;

#[path = "include/wi448_comment_before_op_requires_test.rs"]
mod wi448_comment_before_op_requires_test;

#[path = "include/wi459_projection_delta_recursion_test.rs"]
mod wi459_projection_delta_recursion_test;

#[path = "include/wi461_self_receiver_provider_test.rs"]
mod wi461_self_receiver_provider_test;

#[path = "include/wi462_tuple_literal_threading_test.rs"]
mod wi462_tuple_literal_threading_test;

#[path = "include/wi463_unqualified_witness_dispatch_test.rs"]
mod wi463_unqualified_witness_dispatch_test;

#[path = "include/wi476_scope_chain_test.rs"]
mod wi476_scope_chain_test;

#[path = "include/wi040_reserved_vocab_test.rs"]
mod wi040_reserved_vocab_test;

#[path = "include/wi6rxgd_field_access_call_test.rs"]
mod wi6rxgd_field_access_call_test;

#[path = "include/wi92va4_written_accessor_test.rs"]
mod wi92va4_written_accessor_test;

#[path = "include/kernel_mint_address_test.rs"]
mod kernel_mint_address_test;

#[path = "include/wi521_prelude_test.rs"]
mod wi521_prelude_test;

#[path = "include/wi_kd9sw_minted_operator_address_test.rs"]
mod wi_kd9sw_minted_operator_address_test;

#[path = "include/wi_p9y67_connective_address_test.rs"]
mod wi_p9y67_connective_address_test;

#[path = "include/wi_vt8cf_division_tower_test.rs"]
mod wi_vt8cf_division_tower_test;

#[path = "include/wi_1wbzt_syntax_category_test.rs"]
mod wi_1wbzt_syntax_category_test;

#[path = "include/wi_n2865_provision_edge_scope_test.rs"]
mod wi_n2865_provision_edge_scope_test;

#[path = "include/wi_6bx85_requires_opens_the_spec_test.rs"]
mod wi_6bx85_requires_opens_the_spec_test;

#[path = "include/wi466_swapped_nominal_subtype_test.rs"]
mod wi466_swapped_nominal_subtype_test;

#[path = "include/wi469_callback_arg_validation_test.rs"]
mod wi469_callback_arg_validation_test;

#[path = "include/wi474_dispatched_projection_test.rs"]
mod wi474_dispatched_projection_test;

#[path = "include/wi475_effects_projection_test.rs"]
mod wi475_effects_projection_test;

#[path = "include/wi201_bare_spec_member_sugar_test.rs"]
mod wi201_bare_spec_member_sugar_test;

#[path = "include/wi481_modify_row_equality_test.rs"]
mod wi481_modify_row_equality_test;

#[path = "include/wi404_denoted_self_conformance_test.rs"]
mod wi404_denoted_self_conformance_test;

#[path = "include/wi411_unqualified_spec_op_dispatch_test.rs"]
mod wi411_unqualified_spec_op_dispatch_test;

#[path = "include/wi426_named_arg_op_call_test.rs"]
mod wi426_named_arg_op_call_test;

#[path = "include/wi433_positional_ctor_desugar_test.rs"]
mod wi433_positional_ctor_desugar_test;

#[path = "include/wi499_forward_ref_ctor_test.rs"]
mod wi499_forward_ref_ctor_test;

#[path = "include/wi500_runtime_positional_ctor_test.rs"]
mod wi500_runtime_positional_ctor_test;

#[path = "include/wi321_cross_file_mutual_recursion_test.rs"]
mod wi321_cross_file_mutual_recursion_test;

#[path = "include/wi369_internal_visibility_test.rs"]
mod wi369_internal_visibility_test;

#[path = "include/wi_jr7bb_rule_head_import_capture_test.rs"]
mod wi_jr7bb_rule_head_import_capture_test;

#[path = "include/wi516_graded_effect_row_test.rs"]
mod wi516_graded_effect_row_test;

#[path = "include/wi517_typed_lambda_binder_test.rs"]
mod wi517_typed_lambda_binder_test;

#[path = "include/wi529_boolean_operator_split_test.rs"]
mod wi529_boolean_operator_split_test;

#[path = "include/wi077_long_stream_stress_test.rs"]
mod wi077_long_stream_stress_test;

#[path = "include/wi084_const_phase1_test.rs"]
mod wi084_const_phase1_test;

#[path = "include/wi084_const_phase2_test.rs"]
mod wi084_const_phase2_test;

#[path = "include/wi084_const_phase3_test.rs"]
mod wi084_const_phase3_test;

#[path = "include/wi084_const_purity_test.rs"]
mod wi084_const_purity_test;

#[path = "include/wi532_float_infinity_test.rs"]
mod wi532_float_infinity_test;

#[path = "include/wi562_indexed_seq_nth_dispatch_test.rs"]
mod wi562_indexed_seq_nth_dispatch_test;

#[path = "include/wi585_finite_collection_test.rs"]
mod wi585_finite_collection_test;

#[path = "include/wi594_finite_map_effect_threading_test.rs"]
mod wi594_finite_map_effect_threading_test;

#[path = "include/wi582_typed_rule_pattern_test.rs"]
mod wi582_typed_rule_pattern_test;
#[path = "include/simp_defined_call_test.rs"]
mod simp_defined_call_test;

#[path = "include/wi588_finite_combinators_test.rs"]
mod wi588_finite_combinators_test;

#[path = "include/wi598_finite_collect_dispatch_test.rs"]
mod wi598_finite_collect_dispatch_test;

#[path = "include/wi599_carrier_arg_provision_test.rs"]
mod wi599_carrier_arg_provision_test;

#[path = "include/wi_mdwew_bare_spec_arg_provision_test.rs"]
mod wi_mdwew_bare_spec_arg_provision_test;

#[path = "include/wi601_abstract_spec_self_receiver_test.rs"]
mod wi601_abstract_spec_self_receiver_test;

#[path = "include/wi604_iterable_consumer_effect_grounding_test.rs"]
mod wi604_iterable_consumer_effect_grounding_test;

#[path = "include/wi608_iterator_over_finite_collection_test.rs"]
mod wi608_iterator_over_finite_collection_test;

#[path = "include/wi609_collect_effect_over_finite_collection_test.rs"]
mod wi609_collect_effect_over_finite_collection_test;

#[path = "include/wi612_abstract_stream_consumer_effect_test.rs"]
mod wi612_abstract_stream_consumer_effect_test;

#[path = "include/wi614_requires_dot_dispatch_test.rs"]
mod wi614_requires_dot_dispatch_test;

#[path = "include/rjx44_stream_iterator_row_test.rs"]
mod rjx44_stream_iterator_row_test;
#[path = "include/wi590_transitive_row_tail_test.rs"]
mod wi590_transitive_row_tail_test;
#[path = "include/wi57mrm_witness_instantiation_test.rs"]
mod wi57mrm_witness_instantiation_test;
#[path = "include/wi590_enclosing_requires_test.rs"]
mod wi590_enclosing_requires_test;
#[path = "include/wi590_witness_param_carrier_test.rs"]
mod wi590_witness_param_carrier_test;
#[path = "include/wi590_conditional_finiteness_test.rs"]
mod wi590_conditional_finiteness_test;

#[path = "include/wi_8q0q5_arrow_field_eta_row_test.rs"]
mod wi_8q0q5_arrow_field_eta_row_test;

#[path = "include/wi_bh1jz_carrier_arg_projection_test.rs"]
mod wi_bh1jz_carrier_arg_projection_test;

#[path = "include/wi_ekwdc_carrier_requires_instantiation_test.rs"]
mod wi_ekwdc_carrier_requires_instantiation_test;

#[path = "include/wi605_bare_arrow_lambda_test.rs"]
mod wi605_bare_arrow_lambda_test;

#[path = "include/wi606_unqualified_dispatch_return_threading_test.rs"]
mod wi606_unqualified_dispatch_return_threading_test;

#[path = "include/wi618_bare_arrow_logic_test.rs"]
mod wi618_bare_arrow_logic_test;

#[path = "include/wi620_paren_lambda_param_test.rs"]
mod wi620_paren_lambda_param_test;

#[path = "include/wi619_two_ary_head_introducer_test.rs"]
mod wi619_two_ary_head_introducer_test;

#[path = "include/wi515_entity_schema_fact_test.rs"]
mod wi515_entity_schema_fact_test;

#[path = "include/wi662_carrier_agnostic_requires_test.rs"]
mod wi662_carrier_agnostic_requires_test;

#[path = "include/wi698_row_param_refinement_test.rs"]
mod wi698_row_param_refinement_test;

#[path = "include/wi729_qualified_rule_method_call_test.rs"]
mod wi729_qualified_rule_method_call_test;

#[path = "include/wi749_rule_ref_zero_arg_member_test.rs"]
mod wi749_rule_ref_zero_arg_member_test;

#[path = "include/wi750_chained_receiver_method_call_test.rs"]
mod wi750_chained_receiver_method_call_test;

#[path = "include/wi751_namespace_root_shadow_test.rs"]
mod wi751_namespace_root_shadow_test;

#[path = "include/wi752_dotted_ladder_test.rs"]
mod wi752_dotted_ladder_test;

#[path = "include/wi756_proof_path_eq_override_test.rs"]
mod wi756_proof_path_eq_override_test;

#[path = "include/wi759_field_of_type_test.rs"]
mod wi759_field_of_type_test;

#[path = "include/wi732_project_ctor_test.rs"]
mod wi732_project_ctor_test;

#[path = "include/wi763_written_keep_spec_test.rs"]
mod wi763_written_keep_spec_test;

#[path = "include/wi766_one_component_tuple_type_test.rs"]
mod wi766_one_component_tuple_type_test;

#[path = "include/wi777_parser_parity_corpus_test.rs"]
mod wi777_parser_parity_corpus_test;

#[path = "include/wi775_positional_tuple_bridge_test.rs"]
mod wi775_positional_tuple_bridge_test;

#[path = "include/wi782_param_list_alignment_test.rs"]
mod wi782_param_list_alignment_test;

#[path = "include/wi791_arrow_arity_test.rs"]
mod wi791_arrow_arity_test;

#[path = "include/wi783_function_value_named_args_test.rs"]
mod wi783_function_value_named_args_test;

#[path = "include/wi458_head_span_occurrence_test.rs"]
mod wi458_head_span_occurrence_test;

#[path = "include/wi762_projection_provenance_test.rs"]
mod wi762_projection_provenance_test;

#[path = "include/wi764_relation_binding_order_test.rs"]
mod wi764_relation_binding_order_test;

#[path = "include/wi768_dispatch_binding_key_test.rs"]
mod wi768_dispatch_binding_key_test;

#[path = "include/wi785_named_tuple_destructuring_test.rs"]
mod wi785_named_tuple_destructuring_test;

#[path = "include/wi786_tuple_component_order_test.rs"]
mod wi786_tuple_component_order_test;

#[path = "include/wi784_closure_arity_test.rs"]
mod wi784_closure_arity_test;

#[path = "include/wi787_eta_spread_named_tuple_test.rs"]
mod wi787_eta_spread_named_tuple_test;

#[path = "include/wi792_function_value_args_test.rs"]
mod wi792_function_value_args_test;

#[path = "include/wi793_literal_receiver_projection_test.rs"]
mod wi793_literal_receiver_projection_test;

#[path = "include/wi794_multi_binder_annotation_test.rs"]
mod wi794_multi_binder_annotation_test;

#[path = "include/wi795_arity_mismatch_diagnostic_test.rs"]
mod wi795_arity_mismatch_diagnostic_test;

#[path = "include/wi790_positional_label_convention_test.rs"]
mod wi790_positional_label_convention_test;

#[path = "include/wi788_tuple_component_order_identity_test.rs"]
mod wi788_tuple_component_order_identity_test;

#[path = "include/wi800_tuple_threading_alignment_test.rs"]
mod wi800_tuple_threading_alignment_test;

#[path = "include/wi803_destructure_by_label_test.rs"]
mod wi803_destructure_by_label_test;

#[path = "include/wi801_function_slot_arity_test.rs"]
mod wi801_function_slot_arity_test;

#[path = "include/wi805_duplicate_tuple_label_test.rs"]
mod wi805_duplicate_tuple_label_test;

#[path = "include/wi808_entity_field_labels_test.rs"]
mod wi808_entity_field_labels_test;

#[path = "include/wi809_duplicate_named_arg_test.rs"]
mod wi809_duplicate_named_arg_test;

#[path = "include/wi778_zero_width_token_test.rs"]
mod wi778_zero_width_token_test;

#[path = "include/wi814_lambda_view_test.rs"]
mod wi814_lambda_view_test;

#[path = "include/wi1014_literal_view_test.rs"]
mod wi1014_literal_view_test;

#[path = "include/wi819_annotation_channel_test.rs"]
mod wi819_annotation_channel_test;

#[path = "include/wi818_executable_backing_test.rs"]
mod wi818_executable_backing_test;

#[path = "include/wi817_polyrec_requirement_test.rs"]
mod wi817_polyrec_requirement_test;

#[path = "include/wi828_unconstrained_requirement_test.rs"]
mod wi828_unconstrained_requirement_test;

#[path = "include/wi825_compound_element_test.rs"]
mod wi825_compound_element_test;

#[path = "include/wi827_candidate_matching_sigma_test.rs"]
mod wi827_candidate_matching_sigma_test;

#[path = "include/wi829_defer_sole_cover_sigma_test.rs"]
mod wi829_defer_sole_cover_sigma_test;

#[path = "include/wi826_cover_walk_orientation_test.rs"]
mod wi826_cover_walk_orientation_test;

#[path = "include/wi823_op_param_requires_coverage_test.rs"]
mod wi823_op_param_requires_coverage_test;

#[path = "include/wi824_abstract_mispin_test.rs"]
mod wi824_abstract_mispin_test;

#[path = "include/wi822_op_scoped_supply_test.rs"]
mod wi822_op_scoped_supply_test;

#[path = "include/wi836_type_var_arg_agreement_test.rs"]
mod wi836_type_var_arg_agreement_test;

#[path = "include/wi838_mixed_provider_coherence_test.rs"]
mod wi838_mixed_provider_coherence_test;

#[path = "include/wi839_call_bracket_channel_test.rs"]
mod wi839_call_bracket_channel_test;

#[path = "include/wi849_type_param_var_test.rs"]
mod wi849_type_param_var_test;

#[path = "include/wi850_type_param_default_test.rs"]
mod wi850_type_param_default_test;

#[path = "include/wi851_unknown_field_label_test.rs"]
mod wi851_unknown_field_label_test;

#[path = "include/wi853_top_level_import_test.rs"]
mod wi853_top_level_import_test;

#[path = "include/wi840_named_requires_slot_test.rs"]
mod wi840_named_requires_slot_test;

#[path = "include/wi837_witness_eq_dispatch_test.rs"]
mod wi837_witness_eq_dispatch_test;

#[path = "include/wi855_ambiguous_requirement_test.rs"]
mod wi855_ambiguous_requirement_test;

#[path = "include/wi841_call_site_selection_test.rs"]
mod wi841_call_site_selection_test;

#[path = "include/wi842_bracketless_readers_test.rs"]
mod wi842_bracketless_readers_test;

#[path = "include/wi843_coexisting_instances_test.rs"]
mod wi843_coexisting_instances_test;

#[path = "include/wi844_sorted_set_driver_test.rs"]
mod wi844_sorted_set_driver_test;
#[path = "include/wi456_sorted_set_collection_test.rs"]
mod wi456_sorted_set_collection_test;
#[path = "include/wi456_sorted_set_tree_test.rs"]
mod wi456_sorted_set_tree_test;
#[path = "include/wi456_no_scope_route_test.rs"]
mod wi456_no_scope_route_test;

#[path = "include/wi1109_derived_row_diamond_test.rs"]
mod wi1109_derived_row_diamond_test;
#[path = "include/wi1109_derived_row_member_test.rs"]
mod wi1109_derived_row_member_test;
#[path = "include/wi1109_ordering_tower_test.rs"]
mod wi1109_ordering_tower_test;
#[path = "include/wi1110_supply_source_test.rs"]
mod wi1110_supply_source_test;

#[path = "include/wi857_dictionary_layout_test.rs"]
mod wi857_dictionary_layout_test;

#[path = "include/wi865_absence_reason_test.rs"]
mod wi865_absence_reason_test;

#[path = "include/wi858_pair_orderings_test.rs"]
mod wi858_pair_orderings_test;

#[path = "include/wi859_self_provider_candidate_test.rs"]
mod wi859_self_provider_candidate_test;

#[path = "include/wi860_default_provider_relations_test.rs"]
mod wi860_default_provider_relations_test;

#[path = "include/wi861_rung2a_default_dispatch_test.rs"]
mod wi861_rung2a_default_dispatch_test;

#[path = "include/wi845_import_is_visibility_test.rs"]
mod wi845_import_is_visibility_test;

#[path = "include/wi862_default_provides_sugar_test.rs"]
mod wi862_default_provides_sugar_test;

#[path = "include/wi869_per_provision_conditions_test.rs"]
mod wi869_per_provision_conditions_test;

#[path = "include/wi870_bracket_value_slot_test.rs"]
mod wi870_bracket_value_slot_test;

#[path = "include/wi872_short_name_sort_identity_test.rs"]
mod wi872_short_name_sort_identity_test;

#[path = "include/wi876_operation_mapping_test.rs"]
mod wi876_operation_mapping_test;

#[path = "include/wi889_const_mapping_test.rs"]
mod wi889_const_mapping_test;

#[path = "include/wi881_float_arithmetic_test.rs"]
mod wi881_float_arithmetic_test;

#[path = "include/wi884_sibling_backing_test.rs"]
mod wi884_sibling_backing_test;

#[path = "include/wi885_simp_defined_provider_operation_test.rs"]
mod wi885_simp_defined_provider_operation_test;

#[path = "include/wi882_deleted_denials_test.rs"]
mod wi882_deleted_denials_test;

#[path = "include/wi883_spec_op_at_non_instance_test.rs"]
mod wi883_spec_op_at_non_instance_test;

#[path = "include/wi886_cpp_mapping_language_test.rs"]
mod wi886_cpp_mapping_language_test;

#[path = "include/wi893_comment_eats_simp_test.rs"]
mod wi893_comment_eats_simp_test;

#[path = "include/wi894_rule_functor_scope_test.rs"]
mod wi894_rule_functor_scope_test;

#[path = "include/wi896_labeled_predicate_head_test.rs"]
mod wi896_labeled_predicate_head_test;

#[path = "include/wi898_equation_functor_kind_test.rs"]
mod wi898_equation_functor_kind_test;

#[path = "include/wi899_builtin_clause_coexistence_test.rs"]
mod wi899_builtin_clause_coexistence_test;

#[path = "include/wi900_implicit_tier_agreement_test.rs"]
mod wi900_implicit_tier_agreement_test;

#[path = "include/wi907_ambiguous_name_ladder_test.rs"]
mod wi907_ambiguous_name_ladder_test;

#[path = "include/wi908_global_name_ladder_test.rs"]
mod wi908_global_name_ladder_test;
#[path = "include/wi912_persisted_name_ladder_test.rs"]
mod wi912_persisted_name_ladder_test;

#[path = "include/wi916_external_ref_symbol_test.rs"]
mod wi916_external_ref_symbol_test;

#[path = "include/wi917_ambiguous_dotted_head_test.rs"]
mod wi917_ambiguous_dotted_head_test;

#[path = "include/wi919_mirror_policy_keying_test.rs"]
mod wi919_mirror_policy_keying_test;

#[path = "include/wi920_resident_write_domain_test.rs"]
mod wi920_resident_write_domain_test;

#[path = "include/wi926_eponymous_entity_test.rs"]
mod wi926_eponymous_entity_test;

#[path = "include/wi927_bracket_surface_test.rs"]
mod wi927_bracket_surface_test;

#[path = "include/wi925_entity_desugaring_test.rs"]
mod wi925_entity_desugaring_test;

#[path = "include/wi928_entity_load_record_test.rs"]
mod wi928_entity_load_record_test;
#[path = "include/wi930_declaration_records_typecheck_test.rs"]
mod wi930_declaration_records_typecheck_test;

#[path = "include/wi931_free_standing_provider_backing_test.rs"]
mod wi931_free_standing_provider_backing_test;

// WI-933's file is GONE (WI-20260917-S8JYF). It drove the refusal of a
// namespace-level bracket-less `fact <Spec>` — a spelling that read as a provision
// and named no carrier. The retirement removed the reading, so there is no
// carrier-less provision fact left to refuse: that text is an ordinary nullary
// fact. Its successor is `wi_s8jyf_provision_spelling_test`, which carries WI-933's
// population as rows of its own.
#[path = "include/wi_s8jyf_provision_spelling_test.rs"]
mod wi_s8jyf_provision_spelling_test;

#[path = "include/wi936_field_type_load_order_test.rs"]
mod wi936_field_type_load_order_test;

#[path = "include/wi946_belongs_to_readers_test.rs"]
mod wi946_belongs_to_readers_test;

#[path = "include/wi943_type_param_identity_test.rs"]
mod wi943_type_param_identity_test;

#[path = "include/wi948_written_connective_head_test.rs"]
mod wi948_written_connective_head_test;

#[path = "include/wi1093_defaulted_call_instance_dict_test.rs"]
mod wi1093_defaulted_call_instance_dict_test;
#[path = "include/wi1092_dispatched_rule_defined_target_test.rs"]
mod wi1092_dispatched_rule_defined_target_test;
#[path = "include/wi1090_struct_eq_is_a_test_test.rs"]
mod wi1090_struct_eq_is_a_test_test;

#[path = "include/wi968_builtin_registration_names_test.rs"]
mod wi968_builtin_registration_names_test;

#[path = "include/wi966_loader_verdict_test.rs"]
mod wi966_loader_verdict_test;

#[path = "include/wi956_kind_gate_test.rs"]
mod wi956_kind_gate_test;

#[path = "include/wi974_kind_set_order_twin_test.rs"]
mod wi974_kind_set_order_twin_test;
#[path = "include/wi_7exey_sort_operation_face_test.rs"]
mod wi_7exey_sort_operation_face_test;
#[path = "include/wi_drgcp_precondition_goal_spelling_test.rs"]
mod wi_drgcp_precondition_goal_spelling_test;

#[path = "include/wi1010_defaulted_op_instance_fact_test.rs"]
mod wi1010_defaulted_op_instance_fact_test;

#[path = "include/wi1012_static_supplier_tie_test.rs"]
mod wi1012_static_supplier_tie_test;
#[path = "include/wi_zawx9_defaulted_dictionary_dispatch_test.rs"]
mod wi_zawx9_defaulted_dictionary_dispatch_test;
#[path = "include/wi_0bd56_third_sort_member_dictionary_test.rs"]
mod wi_0bd56_third_sort_member_dictionary_test;
#[path = "include/wi_r4g9v_provides_holds_where_its_provider_does_test.rs"]
mod wi_r4g9v_provides_holds_where_its_provider_does_test;
#[path = "include/wi_7k84m_one_supplier_answer_test.rs"]
mod wi_7k84m_one_supplier_answer_test;
#[path = "include/wi_tsys6_own_eq_decides_test.rs"]
mod wi_tsys6_own_eq_decides_test;

#[path = "include/wi1013_call_type_args_view_test.rs"]
mod wi1013_call_type_args_view_test;

#[path = "include/wi1026_rule_body_spec_op_dispatch_test.rs"]
mod wi1026_rule_body_spec_op_dispatch_test;

// Moved out of tests/*.rs (WI-244 convention, 2026-08-06): each of these was its
// own test binary; they are ordinary per-WI tests with no reason to be separate.

#[path = "include/wi1008_secondary_entry_dispatch_test.rs"]
mod wi1008_secondary_entry_dispatch_test;

#[path = "include/wi1016_symbol_carrier_test.rs"]
mod wi1016_symbol_carrier_test;

#[path = "include/wi1019_native_carrier_view_test.rs"]
mod wi1019_native_carrier_view_test;

#[path = "include/wi1023_structural_carrier_test.rs"]
mod wi1023_structural_carrier_test;

#[path = "include/wi1024_value_functor_test.rs"]
mod wi1024_value_functor_test;

#[path = "include/wi1025_occurrence_referent_test.rs"]
mod wi1025_occurrence_referent_test;

#[path = "include/wi1027_bodyless_supplier_tie_test.rs"]
mod wi1027_bodyless_supplier_tie_test;

#[path = "include/wi1032_provision_dedup_test.rs"]
mod wi1032_provision_dedup_test;

#[path = "include/wi1046_boolean_goal_routing_test.rs"]
mod wi1046_boolean_goal_routing_test;

#[path = "include/wi1034_undefined_rule_body_goal_test.rs"]
mod wi1034_undefined_rule_body_goal_test;

#[path = "include/wi1035_dot_member_supplier_tie_test.rs"]
mod wi1035_dot_member_supplier_tie_test;

#[path = "include/wi537_local_interpretation_test.rs"]
mod wi537_local_interpretation_test;

#[path = "include/wi538_local_proof_test.rs"]
mod wi538_local_proof_test;

#[path = "include/wi539_contract_proof_test.rs"]
mod wi539_contract_proof_test;

#[path = "include/wi558_proof_verify_test.rs"]
mod wi558_proof_verify_test;

#[path = "include/wi577_dictionary_test.rs"]
mod wi577_dictionary_test;

#[path = "include/wi669_defining_equations_test.rs"]
mod wi669_defining_equations_test;

#[path = "include/wi670_floundered_rule_test.rs"]
mod wi670_floundered_rule_test;

#[path = "include/wi687_match_specialization_test.rs"]
mod wi687_match_specialization_test;

#[path = "include/wi720_ctor_order_test.rs"]
mod wi720_ctor_order_test;

#[path = "include/wi722_compile_time_macro_test.rs"]
mod wi722_compile_time_macro_test;

#[path = "include/wi722_read_builtins_test.rs"]
mod wi722_read_builtins_test;

#[path = "include/wi977_scope_display_name_test.rs"]
mod wi977_scope_display_name_test;

#[path = "include/wi978_secondary_entry_provision_test.rs"]
mod wi978_secondary_entry_provision_test;

#[path = "include/wi979_declaration_order_test.rs"]
mod wi979_declaration_order_test;

#[path = "include/wi984_scope_identity_test.rs"]
mod wi984_scope_identity_test;

#[path = "include/wi993_wildcard_import_scope_kind_test.rs"]
mod wi993_wildcard_import_scope_kind_test;

#[path = "include/wi1089_import_binds_one_name_test.rs"]
mod wi1089_import_binds_one_name_test;

#[path = "include/wi994_variant_exposure_test.rs"]
mod wi994_variant_exposure_test;

#[path = "include/wi995_import_file_locality_test.rs"]
mod wi995_import_file_locality_test;

#[path = "include/wi997_declaration_ledger_test.rs"]
mod wi997_declaration_ledger_test;

#[path = "include/wi999_name_capture_test.rs"]
mod wi999_name_capture_test;

#[path = "include/wi939_contains_rename_test.rs"]
mod wi939_contains_rename_test;

#[path = "include/wi939_one_definition_test.rs"]
mod wi939_one_definition_test;

#[path = "include/wi929_dotted_secondary_entry_test.rs"]
mod wi929_dotted_secondary_entry_test;

#[path = "include/wi1000_secondary_entry_content_test.rs"]
mod wi1000_secondary_entry_content_test;

#[path = "include/wi_apxss_clause_landing_test.rs"]
mod wi_apxss_clause_landing_test;

#[path = "include/wi1001_secondary_entry_rule_test.rs"]
mod wi1001_secondary_entry_rule_test;

#[path = "include/wi1003_secondary_entry_gaps_test.rs"]
mod wi1003_secondary_entry_gaps_test;

#[path = "include/wi879_fact_driven_resolver_builtins_test.rs"]
mod wi879_fact_driven_resolver_builtins_test;

#[path = "include/wi1036_builtin_defaulted_dispatch_test.rs"]
mod wi1036_builtin_defaulted_dispatch_test;
#[path = "include/wi1040_require_clause_dictionary_test.rs"]
mod wi1040_require_clause_dictionary_test;
#[path = "include/wi1042_defaulted_gate_test.rs"]
mod wi1042_defaulted_gate_test;
#[path = "include/wi1043_bodyless_rule_body_test.rs"]
mod wi1043_bodyless_rule_body_test;
#[path = "include/wi1045_one_dictionary_representation_test.rs"]
mod wi1045_one_dictionary_representation_test;

#[path = "include/wi1037_requires_impl_rule_body_test.rs"]
mod wi1037_requires_impl_rule_body_test;

#[path = "include/wi1056_rule_body_type_check_test.rs"]
mod wi1056_rule_body_type_check_test;

#[path = "include/wi1059_unwritten_param_rigid_test.rs"]
mod wi1059_unwritten_param_rigid_test;

#[path = "include/wi1063_existential_return_test.rs"]
mod wi1063_existential_return_test;

#[path = "include/wi1061_unwritten_slot_positions_test.rs"]
mod wi1061_unwritten_slot_positions_test;

#[path = "include/wi1049_effect_polymorphic_diagnostic_test.rs"]
mod wi1049_effect_polymorphic_diagnostic_test;

#[path = "include/wi1048_requires_shadow_refinement_test.rs"]
mod wi1048_requires_shadow_refinement_test;

#[path = "include/wi1049_duplicate_operation_declaration_test.rs"]
mod wi1049_duplicate_operation_declaration_test;

// Guards this very layout: every include/ file registered exactly once, across
// anthill-core, anthill-cli and anthill-todo. An unregistered file is compiled
// never and run never, silently.
#[path = "include/include_registration_test.rs"]
mod include_registration_test;

#[path = "include/wi1058_rule_body_position_test.rs"]
mod wi1058_rule_body_position_test;

#[path = "include/wi954_published_type_param_var_test.rs"]
mod wi954_published_type_param_var_test;

#[path = "include/wi1044_query_spec_op_dispatch_test.rs"]
mod wi1044_query_spec_op_dispatch_test;

#[path = "include/wi1070_operation_description_test.rs"]
mod wi1070_operation_description_test;

#[path = "include/wi1072_declaration_description_test.rs"]
mod wi1072_declaration_description_test;

#[path = "include/wi1069_provides_binding_carrier_test.rs"]
mod wi1069_provides_binding_carrier_test;

#[path = "include/wi1075_absolute_path_test.rs"]
mod wi1075_absolute_path_test;

#[path = "include/wi1076_self_representing_spec_carrier_test.rs"]
mod wi1076_self_representing_spec_carrier_test;

#[path = "include/wi1078_unbound_return_var_test.rs"]
mod wi1078_unbound_return_var_test;

#[path = "include/wi1079_variable_forms_reflect_test.rs"]
mod wi1079_variable_forms_reflect_test;

#[path = "include/wi1082_self_return_tie_test.rs"]
mod wi1082_self_return_tie_test;

#[path = "include/wi1077_accepts_vs_receives_test.rs"]
mod wi1077_accepts_vs_receives_test;

#[path = "include/wi1083_polytype_test.rs"]
mod wi1083_polytype_test;

#[path = "include/wi1085_arrow_param_relation_test.rs"]
mod wi1085_arrow_param_relation_test;

#[path = "include/wi1087_function_slot_spread_test.rs"]
mod wi1087_function_slot_spread_test;

#[path = "include/wi1088_spread_labels_identity_test.rs"]
mod wi1088_spread_labels_identity_test;

#[path = "include/wi1094_named_slot_inference_test.rs"]
mod wi1094_named_slot_inference_test;

#[path = "include/wi945_unconstrained_sort_element_test.rs"]
mod wi945_unconstrained_sort_element_test;

#[path = "include/wi1095_uncounted_frame_read_channels_test.rs"]
mod wi1095_uncounted_frame_read_channels_test;

#[path = "include/wi1096_list_literal_lowering_test.rs"]
mod wi1096_list_literal_lowering_test;
#[path = "include/wi1099_list_literal_twin_test.rs"]
mod wi1099_list_literal_twin_test;
#[path = "include/wi_kdmqs_const_data_slot_test.rs"]
mod wi_kdmqs_const_data_slot_test;
#[path = "include/wi_ndg34_const_goal_test.rs"]
mod wi_ndg34_const_goal_test;

#[path = "include/wi1098_derive_eq_total_test.rs"]
mod wi1098_derive_eq_total_test;

#[path = "include/wi1102_unsatisfiable_requirement_test.rs"]
mod wi1102_unsatisfiable_requirement_test;

#[path = "include/wi1103_derived_provision_reload_test.rs"]
mod wi1103_derived_provision_reload_test;

#[path = "include/wi1100_call_arity_test.rs"]
mod wi1100_call_arity_test;

#[path = "include/wi1104_relational_column_test.rs"]
mod wi1104_relational_column_test;

#[path = "include/wi1106_parametric_data_sort_test.rs"]
mod wi1106_parametric_data_sort_test;

#[path = "include/wi1111_provision_chain_search_test.rs"]
mod wi1111_provision_chain_search_test;

#[path = "include/wi915_global_scope_read_test.rs"]
mod wi915_global_scope_read_test;
#[path = "include/wi987_global_scope_sentinel_test.rs"]
mod wi987_global_scope_sentinel_test;

#[path = "include/wi830_mirror_coverage_test.rs"]
mod wi830_mirror_coverage_test;

#[path = "include/wi830_extent_binding_test.rs"]
mod wi830_extent_binding_test;

#[path = "include/wi913_host_name_ladder_test.rs"]
mod wi913_host_name_ladder_test;

#[path = "include/wi728_membership_operand_test.rs"]
mod wi728_membership_operand_test;

#[path = "include/wi1119_dot_on_constrained_param_test.rs"]
mod wi1119_dot_on_constrained_param_test;

#[path = "include/wi1114_item_per_file_store_test.rs"]
mod wi1114_item_per_file_store_test;

#[path = "include/wi733_relation_head_eval_test.rs"]
mod wi733_relation_head_eval_test;

#[path = "include/wi1125_neq_not_an_override_test.rs"]
mod wi1125_neq_not_an_override_test;

#[path = "include/wi1magr_member_signature_test.rs"]
mod wi1magr_member_signature_test;

#[path = "include/wi_yqb1y_one_column_relation_test.rs"]
mod wi_yqb1y_one_column_relation_test;

#[path = "include/wi_7x7nk_projection_names_no_column_test.rs"]
mod wi_7x7nk_projection_names_no_column_test;

#[path = "include/wi731_rename_test.rs"]
mod wi731_rename_test;

#[path = "include/wi1130_positional_capture_test.rs"]
mod wi1130_positional_capture_test;

#[path = "include/wi1131_one_field_named_tuple_test.rs"]
mod wi1131_one_field_named_tuple_test;

#[path = "include/wi1122_embedder_host_fn_test.rs"]
mod wi1122_embedder_host_fn_test;

#[path = "include/wi866_dictionary_layout_source_test.rs"]
mod wi866_dictionary_layout_source_test;


#[path = "include/wi868_absence_representation_test.rs"]
mod wi868_absence_representation_test;

#[path = "include/wi873_dispatch_rewrite_completeness_test.rs"]
mod wi873_dispatch_rewrite_completeness_test;

#[path = "include/wi_33h3p_dot_call_receiver_span_test.rs"]
mod wi_33h3p_dot_call_receiver_span_test;

#[path = "include/wi_5r2xt_macro_spliced_call_name_test.rs"]
mod wi_5r2xt_macro_spliced_call_name_test;

#[path = "include/wi888_equational_head_connective_test.rs"]
mod wi888_equational_head_connective_test;

#[path = "include/wi567_flow_guard_discharge_test.rs"]
mod wi567_flow_guard_discharge_test;

#[path = "include/wi329_handler_discharge_test.rs"]
mod wi329_handler_discharge_test;

#[path = "include/wi_ffpgd_answer_dedup_test.rs"]
mod wi_ffpgd_answer_dedup_test;

#[path = "include/wi980_rule_head_order_test.rs"]
mod wi980_rule_head_order_test;

#[path = "include/wi_c666a_unguarded_non_enclosing_join_test.rs"]
mod wi_c666a_unguarded_non_enclosing_join_test;

#[path = "include/wimh90f_kernel_not_test.rs"]
mod wimh90f_kernel_not_test;

#[path = "include/wi_d0exd_equation_subject_owner_test.rs"]
mod wi_d0exd_equation_subject_owner_test;

#[path = "include/wi_fqc85_rule_declaration_test.rs"]
mod wi_fqc85_rule_declaration_test;
#[path = "include/wi_tzsaw_inner_name_after_join_test.rs"]
mod wi_tzsaw_inner_name_after_join_test;

#[path = "include/wi_j38je_boolean_goal_test.rs"]
mod wi_j38je_boolean_goal_test;
#[path = "include/wi_j03at_marker_identity_test.rs"]
mod wi_j03at_marker_identity_test;

#[path = "include/wi_vpewk_host_op_operand_test.rs"]
mod wi_vpewk_host_op_operand_test;

#[path = "include/wi_rkmd4_type_var_param_slot_test.rs"]
mod wi_rkmd4_type_var_param_slot_test;

#[path = "include/wi1fkr2_op_type_var_threads_test.rs"]
mod wi1fkr2_op_type_var_threads_test;

#[path = "include/wi_ak2aj_written_typed_var_test.rs"]
mod wi_ak2aj_written_typed_var_test;

#[path = "include/m460d_requires_reaches_spec_members_test.rs"]
mod m460d_requires_reaches_spec_members_test;

#[path = "include/wi9pgcm_type_level_precondition_test.rs"]
mod wi9pgcm_type_level_precondition_test;

#[path = "include/wi_akkwf_written_marker_call_test.rs"]
mod wi_akkwf_written_marker_call_test;

#[path = "include/wi_gmg6n_metadata_slot_drift_test.rs"]
mod wi_gmg6n_metadata_slot_drift_test;

#[path = "include/wi_spgbp_scoped_kb_test.rs"]
mod wi_spgbp_scoped_kb_test;

#[path = "include/wi_5xbbq_layer_delta_test.rs"]
mod wi_5xbbq_layer_delta_test;

#[path = "include/wi_x9rrn_provided_member_address_test.rs"]
mod wi_x9rrn_provided_member_address_test;

#[path = "include/wi_xftc7_provided_child_in_type_position_test.rs"]
mod wi_xftc7_provided_child_in_type_position_test;

#[path = "include/wi_jsfhg_variant_type_is_inhabited_test.rs"]
mod wi_jsfhg_variant_type_is_inhabited_test;

#[path = "include/wi_nb88h_member_import_stops_at_the_sort_test.rs"]
mod wi_nb88h_member_import_stops_at_the_sort_test;

#[path = "include/wi_vm3yb_effect_registration_test.rs"]
mod wi_vm3yb_effect_registration_test;

#[path = "include/wi_cbrsw_permission_effect_test.rs"]
mod wi_cbrsw_permission_effect_test;

#[path = "include/wi880_arithmetic_mapping_test.rs"]
mod wi880_arithmetic_mapping_test;

#[path = "include/wi880_reflect_mapping_test.rs"]
mod wi880_reflect_mapping_test;

#[path = "include/wi_p1tpe_unfold_eq_semantic_test.rs"]
mod wi_p1tpe_unfold_eq_semantic_test;

#[path = "include/wi_ej5f5_bare_ctor_pattern_test.rs"]
mod wi_ej5f5_bare_ctor_pattern_test;

#[path = "include/wi_2yhz3_answer_binding_test.rs"]
mod wi_2yhz3_answer_binding_test;

#[path = "include/wi_1f0qp_mixed_ctor_pattern_test.rs"]
mod wi_1f0qp_mixed_ctor_pattern_test;

#[path = "include/wi_t2470_positional_ctor_in_op_body_test.rs"]
mod wi_t2470_positional_ctor_in_op_body_test;

#[path = "include/wi_2tmb5_bare_op_name_zero_arg_reading_test.rs"]
mod wi_2tmb5_bare_op_name_zero_arg_reading_test;

#[path = "include/wi_5nszy_arrow_reaches_a_nested_bare_name_test.rs"]
mod wi_5nszy_arrow_reaches_a_nested_bare_name_test;

#[path = "include/wi_n2fhm_find_callback_dot_test.rs"]
mod wi_n2fhm_find_callback_dot_test;

#[path = "include/wi_1ssxm_match_scrutinee_error_test.rs"]
mod wi_1ssxm_match_scrutinee_error_test;

#[path = "include/wi_ybbc3_compound_expression_positions_test.rs"]
mod wi_ybbc3_compound_expression_positions_test;

#[path = "include/typer_capability_matrix_test.rs"]
mod typer_capability_matrix_test;

#[path = "include/wi_9tgp7_branch_expected_flex_var_test.rs"]
mod wi_9tgp7_branch_expected_flex_var_test;

#[path = "include/prelude_emptiness_and_exists_test.rs"]
mod prelude_emptiness_and_exists_test;

#[path = "include/n01py_witness_provision_subtype_test.rs"]
mod n01py_witness_provision_subtype_test;
#[path = "include/wi_2nmxa_denoted_provision_binding_test.rs"]
mod wi_2nmxa_denoted_provision_binding_test;
#[path = "include/wi_tj3g4_valued_key_positions_test.rs"]
mod wi_tj3g4_valued_key_positions_test;
#[path = "include/wi_7ab56_projection_key_test.rs"]
mod wi_7ab56_projection_key_test;
#[path = "include/wi_swphb_partly_abstract_key_test.rs"]
mod wi_swphb_partly_abstract_key_test;
#[path = "include/wi_sg16k_lambda_binder_projection_test.rs"]
mod wi_sg16k_lambda_binder_projection_test;
#[path = "include/wi_95s43_own_carrier_projection_test.rs"]
mod wi_95s43_own_carrier_projection_test;
#[path = "include/wi_g5fk3_bounded_param_projection_test.rs"]
mod wi_g5fk3_bounded_param_projection_test;
#[path = "include/wi_g36kk_provision_binding_at_argument_test.rs"]
mod wi_g36kk_provision_binding_at_argument_test;
#[path = "include/wi_pndtk_open_slot_at_argument_test.rs"]
mod wi_pndtk_open_slot_at_argument_test;
#[path = "include/wi_dapcn_s2_citation_fixes_types_test.rs"]
mod wi_dapcn_s2_citation_fixes_types_test;
#[path = "include/wi_dapcn_s3_quantified_bounds_test.rs"]
mod wi_dapcn_s3_quantified_bounds_test;
#[path = "include/wi_dapcn_s33_column_domain_test.rs"]
mod wi_dapcn_s33_column_domain_test;
#[path = "include/wi_dapcn_s34_facts_by_type_test.rs"]
mod wi_dapcn_s34_facts_by_type_test;
#[path = "include/wi_dapcn_s35_types_from_the_citation_test.rs"]
mod wi_dapcn_s35_types_from_the_citation_test;
#[path = "include/wi_dapcn_s35c_scoped_goals_test.rs"]
mod wi_dapcn_s35c_scoped_goals_test;
#[path = "include/wi_dapcn_s35c_constraint_query_test.rs"]
mod wi_dapcn_s35c_constraint_query_test;
#[path = "include/wi_dapcn_s35c_simplify_typed_test.rs"]
mod wi_dapcn_s35c_simplify_typed_test;
#[path = "include/wi_dapcn_s35d_refused_at_load_test.rs"]
mod wi_dapcn_s35d_refused_at_load_test;
#[path = "include/wi_dapcn_s35d_sort_with_no_constructors_test.rs"]
mod wi_dapcn_s35d_sort_with_no_constructors_test;
#[path = "include/wi_dapcn_s35e_no_type_off_a_value_test.rs"]
mod wi_dapcn_s35e_no_type_off_a_value_test;

#[path = "include/x13yv_map_map_chain_test.rs"]
mod x13yv_map_map_chain_test;

#[path = "include/wi_bad3v_dot_type_arg_bracket_test.rs"]
mod wi_bad3v_dot_type_arg_bracket_test;

#[path = "include/wi_gnpg7_transitive_provider_view_test.rs"]
mod wi_gnpg7_transitive_provider_view_test;

#[path = "include/wi_xzmgc_composed_carrier_param_test.rs"]
mod wi_xzmgc_composed_carrier_param_test;

#[path = "include/wi_9njtx_provider_instantiation_rollback_test.rs"]
mod wi_9njtx_provider_instantiation_rollback_test;

#[path = "include/wi_w6jh0_companion_receiver_bracket_test.rs"]
mod wi_w6jh0_companion_receiver_bracket_test;

#[path = "include/wi_dqd5w_spec_op_relational_view_test.rs"]
mod wi_dqd5w_spec_op_relational_view_test;

#[path = "include/wi_vfakk_declaration_description_test.rs"]
mod wi_vfakk_declaration_description_test;
#[path = "include/wi_mvqp8_generated_label_test.rs"]
mod wi_mvqp8_generated_label_test;
#[path = "include/wi_g8e02_derived_labels_test.rs"]
mod wi_g8e02_derived_labels_test;

#[path = "include/wi_g8e02_sld_proof_test.rs"]
mod wi_g8e02_sld_proof_test;

#[path = "include/wi_nx4fd_functional_relation_row_param_test.rs"]
mod wi_nx4fd_functional_relation_row_param_test;

#[path = "include/wi_x9pb4_require_dictionary_element_test.rs"]
mod wi_x9pb4_require_dictionary_element_test;

#[path = "include/wi_rsrp5_effect_label_routes_test.rs"]
mod wi_rsrp5_effect_label_routes_test;

#[path = "include/wi_kxnex_provision_names_carrier_test.rs"]
mod wi_kxnex_provision_names_carrier_test;

#[path = "include/wi_pyns2_written_row_type_argument_test.rs"]
mod wi_pyns2_written_row_type_argument_test;

#[path = "include/wi_v25n3_written_row_label_test.rs"]
mod wi_v25n3_written_row_label_test;

#[path = "include/wi_jm7a8_precondition_effect_test.rs"]
mod wi_jm7a8_precondition_effect_test;

#[path = "include/wi_p0qgf_abstract_values_are_instances_test.rs"]
mod wi_p0qgf_abstract_values_are_instances_test;
#[path = "include/wi_p0qgf_spec_instance_values_test.rs"]
mod wi_p0qgf_spec_instance_values_test;
#[path = "include/wi_p0qgf_lambda_instance_test.rs"]
mod wi_p0qgf_lambda_instance_test;
#[path = "include/wi_p0qgf_provision_at_a_parameter_test.rs"]
mod wi_p0qgf_provision_at_a_parameter_test;
#[path = "include/wi_q2c01_parameterless_dictionary_test.rs"]
mod wi_q2c01_parameterless_dictionary_test;
#[path = "include/wi_dy84v_requires_data_sort_test.rs"]
mod wi_dy84v_requires_data_sort_test;
#[path = "include/wi_0fthq_handed_dictionary_test.rs"]
mod wi_0fthq_handed_dictionary_test;
#[path = "include/wi_5cz9f_named_provider_test.rs"]
mod wi_5cz9f_named_provider_test;
#[path = "include/wi_fcmja_member_type_value_test.rs"]
mod wi_fcmja_member_type_value_test;
#[path = "include/wi_64272_constructor_slot_test.rs"]
mod wi_64272_constructor_slot_test;
#[path = "include/wi_h31pj_binding_kind_test.rs"]
mod wi_h31pj_binding_kind_test;
#[path = "include/wi_2ksaa_dictionary_instance_test.rs"]
mod wi_2ksaa_dictionary_instance_test;
#[path = "include/wi_p85z7_paren_less_nullary_head_test.rs"]
mod wi_p85z7_paren_less_nullary_head_test;

#[path = "include/wi_rdgqc_deferred_import_mint_test.rs"]
mod wi_rdgqc_deferred_import_mint_test;

#[path = "include/wi_rdgqc_head_introduction_census_test.rs"]
mod wi_rdgqc_head_introduction_census_test;

#[path = "include/wi_ne0e4_multi_head_introduction_test.rs"]
mod wi_ne0e4_multi_head_introduction_test;

#[path = "include/wi_rmzqz_host_block_rule_label_test.rs"]
mod wi_rmzqz_host_block_rule_label_test;

#[path = "include/wi_8k4rb_equation_subject_goal_position_test.rs"]
mod wi_8k4rb_equation_subject_goal_position_test;

#[path = "include/wi_719fj_dotted_paren_less_citation_test.rs"]
mod wi_719fj_dotted_paren_less_citation_test;

#[path = "include/wi_czj2n_nullary_spelling_test.rs"]
mod wi_czj2n_nullary_spelling_test;

#[path = "include/wi_vnwaw_dotted_goal_readings_test.rs"]
mod wi_vnwaw_dotted_goal_readings_test;

#[path = "include/wi_vzc2c_connective_branch_op_test.rs"]
mod wi_vzc2c_connective_branch_op_test;

#[path = "include/wi_4nekz_dotted_equation_operand_test.rs"]
mod wi_4nekz_dotted_equation_operand_test;
#[path = "include/wi_40ksw_dotted_name_without_value_test.rs"]
mod wi_40ksw_dotted_name_without_value_test;

#[path = "include/wi_2sz88_entity_ctor_native_occurrence_test.rs"]
mod wi_2sz88_entity_ctor_native_occurrence_test;

#[path = "include/wi_2nxac_collection_literal_native_occurrence_test.rs"]
mod wi_2nxac_collection_literal_native_occurrence_test;

#[path = "include/wi_fc2x4_lambda_in_a_rule_test.rs"]
mod wi_fc2x4_lambda_in_a_rule_test;

#[path = "include/wi_50b2k_binder_inference_test.rs"]
mod wi_50b2k_binder_inference_test;
#[path = "include/wi_fcz3n_simp_rhs_occurrence_test.rs"]
mod wi_fcz3n_simp_rhs_occurrence_test;
#[path = "include/wi_byj0x_simp_rhs_dotted_member_test.rs"]
mod wi_byj0x_simp_rhs_dotted_member_test;
#[path = "include/wi_jr3ad_contract_clause_renaming_test.rs"]
mod wi_jr3ad_contract_clause_renaming_test;
#[path = "include/wi_7bjgq_host_call_assuming_requires_test.rs"]
mod wi_7bjgq_host_call_assuming_requires_test;
#[path = "include/wi_3r78f_selection_dictionary_test.rs"]
mod wi_3r78f_selection_dictionary_test;
#[path = "include/wi_78b4m_contract_clause_names_test.rs"]
mod wi_78b4m_contract_clause_names_test;
#[path = "include/wi_ezqgx_contract_clause_path_names_nothing_test.rs"]
mod wi_ezqgx_contract_clause_path_names_nothing_test;

#[path = "include/wi_w9d4z_one_mistake_one_diagnosis_test.rs"]
mod wi_w9d4z_one_mistake_one_diagnosis_test;
#[path = "include/wi_nnq1s_member_supplies_only_where_it_fits_test.rs"]
mod wi_nnq1s_member_supplies_only_where_it_fits_test;

#[path = "include/wi_2m5xr_fact_spelling_frame_test.rs"]
mod wi_2m5xr_fact_spelling_frame_test;

#[path = "include/wi_h054k_type_position_subst_test.rs"]
mod wi_h054k_type_position_subst_test;

#[path = "include/wi_j0rm4_query_pattern_carrier_test.rs"]
mod wi_j0rm4_query_pattern_carrier_test;

#[path = "include/wi_qqpq2_tuple_carrier_test.rs"]
mod wi_qqpq2_tuple_carrier_test;

#[path = "include/wi_n20ez_answer_links_transient_test.rs"]
mod wi_n20ez_answer_links_transient_test;

#[path = "include/wi_60143_total_unify_descent_test.rs"]
mod wi_60143_total_unify_descent_test;

#[path = "include/wi14ev6_carrier_neutral_scalar_read_test.rs"]
mod wi14ev6_carrier_neutral_scalar_read_test;

#[path = "include/wi_emvcb_answer_is_a_value_test.rs"]
mod wi_emvcb_answer_is_a_value_test;

#[path = "include/wi_02err_type_var_occurrence_test.rs"]
mod wi_02err_type_var_occurrence_test;

#[path = "include/wi_q0093_type_value_occurrence_matrix_test.rs"]
mod wi_q0093_type_value_occurrence_matrix_test;
#[path = "include/wi_jm6zw_expectation_classifier_retired_test.rs"]
mod wi_jm6zw_expectation_classifier_retired_test;
#[path = "include/wi_zf3ak_umbrella_a_acceptance_test.rs"]
mod wi_zf3ak_umbrella_a_acceptance_test;
#[path = "include/wi_0zg83_unrunnable_binding_test.rs"]
mod wi_0zg83_unrunnable_binding_test;

#[path = "include/wi_7jdwy_hinted_literal_elements_test.rs"]
mod wi_7jdwy_hinted_literal_elements_test;

#[path = "include/wi_wbxgx_collection_literal_element_join_test.rs"]
mod wi_wbxgx_collection_literal_element_join_test;

#[path = "include/wi_m32c2_list_literal_at_a_slot_test.rs"]
mod wi_m32c2_list_literal_at_a_slot_test;

#[path = "include/wi_0qv5a_match_arm_guard_test.rs"]
mod wi_0qv5a_match_arm_guard_test;

#[path = "include/wi_bhcvt_parameter_bound_is_a_type_test.rs"]
mod wi_bhcvt_parameter_bound_is_a_type_test;
#[path = "include/wi_pw9a0_rule_tvar_in_bound_test.rs"]
mod wi_pw9a0_rule_tvar_in_bound_test;

#[path = "include/wi_8rjk8_guarded_equation_fires_test.rs"]
mod wi_8rjk8_guarded_equation_fires_test;

#[path = "include/wi_51w18_require_spec_type_args_test.rs"]
mod wi_51w18_require_spec_type_args_test;

#[path = "include/wi_z2p21_guard_at_a_sort_parameter_test.rs"]
mod wi_z2p21_guard_at_a_sort_parameter_test;
#[path = "include/wi_fdj0e_type_application_goal_test.rs"]
mod wi_fdj0e_type_application_goal_test;

#[path = "include/wi_qhdgc_require_spec_logical_variable_test.rs"]
mod wi_qhdgc_require_spec_logical_variable_test;

#[path = "include/wi_qmfc5_typed_head_anchor_test.rs"]
mod wi_qmfc5_typed_head_anchor_test;

#[path = "include/wi_96ztm_two_dictionaries_test.rs"]
mod wi_96ztm_two_dictionaries_test;

#[path = "include/wi_s8cbv_projection_requirement_test.rs"]
mod wi_s8cbv_projection_requirement_test;

#[path = "include/wi_c7anm_head_parameter_column_test.rs"]
mod wi_c7anm_head_parameter_column_test;

#[path = "include/wi_7nbzx_head_parameter_reach_test.rs"]
mod wi_7nbzx_head_parameter_reach_test;

#[path = "include/wi_7ypgm_goal_walk_flatness_test.rs"]
mod wi_7ypgm_goal_walk_flatness_test;

#[path = "include/wi_fdpj8_op_call_carrier_test.rs"]
mod wi_fdpj8_op_call_carrier_test;

#[path = "include/wi_fdpj8_apply_within_shape_test.rs"]
mod wi_fdpj8_apply_within_shape_test;

#[path = "include/wi_7tn1q_occurs_check_sort_alias_test.rs"]
mod wi_7tn1q_occurs_check_sort_alias_test;


#[path = "include/wi_3g1yt_scope_contract_discharge_test.rs"]
mod wi_3g1yt_scope_contract_discharge_test;
#[path = "include/wi_5g28a_rule_head_type_variables_test.rs"]
mod wi_5g28a_rule_head_type_variables_test;
#[path = "include/wi_5g28a_paren_less_citation_test.rs"]
mod wi_5g28a_paren_less_citation_test;
#[path = "include/wi_5g28a_rule_dictionary_test.rs"]
mod wi_5g28a_rule_dictionary_test;
#[path = "include/wi_5g28a_citation_bracket_test.rs"]
mod wi_5g28a_citation_bracket_test;
#[path = "include/wi_5g28a_sort_domain_test.rs"]
mod wi_5g28a_sort_domain_test;
#[path = "include/wi_shed7_default_body_sibling_test.rs"]
mod wi_shed7_default_body_sibling_test;
#[path = "include/wi_y9hsg_rule_body_default_body_test.rs"]
mod wi_y9hsg_rule_body_default_body_test;

#[path = "include/wi_me8wr_receiver_less_default_test.rs"]
mod wi_me8wr_receiver_less_default_test;
#[path = "include/wi_d5wfq_default_frame_test.rs"]
mod wi_d5wfq_default_frame_test;
#[path = "include/wi_sm910_ordering_dispatch_test.rs"]
mod wi_sm910_ordering_dispatch_test;
#[path = "include/wi_5bp39_scalar_eq_members_test.rs"]
mod wi_5bp39_scalar_eq_members_test;
#[path = "include/wi_jee0e_neq_body_test.rs"]
mod wi_jee0e_neq_body_test;
#[path = "include/wi_fem1j_derived_composite_eq_test.rs"]
mod wi_fem1j_derived_composite_eq_test;
#[path = "include/wi_tx62q_carrier_eq_test.rs"]
mod wi_tx62q_carrier_eq_test;
#[path = "include/wi_shed7_fillable_test.rs"]
mod wi_shed7_fillable_test;
#[path = "include/wi_shed7_reads_wait_test.rs"]
mod wi_shed7_reads_wait_test;
#[path = "include/wi_p7vp4_rule_body_requirements_test.rs"]
mod wi_p7vp4_rule_body_requirements_test;
#[path = "include/wi_atvc1_rule_goal_implicit_arguments_test.rs"]
mod wi_atvc1_rule_goal_implicit_arguments_test;
#[path = "include/wi_j9ssg_rule_citation_bracket_test.rs"]
mod wi_j9ssg_rule_citation_bracket_test;
#[path = "include/wi_0rrqp_clause_typed_through_constructor_test.rs"]
mod wi_0rrqp_clause_typed_through_constructor_test;
#[path = "include/wi_wf14z_clause_typed_as_a_whole_test.rs"]
mod wi_wf14z_clause_typed_as_a_whole_test;
#[path = "include/wi_qj6x1_a_builtin_judges_the_value_test.rs"]
mod wi_qj6x1_a_builtin_judges_the_value_test;
#[path = "include/wi_r1w5a_call_typed_as_an_operation_body_test.rs"]
mod wi_r1w5a_call_typed_as_an_operation_body_test;
#[path = "include/wi_r1w5a_effectful_call_refused_test.rs"]
mod wi_r1w5a_effectful_call_refused_test;
#[path = "include/wi_rydnv_one_classification_test.rs"]
mod wi_rydnv_one_classification_test;
#[path = "include/wi_wpvvy_labelled_builtin_call_test.rs"]
mod wi_wpvvy_labelled_builtin_call_test;
#[path = "include/a_set_literal_in_a_contract_test.rs"]
mod a_set_literal_in_a_contract_test;
#[path = "include/goal_list_is_a_conjunction_test.rs"]
mod goal_list_is_a_conjunction_test;
#[path = "include/rewrite_tag_off_equation_test.rs"]
mod rewrite_tag_off_equation_test;
#[path = "include/wi_x5sb4_guard_refutation_test.rs"]
mod wi_x5sb4_guard_refutation_test;
#[path = "include/wi_c9802_lambda_in_term_position_test.rs"]
mod wi_c9802_lambda_in_term_position_test;
#[path = "include/wi_0k8wd_selection_per_requirement_test.rs"]
mod wi_0k8wd_selection_per_requirement_test;
#[path = "include/wi_50zmn_two_requirements_of_one_sort_test.rs"]
mod wi_50zmn_two_requirements_of_one_sort_test;
#[path = "include/wi_prva2_pre_existing_defects_test.rs"]
mod wi_prva2_pre_existing_defects_test;
#[path = "include/dotted_nullary_op_call_test.rs"]
mod dotted_nullary_op_call_test;
#[path = "include/wi_tbz4t_dotted_member_one_term_test.rs"]
mod wi_tbz4t_dotted_member_one_term_test;

#[path = "include/nar1x_carrier_less_spec_op_test.rs"]
mod nar1x_carrier_less_spec_op_test;

#[path = "include/wi_073gh_applied_parameter_is_not_a_constructor_test.rs"]
mod wi_073gh_applied_parameter_is_not_a_constructor_test;

#[path = "include/wi_j38ve_written_bracket_fetch_test.rs"]
mod wi_j38ve_written_bracket_fetch_test;

#[path = "include/wi_b8esg_head_argument_names_nothing_test.rs"]
mod wi_b8esg_head_argument_names_nothing_test;
#[path = "include/wi_6rrva_law_names_nothing_test.rs"]
mod wi_6rrva_law_names_nothing_test;

#[path = "include/wi_8y5be_interpreter_stream_failure_test.rs"]
mod wi_8y5be_interpreter_stream_failure_test;
#[path = "include/wi_p9qbf_lazy_truncation_test.rs"]
mod wi_p9qbf_lazy_truncation_test;
#[path = "include/wi_0wt09_depth_is_nesting_test.rs"]
mod wi_0wt09_depth_is_nesting_test;
#[path = "include/wi_agr9s_linked_continuation_test.rs"]
mod wi_agr9s_linked_continuation_test;
#[path = "include/wi_96qkw_execute_options_test.rs"]
mod wi_96qkw_execute_options_test;

#[path = "include/wi_5mmgp_query_refutation_test.rs"]
mod wi_5mmgp_query_refutation_test;
#[path = "include/wi_xgrkz_higher_kinded_dispatch_test.rs"]
mod wi_xgrkz_higher_kinded_dispatch_test;
#[path = "include/wi_517y5_contract_as_written_test.rs"]
mod wi_517y5_contract_as_written_test;
#[path = "include/wi_mcwnf_carrier_neutral_builder_test.rs"]
mod wi_mcwnf_carrier_neutral_builder_test;
#[path = "include/wi_yr3n7_domain_check_test.rs"]
mod wi_yr3n7_domain_check_test;
#[path = "include/wi_5tk6b_bool_domain_test.rs"]
mod wi_5tk6b_bool_domain_test;
#[path = "include/wi_09e6m_fair_domain_test.rs"]
mod wi_09e6m_fair_domain_test;
#[path = "include/wi_sxz3g_clause_order_test.rs"]
mod wi_sxz3g_clause_order_test;

#[path = "include/wi_hrfr5_witness_attribution_test.rs"]
mod wi_hrfr5_witness_attribution_test;
#[path = "include/wi_gp8jc_defaulted_weave_test.rs"]
mod wi_gp8jc_defaulted_weave_test;

#[path = "include/wi_nr6fj_operation_requires_test.rs"]
mod wi_nr6fj_operation_requires_test;
#[path = "include/wi_nr6fj_defect_b_slot_over_default_test.rs"]
mod wi_nr6fj_defect_b_slot_over_default_test;

#[path = "include/wi_9kypa_parametric_key_noneq_test.rs"]
mod wi_9kypa_parametric_key_noneq_test;

#[path = "include/wi_hxgxf_type_value_derivation_test.rs"]
mod wi_hxgxf_type_value_derivation_test;

#[path = "include/wi_n31xx_type_value_read_rule_test.rs"]
mod wi_n31xx_type_value_read_rule_test;
#[path = "include/wi_sqzpq_type_pattern_test.rs"]
mod wi_sqzpq_type_pattern_test;
#[path = "include/wi_ym8hd_reify_type_pattern_test.rs"]
mod wi_ym8hd_reify_type_pattern_test;
#[path = "include/wi_gbh5f_operation_type_param_defaults_test.rs"]
mod wi_gbh5f_operation_type_param_defaults_test;
#[path = "include/wi_cx743_operation_value_param_defaults_test.rs"]
mod wi_cx743_operation_value_param_defaults_test;

#[path = "include/wi_xsvcs_op_requires_forward_test.rs"]
mod wi_xsvcs_op_requires_forward_test;
#[path = "include/wi_vnqtr_inline_param_forward_test.rs"]
mod wi_vnqtr_inline_param_forward_test;
#[path = "include/wi_vnqtr_inline_family_record_test.rs"]
mod wi_vnqtr_inline_family_record_test;
#[path = "include/wi_vnqtr_transitive_cover_test.rs"]
mod wi_vnqtr_transitive_cover_test;
#[path = "include/wi_vnqtr_unwritten_slot_forward_test.rs"]
mod wi_vnqtr_unwritten_slot_forward_test;
#[path = "include/wi_vnqtr_function_value_forward_test.rs"]
mod wi_vnqtr_function_value_forward_test;
#[path = "include/wi_vnqtr_member_pairing_test.rs"]
mod wi_vnqtr_member_pairing_test;
#[path = "include/wi_vnqtr_projection_paths_test.rs"]
mod wi_vnqtr_projection_paths_test;
#[path = "include/wi_vnqtr_simp_type_param_read_test.rs"]
mod wi_vnqtr_simp_type_param_read_test;

#[path = "include/wi_r10kc_spec_default_body_dictionary_test.rs"]
mod wi_r10kc_spec_default_body_dictionary_test;

#[path = "include/wi_159s9_op_scoped_entry_test.rs"]
mod wi_159s9_op_scoped_entry_test;

#[path = "include/wi_ee0ep_param_dictionary_test.rs"]
mod wi_ee0ep_param_dictionary_test;

#[path = "include/wi_6b67s_receiver_bound_requirement_test.rs"]
mod wi_6b67s_receiver_bound_requirement_test;

#[path = "include/wi_tx0g6_selection_validation_test.rs"]
mod wi_tx0g6_selection_validation_test;

#[path = "include/wi_wn9p8_forward_soundness_test.rs"]
mod wi_wn9p8_forward_soundness_test;

#[path = "include/wi_brt4y_host_implemented_test.rs"]
mod wi_brt4y_host_implemented_test;
#[path = "include/wi_6wvjb_one_arity_per_name_test.rs"]
mod wi_6wvjb_one_arity_per_name_test;
#[path = "include/wi_jbhqc_plain_import_of_a_predicate_test.rs"]
mod wi_jbhqc_plain_import_of_a_predicate_test;

#[path = "include/wi_gjvvw_import_reaches_no_parameter_test.rs"]
mod wi_gjvvw_import_reaches_no_parameter_test;
#[path = "include/wi_tgaad_operation_scope_is_its_own_test.rs"]
mod wi_tgaad_operation_scope_is_its_own_test;
#[path = "include/wi_9r5hn_reflect_set_test.rs"]
mod wi_9r5hn_reflect_set_test;

#[path = "include/wi_z1q8b_occurrence_bound_type_param_test.rs"]
mod wi_z1q8b_occurrence_bound_type_param_test;

#[path = "include/wi_n3w68_twin_divergence_test.rs"]
mod wi_n3w68_twin_divergence_test;
#[path = "include/wi_32xfq_found_divergences_test.rs"]
mod wi_32xfq_found_divergences_test;
#[path = "include/provision_record_written_by_hand_test.rs"]
mod provision_record_written_by_hand_test;
#[path = "include/wi_0h36m_malformed_default_mark_test.rs"]
mod wi_0h36m_malformed_default_mark_test;
#[path = "include/wi_0h36m_annotation_read_as_written_test.rs"]
mod wi_0h36m_annotation_read_as_written_test;

#[path = "include/wi_0h36m_annotated_alias_of_a_path_test.rs"]
mod wi_0h36m_annotated_alias_of_a_path_test;
#[path = "include/wi_0h36m_forwarded_row_of_a_conditioned_pair_test.rs"]
mod wi_0h36m_forwarded_row_of_a_conditioned_pair_test;
#[path = "include/wi_0h36m_binding_key_naming_no_operation_test.rs"]
mod wi_0h36m_binding_key_naming_no_operation_test;
#[path = "include/wi_0h36m_unresolved_type_under_a_splice_test.rs"]
mod wi_0h36m_unresolved_type_under_a_splice_test;
#[path = "include/wi_0h36m_loader_record_written_by_a_program_test.rs"]
mod wi_0h36m_loader_record_written_by_a_program_test;
#[path = "include/wi_qw0dk_compound_form_in_clause_test.rs"]
mod wi_qw0dk_compound_form_in_clause_test;
#[path = "include/wi_zbwmc_provision_narrowing_test.rs"]
mod wi_zbwmc_provision_narrowing_test;
#[path = "include/wi_snjpr_alias_in_a_name_test.rs"]
mod wi_snjpr_alias_in_a_name_test;

#[path = "include/wi_r97nk_public_alias_of_internal_test.rs"]
mod wi_r97nk_public_alias_of_internal_test;
#[path = "include/wi_f8pyz_spec_clause_alias_test.rs"]
mod wi_f8pyz_spec_clause_alias_test;
#[path = "include/wi_p5g39_provision_assumptions_test.rs"]
mod wi_p5g39_provision_assumptions_test;
#[path = "include/wi_4zzkz_spec_half_refusal_test.rs"]
mod wi_4zzkz_spec_half_refusal_test;
#[path = "include/wi_f3fyj_value_in_type_binding_test.rs"]
mod wi_f3fyj_value_in_type_binding_test;
#[path = "include/wi_wbhtm_value_in_type_call_test.rs"]
mod wi_wbhtm_value_in_type_call_test;
#[path = "include/wi_6nmgq_lambda_requirement_passing_test.rs"]
mod wi_6nmgq_lambda_requirement_passing_test;
#[path = "include/wi_9wxk2_value_name_in_binding_test.rs"]
mod wi_9wxk2_value_name_in_binding_test;
#[path = "include/wi_tk8x4_carrier_grounding_value_in_type_test.rs"]
mod wi_tk8x4_carrier_grounding_value_in_type_test;
#[path = "include/wi_020th_two_hop_chain_test.rs"]
mod wi_020th_two_hop_chain_test;
#[path = "include/wi_7xnsk_open_slot_spec_param_test.rs"]
mod wi_7xnsk_open_slot_spec_param_test;
#[path = "include/wi_jn09w_holder_gate_test.rs"]
mod wi_jn09w_holder_gate_test;
#[path = "include/wi_2kv4y_unfixed_carrier_test.rs"]
mod wi_2kv4y_unfixed_carrier_test;
#[path = "include/wi_sgxyh_unfixed_slot_test.rs"]
mod wi_sgxyh_unfixed_slot_test;
#[path = "include/wi_aaqt5_type_application_head_test.rs"]
mod wi_aaqt5_type_application_head_test;
#[path = "include/wi_9snr2_contract_clause_positional_test.rs"]
mod wi_9snr2_contract_clause_positional_test;
#[path = "include/wi_0rp29_nested_projection_value_in_type_test.rs"]
mod wi_0rp29_nested_projection_value_in_type_test;
#[path = "include/wi_0rp29_call_binding_test.rs"]
mod wi_0rp29_call_binding_test;
#[path = "include/wi_mhrn1_mixed_call_readers_test.rs"]
mod wi_mhrn1_mixed_call_readers_test;
#[path = "include/wi_0rp29_member_rule_test.rs"]
mod wi_0rp29_member_rule_test;
#[path = "include/wi_05zqe_uncovered_spec_call_test.rs"]
mod wi_05zqe_uncovered_spec_call_test;
#[path = "include/wi_80zv8_self_test.rs"]
mod wi_80zv8_self_test;
#[path = "include/wi_80zv8_written_carrier_test.rs"]
mod wi_80zv8_written_carrier_test;
#[path = "include/wi_80zv8_sibling_call_test.rs"]
mod wi_80zv8_sibling_call_test;
#[path = "include/wi_80zv8_unfixed_parameter_test.rs"]
mod wi_80zv8_unfixed_parameter_test;
#[path = "include/wi_80zv8_written_receivers_test.rs"]
mod wi_80zv8_written_receivers_test;

#[path = "include/wi_80zv8_bare_own_sort_test.rs"]
mod wi_80zv8_bare_own_sort_test;

#[path = "include/wi_80zv8_written_wildcard_test.rs"]
mod wi_80zv8_written_wildcard_test;
#[path = "include/wi_80zv8_named_open_slot_test.rs"]
mod wi_80zv8_named_open_slot_test;
#[path = "include/wi_80zv8_sort_param_join_test.rs"]
mod wi_80zv8_sort_param_join_test;
#[path = "include/wi_80zv8_tie_removed_test.rs"]
mod wi_80zv8_tie_removed_test;
#[path = "include/wi_89j6k_every_call_passes_what_its_callee_reads_test.rs"]
mod wi_89j6k_every_call_passes_what_its_callee_reads_test;
#[path = "include/wi_89wzr_written_type_in_body_test.rs"]
mod wi_89wzr_written_type_in_body_test;
#[path = "include/wi_0rp29_review9_regressions_test.rs"]
mod wi_0rp29_review9_regressions_test;
#[path = "include/wi_7fp1m_query_type_names_test.rs"]
mod wi_7fp1m_query_type_names_test;
#[path = "include/wi_ycpaj_bare_spec_sugar_call_requirement_test.rs"]
mod wi_ycpaj_bare_spec_sugar_call_requirement_test;
#[path = "include/wi_fs8m3_provides_at_alias_address_test.rs"]
mod wi_fs8m3_provides_at_alias_address_test;
#[path = "include/wi_nekr0_repeated_type_param_join_test.rs"]
mod wi_nekr0_repeated_type_param_join_test;
#[path = "include/wi_acg10_census_test.rs"]
mod wi_acg10_census_test;
#[path = "include/wi_k4jgc_evaluation_strategy_test.rs"]
mod wi_k4jgc_evaluation_strategy_test;
#[path = "include/wi_qa700_lattice_less_reaches_the_carrier_test.rs"]
mod wi_qa700_lattice_less_reaches_the_carrier_test;
#[path = "include/wi_cynpe_waiting_goals_test.rs"]
mod wi_cynpe_waiting_goals_test;
#[path = "include/wi_vm9q7_string_escape_test.rs"]
mod wi_vm9q7_string_escape_test;
#[path = "include/wi_hsg31_global_declaration_test.rs"]
mod wi_hsg31_global_declaration_test;
#[path = "include/wi753_native_rule_body_occurrence_test.rs"]
mod wi753_native_rule_body_occurrence_test;

#[path = "include/wi_kssa4_spec_typed_value_test.rs"]
mod wi_kssa4_spec_typed_value_test;
#[path = "include/wi_m8qwj_unrunnable_operation_test.rs"]
mod wi_m8qwj_unrunnable_operation_test;
#[path = "include/wi_ck7pp_interface_call_test.rs"]
mod wi_ck7pp_interface_call_test;
#[path = "include/wi_jrhz0_todo_hole_test.rs"]
mod wi_jrhz0_todo_hole_test;

#[path = "include/wi_xqgew_member_param_test.rs"]
mod wi_xqgew_member_param_test;

#[path = "include/wi_s7yf5_self_receiver_row_test.rs"]
mod wi_s7yf5_self_receiver_row_test;
#[path = "include/wi_gr5en_provider_at_depth_test.rs"]
mod wi_gr5en_provider_at_depth_test;
#[path = "include/wi_gr5en_left_out_parameter_test.rs"]
mod wi_gr5en_left_out_parameter_test;

#[path = "include/wi_41yye_enclosing_place_type_test.rs"]
mod wi_41yye_enclosing_place_type_test;

#[path = "include/wi_728rw_dotted_spec_member_test.rs"]
mod wi_728rw_dotted_spec_member_test;

#[path = "include/wi_p962x_member_requirement_test.rs"]
mod wi_p962x_member_requirement_test;

#[path = "include/wi_gvgsq_instance_member_test.rs"]
mod wi_gvgsq_instance_member_test;

#[path = "include/wi_df0ts_default_instance_test.rs"]
mod wi_df0ts_default_instance_test;

#[path = "include/wi_8dxvk_rule_requirements_test.rs"]
mod wi_8dxvk_rule_requirements_test;

#[path = "include/wi_8dxvk_provider_representation_test.rs"]
mod wi_8dxvk_provider_representation_test;

#[path = "include/wi_szkv7_two_step_load_test.rs"]
mod wi_szkv7_two_step_load_test;

#[path = "include/wi_szkv7_clause_frontier_test.rs"]
mod wi_szkv7_clause_frontier_test;

#[path = "include/wi_szkv7_later_equality_test.rs"]
mod wi_szkv7_later_equality_test;
#[path = "include/wi_q1we9_witness_member_fit_test.rs"]
mod wi_q1we9_witness_member_fit_test;
#[path = "include/wi_dhb0c_witness_own_equality_test.rs"]
mod wi_dhb0c_witness_own_equality_test;
#[path = "include/wi_8f38f_witness_at_a_mentioned_type_var_test.rs"]
mod wi_8f38f_witness_at_a_mentioned_type_var_test;
#[path = "include/wi_qg6zr_witness_at_the_application_test.rs"]
mod wi_qg6zr_witness_at_the_application_test;
#[path = "include/wi_s4xd6_rule_body_carrier_application_test.rs"]
mod wi_s4xd6_rule_body_carrier_application_test;

#[path = "include/wi_rah0z_one_recipe_test.rs"]
mod wi_rah0z_one_recipe_test;
#[path = "include/wi_qaa6s_a_witness_takes_the_whole_equality_test.rs"]
mod wi_qaa6s_a_witness_takes_the_whole_equality_test;
#[path = "include/wi_jy1xe_negated_quantifier_test.rs"]
mod wi_jy1xe_negated_quantifier_test;
#[path = "include/wi_tv0pa_eq_gives_partial_eq_test.rs"]
mod wi_tv0pa_eq_gives_partial_eq_test;

#[path = "include/wi_dbr8v_witnessed_field_test.rs"]
mod wi_dbr8v_witnessed_field_test;
#[path = "include/wi_je2mt_provision_at_its_carrier_test.rs"]
mod wi_je2mt_provision_at_its_carrier_test;
#[path = "include/wi_cxr5b_provision_carrier_test.rs"]
mod wi_cxr5b_provision_carrier_test;
#[path = "include/wi_cxr5b_call_fixes_test.rs"]
mod wi_cxr5b_call_fixes_test;
#[path = "include/wi_cxr5b_one_provider_test.rs"]
mod wi_cxr5b_one_provider_test;
#[path = "include/wi_cxr5b_hk_witness_test.rs"]
mod wi_cxr5b_hk_witness_test;
#[path = "include/wi_cxr5b_bound_receiver_test.rs"]
mod wi_cxr5b_bound_receiver_test;
#[path = "include/wi_cxr5b_self_rep_no_provision_test.rs"]
mod wi_cxr5b_self_rep_no_provision_test;
#[path = "include/wi_cxr5b_taken_type_vars_test.rs"]
mod wi_cxr5b_taken_type_vars_test;
#[path = "include/wi_cxr5b_concrete_bracket_test.rs"]
mod wi_cxr5b_concrete_bracket_test;
#[path = "include/wi_cxr5b_witness_backing_test.rs"]
mod wi_cxr5b_witness_backing_test;
#[path = "include/wi_cxr5b_order_swap_test.rs"]
mod wi_cxr5b_order_swap_test;
#[path = "include/wi_cxr5b_dictionary_application_test.rs"]
mod wi_cxr5b_dictionary_application_test;
#[path = "include/wi_p0r3n_dictionary_holds_its_operations_test.rs"]
mod wi_p0r3n_dictionary_holds_its_operations_test;
#[path = "include/wi_70tbj_no_short_name_table_test.rs"]
mod wi_70tbj_no_short_name_table_test;
#[path = "include/wi_cxr5b_own_two_applications_test.rs"]
mod wi_cxr5b_own_two_applications_test;
#[path = "include/wi_cxr5b_guard_core_test.rs"]
mod wi_cxr5b_guard_core_test;
#[path = "include/wi_cxr5b_former_carrier_test.rs"]
mod wi_cxr5b_former_carrier_test;
#[path = "include/wi_cxr5b_x_readers_test.rs"]
mod wi_cxr5b_x_readers_test;

#[path = "include/wi_d0sd4_deep_clone_test.rs"]
mod wi_d0sd4_deep_clone_test;
#[path = "include/value_holding_type_readers_test.rs"]
mod value_holding_type_readers_test;
#[path = "include/wi_x3hw2_type_on_an_occurrence_test.rs"]
mod wi_x3hw2_type_on_an_occurrence_test;
#[path = "include/alias_written_name_test.rs"]
mod alias_written_name_test;
#[path = "include/declared_field_type_readers_test.rs"]
mod declared_field_type_readers_test;
#[path = "include/const_initializer_type_test.rs"]
mod const_initializer_type_test;
#[path = "include/rule_head_bound_test.rs"]
mod rule_head_bound_test;
#[path = "include/requirement_written_through_alias_test.rs"]
mod requirement_written_through_alias_test;
#[path = "include/provision_written_through_alias_test.rs"]
mod provision_written_through_alias_test;

#[path = "include/wi_4zrtg_sealed_library_test.rs"]
mod wi_4zrtg_sealed_library_test;
#[path = "include/wi_9bkz4_sealed_bodies_test.rs"]
mod wi_9bkz4_sealed_bodies_test;
#[path = "include/wi_an6cq_load_program_test.rs"]
mod wi_an6cq_load_program_test;
#[path = "include/wi_ank4x_provider_index_takes_rows_test.rs"]
mod wi_ank4x_provider_index_takes_rows_test;
#[path = "include/wi_a3nnd_checked_provisions_test.rs"]
mod wi_a3nnd_checked_provisions_test;
#[path = "include/wi_zvpxs_specialization_witness_index_test.rs"]
mod wi_zvpxs_specialization_witness_index_test;
#[path = "include/wi_s8cyd_record_names_test.rs"]
mod wi_s8cyd_record_names_test;
#[path = "include/wi_bvg8m_spec_laws_test.rs"]
mod wi_bvg8m_spec_laws_test;
#[path = "include/wi_zz7ph_requirement_chain_test.rs"]
mod wi_zz7ph_requirement_chain_test;
#[path = "include/wi_80259_pattern_typed_at_position_test.rs"]
mod wi_80259_pattern_typed_at_position_test;
#[path = "include/spec_op_requirement_at_member_test.rs"]
mod spec_op_requirement_at_member_test;
#[path = "include/op_fn_value_labelled_arrow_test.rs"]
mod op_fn_value_labelled_arrow_test;
#[path = "include/wi_jpsdh_call_site_bracket_test.rs"]
mod wi_jpsdh_call_site_bracket_test;
#[path = "include/wi_450ka_own_row_in_a_slot_row_test.rs"]
mod wi_450ka_own_row_in_a_slot_row_test;
#[path = "include/wi_1tjqh_callback_row_at_its_slot_test.rs"]
mod wi_1tjqh_callback_row_at_its_slot_test;
#[path = "include/wi_9hkjv_default_at_a_structural_carrier_test.rs"]
mod wi_9hkjv_default_at_a_structural_carrier_test;
#[path = "include/wi_6mpn2_label_beside_row_parameter_test.rs"]
mod wi_6mpn2_label_beside_row_parameter_test;
#[path = "include/wi_n2yek_field_row_own_parameter_test.rs"]
mod wi_n2yek_field_row_own_parameter_test;
#[path = "include/wi_n2yek_nested_field_row_test.rs"]
mod wi_n2yek_nested_field_row_test;
#[path = "include/wi_gfs6a_woven_call_waits_on_its_dictionary_test.rs"]
mod wi_gfs6a_woven_call_waits_on_its_dictionary_test;
#[path = "include/wi_qgvb1_requires_unwritten_slot_test.rs"]
mod wi_qgvb1_requires_unwritten_slot_test;
#[path = "include/wi_dnx0e_unwritten_slot_left_out_test.rs"]
mod wi_dnx0e_unwritten_slot_left_out_test;
#[path = "include/wi_jgw88_unwritten_row_is_its_projection_test.rs"]
mod wi_jgw88_unwritten_row_is_its_projection_test;
#[path = "include/wi_tr8cf_modifiable_target_test.rs"]
mod wi_tr8cf_modifiable_target_test;
#[path = "include/wi_p1pvt_field_path_existential_test.rs"]
mod wi_p1pvt_field_path_existential_test;
#[path = "include/wi_hqh9k_one_opening_of_a_field_path_test.rs"]
mod wi_hqh9k_one_opening_of_a_field_path_test;
#[path = "include/wi_gjw9z_spec_call_charges_the_callers_row_test.rs"]
mod wi_gjw9z_spec_call_charges_the_callers_row_test;
#[path = "include/error_row_relational_view_test.rs"]
mod error_row_relational_view_test;
#[path = "include/relation_citation_reads_every_clause_test.rs"]
mod relation_citation_reads_every_clause_test;
#[path = "include/unresolved_annotation_reported_once_test.rs"]
mod unresolved_annotation_reported_once_test;
#[path = "include/wi_76kzn_constraint_goal_reading_test.rs"]
mod wi_76kzn_constraint_goal_reading_test;
#[path = "include/wi_edpf6_arrow_records_its_binders_test.rs"]
mod wi_edpf6_arrow_records_its_binders_test;
#[path = "include/wi_dndzf_arrow_names_its_own_parameters_test.rs"]
mod wi_dndzf_arrow_names_its_own_parameters_test;
#[path = "include/wi_dndzf_arrow_parameter_projects_another_test.rs"]
mod wi_dndzf_arrow_parameter_projects_another_test;
#[path = "include/wi_rdns4_shared_row_tail_test.rs"]
mod wi_rdns4_shared_row_tail_test;
#[path = "include/wi_rdns4_nested_callback_row_test.rs"]
mod wi_rdns4_nested_callback_row_test;
#[path = "include/wi_5cdn5_raise_carries_its_type_test.rs"]
mod wi_5cdn5_raise_carries_its_type_test;
#[path = "include/wi_bdvyw_boundary_pattern_test.rs"]
mod wi_bdvyw_boundary_pattern_test;
#[path = "include/wi_dk83q_identical_substitution_test.rs"]
mod wi_dk83q_identical_substitution_test;
#[path = "include/wi_dey66_per_consumer_reductions_test.rs"]
mod wi_dey66_per_consumer_reductions_test;
#[path = "include/wi_2hx69_unfold_threads_dictionaries_test.rs"]
mod wi_2hx69_unfold_threads_dictionaries_test;
#[path = "include/wi_qpc89_empty_scope_resolution_memo_test.rs"]
mod wi_qpc89_empty_scope_resolution_memo_test;
#[path = "include/wi_dg57j_witness_only_requirement_test.rs"]
mod wi_dg57j_witness_only_requirement_test;
#[path = "include/wi_8k7w0_dot_call_type_args_test.rs"]
mod wi_8k7w0_dot_call_type_args_test;
#[path = "include/slot_closed_at_a_name_is_the_written_type_test.rs"]
mod slot_closed_at_a_name_is_the_written_type_test;
#[path = "include/error_row_admits_what_a_boundary_catches_test.rs"]
mod error_row_admits_what_a_boundary_catches_test;
#[path = "include/wi_9wvt7_user_layer_reify_test.rs"]
mod wi_9wvt7_user_layer_reify_test;
#[path = "include/wi_wgjfn_error_handler_type_value_test.rs"]
mod wi_wgjfn_error_handler_type_value_test;
#[path = "include/wi_809jn_memory_regions_test.rs"]
mod wi_809jn_memory_regions_test;
#[path = "include/wi_7ezs6_application_reads_parameters_at_arguments_test.rs"]
mod wi_7ezs6_application_reads_parameters_at_arguments_test;
#[path = "include/wi_627cm_guarded_row_test.rs"]
mod wi_627cm_guarded_row_test;
#[path = "include/wi_7b15v_applied_alias_test.rs"]
mod wi_7b15v_applied_alias_test;
#[path = "include/wi_50361_namespace_named_head_test.rs"]
mod wi_50361_namespace_named_head_test;
#[path = "include/wi_w2jp7_closure_through_a_head_test.rs"]
mod wi_w2jp7_closure_through_a_head_test;
#[path = "include/wi_bxmpk_goal_value_carried_test.rs"]
mod wi_bxmpk_goal_value_carried_test;
#[path = "include/wi_0jwyf_type_with_no_term_form_test.rs"]
mod wi_0jwyf_type_with_no_term_form_test;
#[path = "include/wi_y6qw2_function_value_from_a_rule_test.rs"]
mod wi_y6qw2_function_value_from_a_rule_test;
#[path = "include/wi_hh0ht_call_under_an_arrow_test.rs"]
mod wi_hh0ht_call_under_an_arrow_test;
#[path = "include/wi_hh0ht_equality_is_its_value_test.rs"]
mod wi_hh0ht_equality_is_its_value_test;
#[path = "include/wi_6q43w_nullary_operation_name_test.rs"]
mod wi_6q43w_nullary_operation_name_test;
#[path = "include/wi_4bxdw_dotted_operation_name_test.rs"]
mod wi_4bxdw_dotted_operation_name_test;
#[path = "include/wi_g37hs_refinement_reads_clause_test.rs"]
mod wi_g37hs_refinement_reads_clause_test;
#[path = "include/wi_c580v_type_argument_through_requires_test.rs"]
mod wi_c580v_type_argument_through_requires_test;
#[path = "include/wi_vqprp_unbound_variable_read_test.rs"]
mod wi_vqprp_unbound_variable_read_test;
#[path = "include/wi_4xxsd_fold_host_arg_value_test.rs"]
mod wi_4xxsd_fold_host_arg_value_test;
#[path = "include/wi_1zg70_host_fn_sees_vars_test.rs"]
mod wi_1zg70_host_fn_sees_vars_test;
#[path = "include/make_fn_rule_body_term_test.rs"]
mod make_fn_rule_body_term_test;
#[path = "include/wi_6hvxm_every_arrow_is_a_function_test.rs"]
mod wi_6hvxm_every_arrow_is_a_function_test;
#[path = "include/wi_34j8z_tuple_pattern_shape_test.rs"]
mod wi_34j8z_tuple_pattern_shape_test;
#[path = "include/wi_skwth_a_pinned_call_takes_the_overrides_labels_test.rs"]
mod wi_skwth_a_pinned_call_takes_the_overrides_labels_test;
#[path = "include/wi_c6gk8_known_type_call_test.rs"]
mod wi_c6gk8_known_type_call_test;
#[path = "include/wi_p07e8_struct_neq_test.rs"]
mod wi_p07e8_struct_neq_test;
#[path = "include/wi_mhf0b_binder_typed_through_callee_var_test.rs"]
mod wi_mhf0b_binder_typed_through_callee_var_test;
#[path = "include/wi_kq6dg_occurs_check_through_sigma_test.rs"]
mod wi_kq6dg_occurs_check_through_sigma_test;
#[path = "include/wi_ycz0j_carrier_names_inherited_member_test.rs"]
mod wi_ycz0j_carrier_names_inherited_member_test;
#[path = "include/wi_ffy4r_witness_pin_every_route_test.rs"]
mod wi_ffy4r_witness_pin_every_route_test;
#[path = "include/wi_fv92r_nested_alias_projection_test.rs"]
mod wi_fv92r_nested_alias_projection_test;
#[path = "include/wi_204t6_lambda_sibling_projection_test.rs"]
mod wi_204t6_lambda_sibling_projection_test;
#[path = "include/wi_xs9yd_one_annotation_both_ways_test.rs"]
mod wi_xs9yd_one_annotation_both_ways_test;
#[path = "include/wi_kbz4f_operation_value_reads_projection_test.rs"]
mod wi_kbz4f_operation_value_reads_projection_test;

#[path = "include/wi_pbsem_function_value_instance_at_call_test.rs"]
mod wi_pbsem_function_value_instance_at_call_test;

#[path = "include/wi_zpetz_one_dispatch_test.rs"]
mod wi_zpetz_one_dispatch_test;

#[path = "include/wi_cbrd2_equality_test.rs"]
mod wi_cbrd2_equality_test;
#[path = "include/wi_cbrd2_no_typed_caller_test.rs"]
mod wi_cbrd2_no_typed_caller_test;
#[path = "include/wi_cbrd2_static_operation_test.rs"]
mod wi_cbrd2_static_operation_test;
#[path = "include/wi_cbrd2_contract_comparison_test.rs"]
mod wi_cbrd2_contract_comparison_test;
#[path = "include/wi_cbrd2_in_body_proof_test.rs"]
mod wi_cbrd2_in_body_proof_test;
#[path = "include/wi_cbrd2_list_literal_goal_test.rs"]
mod wi_cbrd2_list_literal_goal_test;
#[path = "include/wi_cbrd2_typed_neq_test.rs"]
mod wi_cbrd2_typed_neq_test;
#[path = "include/wi_cbrd2_typed_condition_test.rs"]
mod wi_cbrd2_typed_condition_test;
#[path = "include/wi_cbrd2_written_provision_member_test.rs"]
mod wi_cbrd2_written_provision_member_test;
#[path = "include/wi_cbrd2_structural_unfold_test.rs"]
mod wi_cbrd2_structural_unfold_test;
#[path = "include/wi_cbrd2_effect_guard_comparison_test.rs"]
mod wi_cbrd2_effect_guard_comparison_test;
#[path = "include/wi_cbrd2_composed_rule_requirement_test.rs"]
mod wi_cbrd2_composed_rule_requirement_test;
#[path = "include/wi_cbrd2_call_site_comparison_test.rs"]
mod wi_cbrd2_call_site_comparison_test;
#[path = "include/wi_cbrd2_clause_written_eq_test.rs"]
mod wi_cbrd2_clause_written_eq_test;
#[path = "include/wi_cbrd2_contract_proof_comparison_test.rs"]
mod wi_cbrd2_contract_proof_comparison_test;
#[path = "include/wi_cbrd2_equality_law_test.rs"]
mod wi_cbrd2_equality_law_test;
#[path = "include/wi_cbrd2_sort_requirement_handed_on_test.rs"]
mod wi_cbrd2_sort_requirement_handed_on_test;
#[path = "include/wi_cbrd2_sort_requirement_call_read_test.rs"]
mod wi_cbrd2_sort_requirement_call_read_test;
#[path = "include/wi_cbrd2_guard_chain_read_test.rs"]
mod wi_cbrd2_guard_chain_read_test;
#[path = "include/wi_cbrd2_bracket_built_dictionary_test.rs"]
mod wi_cbrd2_bracket_built_dictionary_test;
#[path = "include/wi_cbrd2_sort_requirement_composed_test.rs"]
mod wi_cbrd2_sort_requirement_composed_test;
#[path = "include/wi_cbrd2_goal_passes_sort_requirement_test.rs"]
mod wi_cbrd2_goal_passes_sort_requirement_test;
#[path = "include/wi_cbrd2_written_witness_test.rs"]
mod wi_cbrd2_written_witness_test;
#[path = "include/wi_cbrd2_unnamed_requirement_tie_test.rs"]
mod wi_cbrd2_unnamed_requirement_tie_test;
#[path = "include/wi_cbrd2_constraint_typed_variable_test.rs"]
mod wi_cbrd2_constraint_typed_variable_test;
#[path = "include/wi_cbrd2_guard_instance_at_call_test.rs"]
mod wi_cbrd2_guard_instance_at_call_test;
#[path = "include/wi_cbrd2_stream_pairing_test.rs"]
mod wi_cbrd2_stream_pairing_test;
#[path = "include/wi_cbrd2_unrunnable_call_test.rs"]
mod wi_cbrd2_unrunnable_call_test;
#[path = "include/wi_cbrd2_form_in_a_query_test.rs"]
mod wi_cbrd2_form_in_a_query_test;
#[path = "include/wi_cbrd2_contract_member_goal_test.rs"]
mod wi_cbrd2_contract_member_goal_test;
#[path = "include/wi_cbrd2_bridge_slot_test.rs"]
mod wi_cbrd2_bridge_slot_test;
#[path = "include/wi_cbrd2_guard_argument_test.rs"]
mod wi_cbrd2_guard_argument_test;
#[path = "include/wi_cbrd2_proof_derives_no_dictionary_test.rs"]
mod wi_cbrd2_proof_derives_no_dictionary_test;
#[path = "include/wi_jwcnn_tuple_equality_test.rs"]
mod wi_jwcnn_tuple_equality_test;
#[path = "include/held_call_slot_said_test.rs"]
mod held_call_slot_said_test;
#[path = "include/wi_411a7_tuple_type_value_test.rs"]
mod wi_411a7_tuple_type_value_test;
#[path = "include/wi_hwd8a_tuple_domain_and_pattern_test.rs"]
mod wi_hwd8a_tuple_domain_and_pattern_test;
#[path = "include/tuple_written_provisions_test.rs"]
mod tuple_written_provisions_test;
#[path = "include/wi_cbrd2_constraint_typed_test.rs"]
mod wi_cbrd2_constraint_typed_test;
#[path = "include/wi_cbrd2_typed_execute_test.rs"]
mod wi_cbrd2_typed_execute_test;
#[path = "include/wi_cbrd2_typed_query_variable_test.rs"]
mod wi_cbrd2_typed_query_variable_test;
#[path = "include/wi_c6vn0_typed_query_variable_value_test.rs"]
mod wi_c6vn0_typed_query_variable_value_test;
#[path = "include/wi_vtkq4_query_goal_list_test.rs"]
mod wi_vtkq4_query_goal_list_test;
#[path = "include/wi_4kxpd_waiting_clause_test.rs"]
mod wi_4kxpd_waiting_clause_test;
#[path = "include/wi_fsnz5_reflect_form_identity_test.rs"]
mod wi_fsnz5_reflect_form_identity_test;
#[path = "include/positional_sort_goal_test.rs"]
mod positional_sort_goal_test;
#[path = "include/wi_5vm2g_bigint_zero_divisor_test.rs"]
mod wi_5vm2g_bigint_zero_divisor_test;
#[path = "include/wi_v0rpw_law_over_type_variable_test.rs"]
mod wi_v0rpw_law_over_type_variable_test;
#[path = "include/wi_22s8n_law_of_the_same_load_test.rs"]
mod wi_22s8n_law_of_the_same_load_test;
#[path = "include/wi_8j8ng_rules_before_bodies_test.rs"]
mod wi_8j8ng_rules_before_bodies_test;

#[path = "include/wi_yfd7f_unify_side_types_test.rs"]
mod wi_yfd7f_unify_side_types_test;
#[path = "include/wi_yfd7f_trusted_columns_test.rs"]
mod wi_yfd7f_trusted_columns_test;
#[path = "include/wi_zmt3f_computed_slot_connective_test.rs"]
mod wi_zmt3f_computed_slot_connective_test;
#[path = "include/wi_kdhqq_guard_reads_dropped_residual_test.rs"]
mod wi_kdhqq_guard_reads_dropped_residual_test;
#[path = "include/wi_q6wv3_quantifier_binder_selected_test.rs"]
mod wi_q6wv3_quantifier_binder_selected_test;
#[path = "include/wi_v69ps_provision_rule_members_test.rs"]
mod wi_v69ps_provision_rule_members_test;
#[path = "include/wi_v69ps_s3_domain_by_head_test.rs"]
mod wi_v69ps_s3_domain_by_head_test;
#[path = "include/wi_v69ps_s3b_check_member_test.rs"]
mod wi_v69ps_s3b_check_member_test;
#[path = "include/wi_v69ps_s3b2_written_type_test_test.rs"]
mod wi_v69ps_s3b2_written_type_test_test;
#[path = "include/wi_v69ps_s3b3_typechecked_arguments_test.rs"]
mod wi_v69ps_s3b3_typechecked_arguments_test;
#[path = "include/wi_v69ps_s3b5_check_only_test.rs"]
mod wi_v69ps_s3b5_check_only_test;
#[path = "include/wi_v69ps_s3b4_check_in_front_test.rs"]
mod wi_v69ps_s3b4_check_in_front_test;
#[path = "include/wi_v69ps_s3b6a_function_values_test.rs"]
mod wi_v69ps_s3b6a_function_values_test;
#[path = "include/wi_v69ps_s3b6b_whole_type_test_test.rs"]
mod wi_v69ps_s3b6b_whole_type_test_test;
#[path = "include/wi_v69ps_s3b6p_implicit_domain_test.rs"]
mod wi_v69ps_s3b6p_implicit_domain_test;
#[path = "include/wi_v69ps_s3b6pp_check_at_load_test.rs"]
mod wi_v69ps_s3b6pp_check_at_load_test;
#[path = "include/wi_v69ps_s3b_type_value_made_from_the_type_test.rs"]
mod wi_v69ps_s3b_type_value_made_from_the_type_test;
#[path = "include/wi_v69ps_s3b_type_not_known_test.rs"]
mod wi_v69ps_s3b_type_not_known_test;
#[path = "include/wi_v69ps_s3b_one_domain_per_sort_test.rs"]
mod wi_v69ps_s3b_one_domain_per_sort_test;
#[path = "include/wi_v69ps_s3b_old_domain_spellings_test.rs"]
mod wi_v69ps_s3b_old_domain_spellings_test;
#[path = "include/wi_v69ps_s3b_line_rule_members_test.rs"]
mod wi_v69ps_s3b_line_rule_members_test;
#[path = "include/wi_v69ps_s3b_member_domain_test.rs"]
mod wi_v69ps_s3b_member_domain_test;
#[path = "include/wi_v69ps_s3b_clause_params_test.rs"]
mod wi_v69ps_s3b_clause_params_test;
#[path = "include/wi_v69ps_s3b_no_fillable_test.rs"]
mod wi_v69ps_s3b_no_fillable_test;
#[path = "include/wi_v69ps_s3b6pp_provider_chains_test.rs"]
mod wi_v69ps_s3b6pp_provider_chains_test;
#[path = "include/wi_v69ps_s3b6pp_typer_only_test.rs"]
mod wi_v69ps_s3b6pp_typer_only_test;
#[path = "include/wi_v69ps_s3b6c_function_keys_test.rs"]
mod wi_v69ps_s3b6c_function_keys_test;
#[path = "include/wi_v69ps_s4_primitive_domains_test.rs"]
mod wi_v69ps_s4_primitive_domains_test;
#[path = "include/wi_v69ps_s4_goal_over_parameter_test.rs"]
mod wi_v69ps_s4_goal_over_parameter_test;
#[path = "include/wi_v69ps_s4_one_table_test.rs"]
mod wi_v69ps_s4_one_table_test;
#[path = "include/wi_v69ps_s4_step6_every_fill_alike_test.rs"]
mod wi_v69ps_s4_step6_every_fill_alike_test;
#[path = "include/wi_v69ps_s4_step6_no_table_test.rs"]
mod wi_v69ps_s4_step6_no_table_test;
#[path = "include/wi_v69ps_s4_layout_cache_test.rs"]
mod wi_v69ps_s4_layout_cache_test;
#[path = "include/wi_v69ps_s4_step6d_typing_test.rs"]
mod wi_v69ps_s4_step6d_typing_test;
#[path = "include/wi_v69ps_s4_sort_level_requirement_test.rs"]
mod wi_v69ps_s4_sort_level_requirement_test;
#[path = "include/wi_v69ps_s5_three_refusals_test.rs"]
mod wi_v69ps_s5_three_refusals_test;
#[path = "include/rule_is_operation_class_test.rs"]
mod rule_is_operation_class_test;
#[path = "include/wi_dapcn_s35c_law_matched_one_way_test.rs"]
mod wi_dapcn_s35c_law_matched_one_way_test;
#[path = "include/wi_dapcn_s35c_query_typed_as_clause_test.rs"]
mod wi_dapcn_s35c_query_typed_as_clause_test;
#[path = "include/wi_k5kq9_effect_ctor_test.rs"]
mod wi_k5kq9_effect_ctor_test;
#[path = "include/wi_ghr23_row_in_type_binding_test.rs"]
mod wi_ghr23_row_in_type_binding_test;
#[path = "include/wi_aezr4_choice_at_receiver_test.rs"]
mod wi_aezr4_choice_at_receiver_test;
#[path = "include/wi_7g384_rigid_goal_test.rs"]
mod wi_7g384_rigid_goal_test;
#[path = "include/wi_ms797_dictionary_application_readers_test.rs"]
mod wi_ms797_dictionary_application_readers_test;
#[path = "include/wi_6gmcn_written_order_test.rs"]
mod wi_6gmcn_written_order_test;
#[path = "include/wi_zjndg_dictionary_ops_labels_test.rs"]
mod wi_zjndg_dictionary_ops_labels_test;
#[path = "include/wi_zjndg_body_typed_again_test.rs"]
mod wi_zjndg_body_typed_again_test;
#[path = "include/wi_zjndg_default_body_own_instance_test.rs"]
mod wi_zjndg_default_body_own_instance_test;
#[path = "include/wi_jv9j6_function_value_in_a_construction_test.rs"]
mod wi_jv9j6_function_value_in_a_construction_test;
#[path = "include/wi_c0gk0_two_sorts_of_a_domain_test.rs"]
mod wi_c0gk0_two_sorts_of_a_domain_test;
#[path = "include/wi_c0gk0_every_type_has_a_fill_test.rs"]
mod wi_c0gk0_every_type_has_a_fill_test;
#[path = "include/wi_c0gk0_no_test_without_sort_domain_test.rs"]
mod wi_c0gk0_no_test_without_sort_domain_test;
#[path = "include/wi_c0gk0_requirement_on_a_sort_test.rs"]
mod wi_c0gk0_requirement_on_a_sort_test;
#[path = "include/wi_c0gk0_argument_left_out_test.rs"]
mod wi_c0gk0_argument_left_out_test;
#[path = "include/wi_c0gk0_parameter_left_out_test.rs"]
mod wi_c0gk0_parameter_left_out_test;
#[path = "include/wi_0h77h_some_coercion_by_type_test.rs"]
mod wi_0h77h_some_coercion_by_type_test;
#[path = "include/wi_krbx3_check_lists_open_parts_test.rs"]
mod wi_krbx3_check_lists_open_parts_test;
#[path = "include/wi_krbx3_check_runs_first_test.rs"]
mod wi_krbx3_check_runs_first_test;
#[path = "include/wi_krbx3_declared_rule_call_test.rs"]
mod wi_krbx3_declared_rule_call_test;
#[path = "include/wi_krbx3_fill_at_a_parameter_test.rs"]
mod wi_krbx3_fill_at_a_parameter_test;
#[path = "include/wi_krbx3_narrow_test.rs"]
mod wi_krbx3_narrow_test;
#[path = "include/wi_krbx3_rule_of_a_block_test.rs"]
mod wi_krbx3_rule_of_a_block_test;
#[path = "include/wi_krbx3_rule_of_an_entity_test.rs"]
mod wi_krbx3_rule_of_an_entity_test;
#[path = "include/wi_krbx3_same_variable_twice_test.rs"]
mod wi_krbx3_same_variable_twice_test;
#[path = "include/wi_krbx3_unproven_value_refused_test.rs"]
mod wi_krbx3_unproven_value_refused_test;
#[path = "include/wi_krbx3_written_values_test.rs"]
mod wi_krbx3_written_values_test;
#[path = "include/wi_krbx3_value_from_a_side_test.rs"]
mod wi_krbx3_value_from_a_side_test;
#[path = "include/wi_krbx3_values_from_the_caller_test.rs"]
mod wi_krbx3_values_from_the_caller_test;
#[path = "include/wi_krbx3_choice_at_load_test.rs"]
mod wi_krbx3_choice_at_load_test;
#[path = "include/wi_mp9c8_dot_on_untyped_variable_test.rs"]
mod wi_mp9c8_dot_on_untyped_variable_test;
