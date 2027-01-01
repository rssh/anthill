//! Single-binary integration test target — same pattern as
//! anthill-cpp-gen's tests/. Each `tests/integration/*.rs` file is a
//! module here, NOT a separate Cargo binary, so the slow Rust link
//! step happens once per run.

mod common;

mod assumptions_test;
mod eqg4f_obligation_result_var_test;
mod comm_delay_test;
mod cross_namespace_inline_test;
mod inductive_test;
mod lf1_real_spec_test;
mod lift_implication_test;
mod qfnra_field_access_test;
mod step_distance_test;
mod wi680_ite_lowering_test;
mod wi681_desired_position_test;
mod wi686_scalar_param_in_constructor_test;
mod wi687_match_headed_test;
mod wi772_bodied_entity_fact_test;
mod wi897_symbol_identity_test;
mod wi_zz7ph_law_lowering_test;
mod wi_cdhsq_lemma_premise_test;
mod wi_kf2sd_several_clauses_test;
mod wi_krbx3_written_fill_goal_test;
mod wi_1kf32_disjunction_test;
