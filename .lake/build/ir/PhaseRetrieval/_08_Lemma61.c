// Lean compiler output
// Module: PhaseRetrieval._08_Lemma61
// Imports: public import Init public meta import Init public import PhaseRetrieval._07_Proposition53 public import Mathlib.Analysis.Calculus.ImplicitContDiff public import Mathlib.Analysis.Matrix.Normed
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix___redArg(lean_object* v_A_1_, lean_object* v_i_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; lean_object* v_re_5_; lean_object* v_im_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_14_; 
v___x_4_ = lean_apply_2(v_A_1_, v_i_2_, v_a_3_);
v_re_5_ = lean_ctor_get(v___x_4_, 0);
v_im_6_ = lean_ctor_get(v___x_4_, 1);
v_isSharedCheck_14_ = !lean_is_exclusive(v___x_4_);
if (v_isSharedCheck_14_ == 0)
{
v___x_8_ = v___x_4_;
v_isShared_9_ = v_isSharedCheck_14_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_im_6_);
lean_inc(v_re_5_);
lean_dec(v___x_4_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_14_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v___f_10_; lean_object* v___x_12_; 
v___f_10_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_10_, 0, v_im_6_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 1, v___f_10_);
v___x_12_ = v___x_8_;
goto v_reusejp_11_;
}
else
{
lean_object* v_reuseFailAlloc_13_; 
v_reuseFailAlloc_13_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_13_, 0, v_re_5_);
lean_ctor_set(v_reuseFailAlloc_13_, 1, v___f_10_);
v___x_12_ = v_reuseFailAlloc_13_;
goto v_reusejp_11_;
}
v_reusejp_11_:
{
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix(lean_object* v_00_u03ba_15_, lean_object* v_inst_16_, lean_object* v_inst_17_, lean_object* v_A_18_, lean_object* v_i_19_, lean_object* v_a_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix___redArg(v_A_18_, v_i_19_, v_a_20_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix___boxed(lean_object* v_00_u03ba_22_, lean_object* v_inst_23_, lean_object* v_inst_24_, lean_object* v_A_25_, lean_object* v_i_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = lp_PhaseRetrieval_PhaseRetrieval_lemma61SensingMatrix(v_00_u03ba_22_, v_inst_23_, v_inst_24_, v_A_25_, v_i_26_, v_a_27_);
lean_dec_ref(v_inst_24_);
lean_dec(v_inst_23_);
return v_res_28_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__07__Proposition53(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_ImplicitContDiff(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Matrix_Normed(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__08__Lemma61(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_PhaseRetrieval_PhaseRetrieval_00__07__Proposition53(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_ImplicitContDiff(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Matrix_Normed(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
