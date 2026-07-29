// Lean compiler output
// Module: PhaseRetrieval._09_ProbTrans
// Imports: public import Init public meta import Init public import PhaseRetrieval._00_Core public import Mathlib.MeasureTheory.Measure.OpenPos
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
lean_object* lp_mathlib___private_Mathlib_Data_Real_Basic_0__Real_mul(lean_object*, lean_object*);
lean_object* l_instSMulOfMul___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Complex_mulAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* lp_mathlib_Complex_instAddCommMonoid;
lean_object* lp_mathlib_Finset_sum___redArg(lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_mathlib___private_Mathlib_Data_Real_Basic_0__Real_mul, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__0_value;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSMulOfMul___redArg___lam__0, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__0_value)} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__1 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0(lean_object* v_00_u03a6_4_, lean_object* v_i_5_, lean_object* v_G_6_, lean_object* v_k_7_, lean_object* v_j_8_){
_start:
{
lean_object* v___x_9_; lean_object* v_re_10_; lean_object* v_im_11_; lean_object* v___f_12_; lean_object* v___x_13_; lean_object* v___f_14_; lean_object* v___x_15_; 
lean_inc(v_j_8_);
v___x_9_ = lean_apply_2(v_00_u03a6_4_, v_i_5_, v_j_8_);
v_re_10_ = lean_ctor_get(v___x_9_, 0);
lean_inc(v_re_10_);
v_im_11_ = lean_ctor_get(v___x_9_, 1);
lean_inc(v_im_11_);
lean_dec_ref(v___x_9_);
v___f_12_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_12_, 0, v_im_11_);
v___x_13_ = lean_apply_2(v_G_6_, v_j_8_, v_k_7_);
v___f_14_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0___closed__1));
v___x_15_ = lp_mathlib_Complex_mulAux___redArg(v___f_14_, v_re_10_, v___f_12_, v___x_13_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg(lean_object* v_inst_16_, lean_object* v_00_u03a6_17_, lean_object* v_G_18_, lean_object* v_i_19_, lean_object* v_k_20_){
_start:
{
lean_object* v___f_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v_re_24_; lean_object* v_im_25_; lean_object* v___x_27_; uint8_t v_isShared_28_; uint8_t v_isSharedCheck_33_; 
v___f_21_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg___lam__0), 5, 4);
lean_closure_set(v___f_21_, 0, v_00_u03a6_17_);
lean_closure_set(v___f_21_, 1, v_i_19_);
lean_closure_set(v___f_21_, 2, v_G_18_);
lean_closure_set(v___f_21_, 3, v_k_20_);
v___x_22_ = lp_mathlib_Complex_instAddCommMonoid;
v___x_23_ = lp_mathlib_Finset_sum___redArg(v___x_22_, v_inst_16_, v___f_21_);
v_re_24_ = lean_ctor_get(v___x_23_, 0);
v_im_25_ = lean_ctor_get(v___x_23_, 1);
v_isSharedCheck_33_ = !lean_is_exclusive(v___x_23_);
if (v_isSharedCheck_33_ == 0)
{
v___x_27_ = v___x_23_;
v_isShared_28_ = v_isSharedCheck_33_;
goto v_resetjp_26_;
}
else
{
lean_inc(v_im_25_);
lean_inc(v_re_24_);
lean_dec(v___x_23_);
v___x_27_ = lean_box(0);
v_isShared_28_ = v_isSharedCheck_33_;
goto v_resetjp_26_;
}
v_resetjp_26_:
{
lean_object* v___f_29_; lean_object* v___x_31_; 
v___f_29_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_29_, 0, v_im_25_);
if (v_isShared_28_ == 0)
{
lean_ctor_set(v___x_27_, 1, v___f_29_);
v___x_31_ = v___x_27_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v_re_24_);
lean_ctor_set(v_reuseFailAlloc_32_, 1, v___f_29_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_frameRightMul(lean_object* v_00_u03b9_34_, lean_object* v_00_u03ba_35_, lean_object* v_inst_36_, lean_object* v_00_u03a6_37_, lean_object* v_G_38_, lean_object* v_i_39_, lean_object* v_k_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lp_PhaseRetrieval_PhaseRetrieval_frameRightMul___redArg(v_inst_36_, v_00_u03a6_37_, v_G_38_, v_i_39_, v_k_40_);
return v___x_41_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__00__Core(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_MeasureTheory_Measure_OpenPos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__09__ProbTrans(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_PhaseRetrieval_PhaseRetrieval_00__00__Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_MeasureTheory_Measure_OpenPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
