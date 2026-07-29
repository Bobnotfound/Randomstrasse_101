// Lean compiler output
// Module: PhaseRetrieval._03_NullCone
// Imports: public import Init public meta import Init public import PhaseRetrieval._02_Slice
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
lean_object* l_List_finRange(lean_object*);
extern lean_object* lp_mathlib_Complex_instAddCommMonoid;
lean_object* lp_mathlib_Multiset_disjSum___redArg(lean_object*, lean_object*);
lean_object* lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_(lean_object*, lean_object*);
lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Data_Real_Basic_0__Real_mul(lean_object*, lean_object*);
lean_object* l_instSMulOfMul___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Complex_mulAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Finset_sum___redArg(lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_mathlib___private_Mathlib_Data_Real_Basic_0__Real_mul, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__0_value;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSMulOfMul___redArg___lam__0, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__0_value)} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__1 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___closed__0;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0(lean_object* v_00_u03c6_4_, lean_object* v_i_5_, lean_object* v_j_6_){
_start:
{
lean_object* v___x_7_; lean_object* v_re_8_; lean_object* v_im_9_; lean_object* v___f_10_; lean_object* v___x_11_; lean_object* v___f_12_; lean_object* v___x_13_; lean_object* v_re_14_; lean_object* v_im_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
lean_inc_ref(v_00_u03c6_4_);
lean_inc_ref(v_i_5_);
v___x_7_ = lean_apply_1(v_00_u03c6_4_, v_i_5_);
v_re_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc(v_re_8_);
v_im_9_ = lean_ctor_get(v___x_7_, 1);
lean_inc(v_im_9_);
lean_dec_ref(v___x_7_);
v___f_10_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_10_, 0, v_im_9_);
lean_inc_ref(v_j_6_);
v___x_11_ = lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg(v_i_5_, v_j_6_);
v___f_12_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0___closed__1));
v___x_13_ = lp_mathlib_Complex_mulAux___redArg(v___f_12_, v_re_8_, v___f_10_, v___x_11_);
v_re_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_re_14_);
v_im_15_ = lean_ctor_get(v___x_13_, 1);
lean_inc(v_im_15_);
lean_dec_ref(v___x_13_);
v___x_16_ = lean_apply_1(v_00_u03c6_4_, v_j_6_);
v___x_17_ = lp_mathlib_Complex_mulAux___redArg(v___f_12_, v_re_14_, v_im_15_, v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__1(lean_object* v_00_u03c6_18_, lean_object* v___x_19_, lean_object* v___x_20_, lean_object* v_i_21_){
_start:
{
lean_object* v___f_22_; lean_object* v___x_23_; 
v___f_22_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__0), 3, 2);
lean_closure_set(v___f_22_, 0, v_00_u03c6_18_);
lean_closure_set(v___f_22_, 1, v_i_21_);
v___x_23_ = lp_mathlib_Finset_sum___redArg(v___x_19_, v___x_20_, v___f_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__1___boxed(lean_object* v_00_u03c6_24_, lean_object* v___x_25_, lean_object* v___x_26_, lean_object* v_i_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__1(v_00_u03c6_24_, v___x_25_, v___x_26_, v_i_27_);
lean_dec_ref(v___x_25_);
return v_res_28_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___closed__0(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = lean_unsigned_to_nat(2u);
v___x_30_ = l_List_finRange(v___x_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg(lean_object* v_inst_31_, lean_object* v_00_u03c6_32_){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___f_36_; lean_object* v___x_37_; 
v___x_33_ = lp_mathlib_Complex_instAddCommMonoid;
v___x_34_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___closed__0, &lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___closed__0_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___closed__0);
v___x_35_ = lp_mathlib_Multiset_disjSum___redArg(v___x_34_, v_inst_31_);
lean_inc(v___x_35_);
v___f_36_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_36_, 0, v_00_u03c6_32_);
lean_closure_set(v___f_36_, 1, v___x_33_);
lean_closure_set(v___f_36_, 2, v___x_35_);
v___x_37_ = lp_mathlib_Finset_sum___redArg(v___x_33_, v___x_35_, v___f_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic(lean_object* v_00_u03ba_38_, lean_object* v_inst_39_, lean_object* v_00_u03c6_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lp_PhaseRetrieval_PhaseRetrieval_nullConeQuadratic___redArg(v_inst_39_, v_00_u03c6_40_);
return v___x_41_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__02__Slice(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__03__NullCone(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_PhaseRetrieval_PhaseRetrieval_00__02__Slice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
