// Lean compiler output
// Module: PhaseRetrieval._01_Lemma31
// Imports: public import Init public meta import Init public import Mathlib.Analysis.Matrix.PosDef public import Mathlib.Analysis.Calculus.FDeriv.Mul public import Mathlib.Analysis.Calculus.FDeriv.Pow public import Mathlib.LinearAlgebra.Matrix.SchurComplement public import Mathlib.LinearAlgebra.Complex.FiniteDimensional public import Mathlib.LinearAlgebra.Dimension.Constructions public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
lean_object* lp_mathlib_Complex_ofReal(lean_object*);
extern lean_object* lp_mathlib_Real_definition_00___x40_Mathlib_Data_Real_Basic_1279875089____hygCtx___hyg_8_;
lean_object* lp_mathlib_Equiv_refl(lean_object*);
extern lean_object* lp_mathlib_Real_definition_00___x40_Mathlib_Data_Real_Basic_1850581184____hygCtx___hyg_8_;
lean_object* l_Fin_cases___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_(lean_object*, lean_object*);
lean_object* lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_4214226450____hygCtx___hyg_8_(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_(lean_object*, lean_object*, lean_object*);
lean_object* l_List_finRange(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lp_mathlib_Multiset_map___redArg(lean_object*, lean_object*);
lean_object* l_List_foldrTR___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_fromBlocks___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_transpose(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__2 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__2_value;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__3 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__3_value;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__5;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__6;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__0_value;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__1 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__1_value;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__2 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__2_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_supportZero;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_supportOne;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__0_value;
static const lean_ctor_object lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__1 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__1_value;
static const lean_ctor_object lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__2 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__2_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___lam__0(lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0___redArg(lean_object*, lean_object*);
static lean_once_cell_t lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___closed__0;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___closed__0_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___lam__0(lean_object*);
static const lean_closure_object lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___closed__0 = (const lean_object*)&lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentFactor_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentFactor_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentQuadratic_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentQuadratic_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentCubic_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentCubic_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__0(lean_object* v___y_1_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__0___boxed(lean_object* v___y_2_){
_start:
{
lean_object* v_res_3_; 
v_res_3_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__0(v___y_2_);
lean_dec(v___y_2_);
return v_res_3_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__1(lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__1___boxed(lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__1(v___y_6_, v___y_7_);
lean_dec(v___y_7_);
lean_dec(v___y_6_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2(lean_object* v___x_9_, lean_object* v___f_10_, lean_object* v___y_11_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l_Fin_cases___redArg(v___x_9_, v___f_10_, v___y_11_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2___boxed(lean_object* v___x_13_, lean_object* v___f_14_, lean_object* v___y_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2(v___x_13_, v___f_14_, v___y_15_);
lean_dec(v___y_15_);
lean_dec_ref(v___x_13_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6(lean_object* v___f_17_, lean_object* v___f_18_, lean_object* v___y_19_, lean_object* v___y_20_){
_start:
{
lean_object* v___x_129__overap_21_; lean_object* v___x_22_; 
v___x_129__overap_21_ = l_Fin_cases___redArg(v___f_17_, v___f_18_, v___y_19_);
v___x_22_ = lean_apply_1(v___x_129__overap_21_, v___y_20_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6___boxed(lean_object* v___f_23_, lean_object* v___f_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6(v___f_23_, v___f_24_, v___y_25_, v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___f_23_);
return v_res_27_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lp_mathlib_Real_definition_00___x40_Mathlib_Data_Real_Basic_1279875089____hygCtx___hyg_8_;
v___x_29_ = lp_mathlib_Complex_ofReal(v___x_28_);
return v___x_29_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1(void){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = lp_mathlib_Equiv_refl(lean_box(0));
return v___x_30_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4(void){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = lp_mathlib_Real_definition_00___x40_Mathlib_Data_Real_Basic_1850581184____hygCtx___hyg_8_;
v___x_34_ = lp_mathlib_Complex_ofReal(v___x_33_);
return v___x_34_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__5(void){
_start:
{
lean_object* v___f_35_; lean_object* v___x_36_; lean_object* v___f_37_; 
v___f_35_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__2));
v___x_36_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
v___f_37_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2___boxed), 3, 2);
lean_closure_set(v___f_37_, 0, v___x_36_);
lean_closure_set(v___f_37_, 1, v___f_35_);
return v___f_37_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__6(void){
_start:
{
lean_object* v___f_38_; lean_object* v___x_39_; lean_object* v___f_40_; 
v___f_38_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__5, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__5_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__5);
v___x_39_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0);
v___f_40_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2___boxed), 3, 2);
lean_closure_set(v___f_40_, 0, v___x_39_);
lean_closure_set(v___f_40_, 1, v___f_38_);
return v___f_40_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentBase(lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v___x_43_; lean_object* v_re_44_; lean_object* v_im_45_; lean_object* v___x_46_; lean_object* v_toFun_47_; lean_object* v___f_48_; lean_object* v___f_49_; lean_object* v___x_50_; lean_object* v___f_51_; lean_object* v___f_52_; lean_object* v___f_53_; lean_object* v___x_54_; lean_object* v___f_55_; lean_object* v___f_56_; lean_object* v___f_57_; lean_object* v___f_58_; lean_object* v___x_59_; 
v___x_43_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0);
v_re_44_ = lean_ctor_get(v___x_43_, 0);
v_im_45_ = lean_ctor_get(v___x_43_, 1);
v___x_46_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1);
v_toFun_47_ = lean_ctor_get(v___x_46_, 0);
v___f_48_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__2));
v___f_49_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__3));
v___x_50_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
v___f_51_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__6, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__6_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__6);
lean_inc(v_re_44_);
v___f_52_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_52_, 0, v_re_44_);
lean_inc(v_im_45_);
v___f_53_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_53_, 0, v_im_45_);
v___x_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_54_, 0, v___f_52_);
lean_ctor_set(v___x_54_, 1, v___f_53_);
v___f_55_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2___boxed), 3, 2);
lean_closure_set(v___f_55_, 0, v___x_54_);
lean_closure_set(v___f_55_, 1, v___f_48_);
v___f_56_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__2___boxed), 3, 2);
lean_closure_set(v___f_56_, 0, v___x_50_);
lean_closure_set(v___f_56_, 1, v___f_55_);
v___f_57_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6___boxed), 4, 2);
lean_closure_set(v___f_57_, 0, v___f_56_);
lean_closure_set(v___f_57_, 1, v___f_49_);
v___f_58_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase___lam__6___boxed), 4, 2);
lean_closure_set(v___f_58_, 0, v___f_51_);
lean_closure_set(v___f_58_, 1, v___f_57_);
lean_inc(v_toFun_47_);
v___x_59_ = lean_apply_3(v_toFun_47_, v___f_58_, v_a_41_, v_a_42_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__0(lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__0___boxed(lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__0(v___y_63_, v___y_64_);
lean_dec(v___y_64_);
lean_dec(v___y_63_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__1(lean_object* v___y_66_, lean_object* v___y_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__1___boxed(lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__1(v___y_69_, v___y_70_);
lean_dec(v___y_70_);
lean_dec(v___y_69_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__2(lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__2___boxed(lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v_res_77_; 
v_res_77_ = lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___lam__2(v___y_75_, v___y_76_);
lean_dec(v___y_76_);
lean_dec(v___y_75_);
return v_res_77_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg(lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v___f_83_; lean_object* v___f_84_; lean_object* v___f_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___f_83_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__0));
v___f_84_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__1));
v___f_85_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg___closed__2));
v___x_86_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentBase), 2, 0);
v___x_87_ = lp_mathlib_Matrix_fromBlocks___redArg(v___x_86_, v___f_83_, v___f_84_, v___f_85_, v_a_81_, v_a_82_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080(lean_object* v_00_u03ba_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = lp_PhaseRetrieval_PhaseRetrieval_tangentQ_u2080___redArg(v_a_89_, v_a_90_);
return v___x_91_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_supportZero(void){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = lean_unsigned_to_nat(0u);
return v___x_92_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_supportOne(void){
_start:
{
lean_object* v___x_93_; 
v___x_93_ = lean_unsigned_to_nat(1u);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__0(lean_object* v___y_94_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__0___boxed(lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__0(v___y_95_);
lean_dec(v___y_95_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1(lean_object* v___x_97_, lean_object* v___f_98_, lean_object* v___y_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = l_Fin_cases___redArg(v___x_97_, v___f_98_, v___y_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1___boxed(lean_object* v___x_101_, lean_object* v___f_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1(v___x_101_, v___f_102_, v___y_103_);
lean_dec(v___y_103_);
lean_dec_ref(v___x_101_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg(lean_object* v_a_110_, lean_object* v_i_111_){
_start:
{
lean_object* v___f_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___f_116_; lean_object* v___f_117_; lean_object* v___x_118_; 
v___f_112_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__0));
v___x_113_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__1));
v___x_114_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___closed__2));
v___x_115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_115_, 0, v_a_110_);
v___f_116_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_116_, 0, v___x_115_);
lean_closure_set(v___f_116_, 1, v___f_112_);
v___f_117_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_117_, 0, v___x_114_);
lean_closure_set(v___f_117_, 1, v___f_116_);
v___x_118_ = l_Fin_cases___redArg(v___x_113_, v___f_117_, v_i_111_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg___boxed(lean_object* v_a_119_, lean_object* v_i_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg(v_a_119_, v_i_120_);
lean_dec(v_i_120_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex(lean_object* v_00_u03ba_122_, lean_object* v_a_123_, lean_object* v_i_124_){
_start:
{
lean_object* v___x_125_; 
v___x_125_ = lp_PhaseRetrieval_PhaseRetrieval_minorIndex___redArg(v_a_123_, v_i_124_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_minorIndex___boxed(lean_object* v_00_u03ba_126_, lean_object* v_a_127_, lean_object* v_i_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = lp_PhaseRetrieval_PhaseRetrieval_minorIndex(v_00_u03ba_126_, v_a_127_, v_i_128_);
lean_dec(v_i_128_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(lean_object* v_re_130_, lean_object* v_im_131_, lean_object* v_z_132_){
_start:
{
lean_object* v_re_133_; lean_object* v_im_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_148_; 
v_re_133_ = lean_ctor_get(v_z_132_, 0);
v_im_134_ = lean_ctor_get(v_z_132_, 1);
v_isSharedCheck_148_ = !lean_is_exclusive(v_z_132_);
if (v_isSharedCheck_148_ == 0)
{
v___x_136_ = v_z_132_;
v_isShared_137_ = v_isSharedCheck_148_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_im_134_);
lean_inc(v_re_133_);
lean_dec(v_z_132_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_148_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___f_138_; lean_object* v___f_139_; lean_object* v___f_140_; lean_object* v___f_141_; lean_object* v___f_142_; lean_object* v___f_143_; lean_object* v___f_144_; lean_object* v___x_146_; 
lean_inc(v_re_133_);
lean_inc(v_re_130_);
v___f_138_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_4214226450____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_138_, 0, v_re_130_);
lean_closure_set(v___f_138_, 1, v_re_133_);
lean_inc(v_im_134_);
lean_inc(v_im_131_);
v___f_139_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_4214226450____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_139_, 0, v_im_131_);
lean_closure_set(v___f_139_, 1, v_im_134_);
v___f_140_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_140_, 0, v___f_139_);
v___f_141_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_141_, 0, v___f_138_);
lean_closure_set(v___f_141_, 1, v___f_140_);
v___f_142_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_4214226450____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_142_, 0, v_re_130_);
lean_closure_set(v___f_142_, 1, v_im_134_);
v___f_143_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_4214226450____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_143_, 0, v_im_131_);
lean_closure_set(v___f_143_, 1, v_re_133_);
v___f_144_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_144_, 0, v___f_142_);
lean_closure_set(v___f_144_, 1, v___f_143_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v___f_144_);
lean_ctor_set(v___x_136_, 0, v___f_141_);
v___x_146_ = v___x_136_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___f_141_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v___f_144_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCore(lean_object* v_P_149_, lean_object* v_t_150_, lean_object* v_a_151_, lean_object* v_a_152_){
_start:
{
lean_object* v___x_153_; lean_object* v_re_154_; lean_object* v_im_155_; lean_object* v___x_156_; lean_object* v_re_157_; lean_object* v_im_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v_re_161_; lean_object* v_im_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_171_; 
v___x_153_ = lp_mathlib_Complex_ofReal(v_t_150_);
v_re_154_ = lean_ctor_get(v___x_153_, 0);
lean_inc(v_re_154_);
v_im_155_ = lean_ctor_get(v___x_153_, 1);
lean_inc(v_im_155_);
lean_dec_ref(v___x_153_);
lean_inc(v_a_152_);
lean_inc(v_a_151_);
v___x_156_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase(v_a_151_, v_a_152_);
v_re_157_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_re_157_);
v_im_158_ = lean_ctor_get(v___x_156_, 1);
lean_inc(v_im_158_);
lean_dec_ref(v___x_156_);
v___x_159_ = lean_apply_2(v_P_149_, v_a_151_, v_a_152_);
v___x_160_ = lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(v_re_154_, v_im_155_, v___x_159_);
v_re_161_ = lean_ctor_get(v___x_160_, 0);
v_im_162_ = lean_ctor_get(v___x_160_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_160_);
if (v_isSharedCheck_171_ == 0)
{
v___x_164_ = v___x_160_;
v_isShared_165_ = v_isSharedCheck_171_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_im_162_);
lean_inc(v_re_161_);
lean_dec(v___x_160_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_171_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___f_166_; lean_object* v___f_167_; lean_object* v___x_169_; 
v___f_166_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_166_, 0, v_re_157_);
lean_closure_set(v___f_166_, 1, v_re_161_);
v___f_167_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_167_, 0, v_im_158_);
lean_closure_set(v___f_167_, 1, v_im_162_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 1, v___f_167_);
lean_ctor_set(v___x_164_, 0, v___f_166_);
v___x_169_ = v___x_164_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___f_166_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v___f_167_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg___lam__0(lean_object* v_a_172_, lean_object* v_j_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase(v_j_173_, v_a_172_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg___lam__1(lean_object* v_B_175_, lean_object* v_a_176_, lean_object* v_j_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = lean_apply_2(v_B_175_, v_a_176_, v_j_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___lam__0(lean_object* v_v_179_, lean_object* v_w_180_, lean_object* v_i_181_){
_start:
{
lean_object* v___x_182_; lean_object* v_re_183_; lean_object* v_im_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
lean_inc(v_i_181_);
v___x_182_ = lean_apply_1(v_v_179_, v_i_181_);
v_re_183_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_re_183_);
v_im_184_ = lean_ctor_get(v___x_182_, 1);
lean_inc(v_im_184_);
lean_dec_ref(v___x_182_);
v___x_185_ = lean_apply_1(v_w_180_, v_i_181_);
v___x_186_ = lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(v_re_183_, v_im_184_, v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___lam__0(lean_object* v_x1_187_, lean_object* v_x2_188_){
_start:
{
lean_object* v_re_189_; lean_object* v_im_190_; lean_object* v_re_191_; lean_object* v_im_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_201_; 
v_re_189_ = lean_ctor_get(v_x1_187_, 0);
lean_inc(v_re_189_);
v_im_190_ = lean_ctor_get(v_x1_187_, 1);
lean_inc(v_im_190_);
lean_dec_ref(v_x1_187_);
v_re_191_ = lean_ctor_get(v_x2_188_, 0);
v_im_192_ = lean_ctor_get(v_x2_188_, 1);
v_isSharedCheck_201_ = !lean_is_exclusive(v_x2_188_);
if (v_isSharedCheck_201_ == 0)
{
v___x_194_ = v_x2_188_;
v_isShared_195_ = v_isSharedCheck_201_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_im_192_);
lean_inc(v_re_191_);
lean_dec(v_x2_188_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_201_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___f_196_; lean_object* v___f_197_; lean_object* v___x_199_; 
v___f_196_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_196_, 0, v_re_189_);
lean_closure_set(v___f_196_, 1, v_re_191_);
v___f_197_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_1138242547____hygCtx___hyg_8_), 3, 2);
lean_closure_set(v___f_197_, 0, v_im_190_);
lean_closure_set(v___f_197_, 1, v_im_192_);
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 1, v___f_197_);
lean_ctor_set(v___x_194_, 0, v___f_196_);
v___x_199_ = v___x_194_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___f_196_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v___f_197_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1(lean_object* v_s_203_){
_start:
{
lean_object* v___f_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___f_204_ = ((lean_object*)(lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1___closed__0));
v___x_205_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
v___x_206_ = l_List_foldrTR___redArg(v___f_204_, v___x_205_, v_s_203_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0___redArg(lean_object* v_s_207_, lean_object* v_f_208_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_209_ = lp_mathlib_Multiset_map___redArg(v_f_208_, v_s_207_);
v___x_210_ = lp_PhaseRetrieval_Multiset_sum___at___00Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0_spec__1(v___x_209_);
return v___x_210_;
}
}
static lean_object* _init_lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___closed__0(void){
_start:
{
lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_211_ = lean_unsigned_to_nat(2u);
v___x_212_ = l_List_finRange(v___x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(lean_object* v_v_213_, lean_object* v_w_214_){
_start:
{
lean_object* v___f_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___f_215_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___lam__0), 3, 2);
lean_closure_set(v___f_215_, 0, v_v_213_);
lean_closure_set(v___f_215_, 1, v_w_214_);
v___x_216_ = lean_obj_once(&lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___closed__0, &lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___closed__0_once, _init_lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0___closed__0);
v___x_217_ = lp_PhaseRetrieval_Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0___redArg(v___x_216_, v___f_215_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg(lean_object* v_B_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
lean_object* v___f_221_; lean_object* v___f_222_; lean_object* v___x_223_; 
v___f_221_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg___lam__0), 2, 1);
lean_closure_set(v___f_221_, 0, v_a_220_);
v___f_222_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg___lam__1), 3, 2);
lean_closure_set(v___f_222_, 0, v_B_218_);
lean_closure_set(v___f_222_, 1, v_a_219_);
v___x_223_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_222_, v___f_221_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentC(lean_object* v_00_u03ba_224_, lean_object* v_B_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg(v_B_225_, v_a_226_, v_a_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0(lean_object* v_00_u03b9_229_, lean_object* v_s_230_, lean_object* v_f_231_){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = lp_PhaseRetrieval_Finset_sum___at___00dotProduct___at___00PhaseRetrieval_tangentC_spec__0_spec__0___redArg(v_s_230_, v_f_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0___lam__0(lean_object* v_d_233_, lean_object* v_i_234_, lean_object* v_j_235_){
_start:
{
uint8_t v___x_236_; 
v___x_236_ = lean_nat_dec_eq(v_i_234_, v_j_235_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; 
lean_dec(v_i_234_);
lean_dec_ref(v_d_233_);
v___x_237_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_237_;
}
else
{
lean_object* v___x_238_; 
v___x_238_ = lean_apply_1(v_d_233_, v_i_234_);
return v___x_238_;
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0___lam__0___boxed(lean_object* v_d_239_, lean_object* v_i_240_, lean_object* v_j_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0___lam__0(v_d_239_, v_i_240_, v_j_241_);
lean_dec(v_j_241_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0(lean_object* v_d_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
lean_object* v___x_246_; lean_object* v_toFun_247_; lean_object* v___f_248_; lean_object* v___x_249_; 
v___x_246_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__1);
v_toFun_247_ = lean_ctor_get(v___x_246_, 0);
v___f_248_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0___lam__0___boxed), 3, 1);
lean_closure_set(v___f_248_, 0, v_d_243_);
lean_inc(v_toFun_247_);
v___x_249_ = lean_apply_3(v_toFun_247_, v___f_248_, v_a_244_, v_a_245_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___lam__0(lean_object* v_x_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__0);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___lam__0___boxed(lean_object* v_x_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___lam__0(v_x_252_);
lean_dec(v_x_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg(lean_object* v_B_255_, lean_object* v_t_256_, lean_object* v_x_257_, lean_object* v_x_258_){
_start:
{
if (lean_obj_tag(v_x_257_) == 0)
{
lean_object* v_val_259_; lean_object* v___f_260_; lean_object* v___x_261_; 
lean_dec(v_t_256_);
lean_dec_ref(v_B_255_);
v_val_259_ = lean_ctor_get(v_x_257_, 0);
lean_inc(v_val_259_);
lean_dec_ref_known(v_x_257_, 1);
v___f_260_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg___closed__0));
v___x_261_ = lp_PhaseRetrieval_Matrix_diagonal___at___00PhaseRetrieval_tangentFactor_spec__0(v___f_260_, v_val_259_, v_x_258_);
return v___x_261_;
}
else
{
lean_object* v_val_262_; lean_object* v___x_263_; lean_object* v_re_264_; lean_object* v_im_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v_val_262_ = lean_ctor_get(v_x_257_, 0);
lean_inc(v_val_262_);
lean_dec_ref_known(v_x_257_, 1);
v___x_263_ = lp_mathlib_Complex_ofReal(v_t_256_);
v_re_264_ = lean_ctor_get(v___x_263_, 0);
lean_inc(v_re_264_);
v_im_265_ = lean_ctor_get(v___x_263_, 1);
lean_inc(v_im_265_);
lean_dec_ref(v___x_263_);
v___x_266_ = lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg(v_B_255_, v_val_262_, v_x_258_);
v___x_267_ = lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(v_re_264_, v_im_265_, v___x_266_);
return v___x_267_;
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentFactor(lean_object* v_00_u03ba_268_, lean_object* v_B_269_, lean_object* v_t_270_, lean_object* v_x_271_, lean_object* v_x_272_){
_start:
{
lean_object* v___x_273_; 
v___x_273_ = lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg(v_B_269_, v_t_270_, v_x_271_, v_x_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___lam__0(lean_object* v_z_274_){
_start:
{
lean_object* v_re_275_; lean_object* v_im_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_284_; 
v_re_275_ = lean_ctor_get(v_z_274_, 0);
v_im_276_ = lean_ctor_get(v_z_274_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_z_274_);
if (v_isSharedCheck_284_ == 0)
{
v___x_278_ = v_z_274_;
v_isShared_279_ = v_isSharedCheck_284_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_im_276_);
lean_inc(v_re_275_);
lean_dec(v_z_274_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_284_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___f_280_; lean_object* v___x_282_; 
v___f_280_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_280_, 0, v_im_276_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v___f_280_);
v___x_282_ = v___x_278_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_re_275_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___f_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg(lean_object* v_M_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v___f_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v___f_289_ = ((lean_object*)(lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg___closed__0));
v___x_290_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_transpose), 6, 4);
lean_closure_set(v___x_290_, 0, lean_box(0));
lean_closure_set(v___x_290_, 1, lean_box(0));
lean_closure_set(v___x_290_, 2, lean_box(0));
lean_closure_set(v___x_290_, 3, v_M_286_);
v___x_291_ = lp_mathlib_Matrix_map___redArg(v___x_290_, v___f_289_, v_a_287_, v_a_288_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0(lean_object* v_m_292_, lean_object* v_n_293_, lean_object* v_M_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg(v_M_294_, v_a_295_, v_a_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__0(lean_object* v_B_298_, lean_object* v_t_299_, lean_object* v_a_300_, lean_object* v_j_301_){
_start:
{
lean_object* v___x_302_; 
v___x_302_ = lp_PhaseRetrieval_PhaseRetrieval_tangentFactor___redArg(v_B_298_, v_t_299_, v_a_300_, v_j_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__1(lean_object* v_P_303_, lean_object* v_t_304_, lean_object* v_j_305_, lean_object* v_j_306_){
_start:
{
lean_object* v___x_307_; 
v___x_307_ = lp_PhaseRetrieval_PhaseRetrieval_tangentCore(v_P_303_, v_t_304_, v_j_306_, v_j_305_);
return v___x_307_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__2(lean_object* v_P_308_, lean_object* v_t_309_, lean_object* v___f_310_, lean_object* v_j_311_){
_start:
{
lean_object* v___f_312_; lean_object* v___x_313_; 
v___f_312_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__1), 4, 3);
lean_closure_set(v___f_312_, 0, v_P_308_);
lean_closure_set(v___f_312_, 1, v_t_309_);
lean_closure_set(v___f_312_, 2, v_j_311_);
v___x_313_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_310_, v___f_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__3(lean_object* v___x_314_, lean_object* v_a_315_, lean_object* v_j_316_){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg(v___x_314_, v_j_316_, v_a_315_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg(lean_object* v_P_318_, lean_object* v_B_319_, lean_object* v_t_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___f_323_; lean_object* v___f_324_; lean_object* v___x_325_; lean_object* v___f_326_; lean_object* v___x_327_; 
lean_inc_n(v_t_320_, 2);
lean_inc_ref(v_B_319_);
v___f_323_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__0), 4, 3);
lean_closure_set(v___f_323_, 0, v_B_319_);
lean_closure_set(v___f_323_, 1, v_t_320_);
lean_closure_set(v___f_323_, 2, v_a_321_);
v___f_324_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__2), 4, 3);
lean_closure_set(v___f_324_, 0, v_P_318_);
lean_closure_set(v___f_324_, 1, v_t_320_);
lean_closure_set(v___f_324_, 2, v___f_323_);
v___x_325_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentFactor), 5, 3);
lean_closure_set(v___x_325_, 0, lean_box(0));
lean_closure_set(v___x_325_, 1, v_B_319_);
lean_closure_set(v___x_325_, 2, v_t_320_);
v___f_326_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg___lam__3), 3, 2);
lean_closure_set(v___f_326_, 0, v___x_325_);
lean_closure_set(v___f_326_, 1, v_a_322_);
v___x_327_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_324_, v___f_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCurve(lean_object* v_00_u03ba_328_, lean_object* v_P_329_, lean_object* v_B_330_, lean_object* v_t_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = lp_PhaseRetrieval_PhaseRetrieval_tangentCurve___redArg(v_P_329_, v_B_330_, v_t_331_, v_a_332_, v_a_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentFactor_match__1_splitter___redArg(lean_object* v_x_335_, lean_object* v_x_336_, lean_object* v_h__1_337_, lean_object* v_h__2_338_){
_start:
{
if (lean_obj_tag(v_x_335_) == 0)
{
lean_object* v_val_339_; lean_object* v___x_340_; 
lean_dec(v_h__2_338_);
v_val_339_ = lean_ctor_get(v_x_335_, 0);
lean_inc(v_val_339_);
lean_dec_ref_known(v_x_335_, 1);
v___x_340_ = lean_apply_2(v_h__1_337_, v_val_339_, v_x_336_);
return v___x_340_;
}
else
{
lean_object* v_val_341_; lean_object* v___x_342_; 
lean_dec(v_h__1_337_);
v_val_341_ = lean_ctor_get(v_x_335_, 0);
lean_inc(v_val_341_);
lean_dec_ref_known(v_x_335_, 1);
v___x_342_ = lean_apply_2(v_h__2_338_, v_val_341_, v_x_336_);
return v___x_342_;
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentFactor_match__1_splitter(lean_object* v_00_u03ba_343_, lean_object* v_motive_344_, lean_object* v_x_345_, lean_object* v_x_346_, lean_object* v_h__1_347_, lean_object* v_h__2_348_){
_start:
{
if (lean_obj_tag(v_x_345_) == 0)
{
lean_object* v_val_349_; lean_object* v___x_350_; 
lean_dec(v_h__2_348_);
v_val_349_ = lean_ctor_get(v_x_345_, 0);
lean_inc(v_val_349_);
lean_dec_ref_known(v_x_345_, 1);
v___x_350_ = lean_apply_2(v_h__1_347_, v_val_349_, v_x_346_);
return v___x_350_;
}
else
{
lean_object* v_val_351_; lean_object* v___x_352_; 
lean_dec(v_h__1_347_);
v_val_351_ = lean_ctor_get(v_x_345_, 0);
lean_inc(v_val_351_);
lean_dec_ref_known(v_x_345_, 1);
v___x_352_ = lean_apply_2(v_h__2_348_, v_val_351_, v_x_346_);
return v___x_352_;
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__0(lean_object* v_P_353_, lean_object* v_val_354_, lean_object* v_j_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lean_apply_2(v_P_353_, v_val_354_, v_j_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__1(lean_object* v___x_357_, lean_object* v_val_358_, lean_object* v_j_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = lp_PhaseRetrieval_Matrix_conjTranspose___at___00PhaseRetrieval_tangentCurve_spec__0___redArg(v___x_357_, v_j_359_, v_val_358_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__2(lean_object* v_B_361_, lean_object* v_val_362_, lean_object* v_j_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = lp_PhaseRetrieval_PhaseRetrieval_tangentC___redArg(v_B_361_, v_val_362_, v_j_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__3(lean_object* v_P_365_, lean_object* v_val_366_, lean_object* v_j_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_apply_2(v_P_365_, v_j_367_, v_val_366_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__5(lean_object* v_j_369_, lean_object* v_j_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = lp_PhaseRetrieval_PhaseRetrieval_tangentBase(v_j_370_, v_j_369_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__4(lean_object* v___f_372_, lean_object* v_j_373_){
_start:
{
lean_object* v___f_374_; lean_object* v___x_375_; 
v___f_374_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__5), 2, 1);
lean_closure_set(v___f_374_, 0, v_j_373_);
v___x_375_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_372_, v___f_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg(lean_object* v_P_376_, lean_object* v_B_377_, lean_object* v_i_378_, lean_object* v_j_379_){
_start:
{
if (lean_obj_tag(v_i_378_) == 0)
{
if (lean_obj_tag(v_j_379_) == 0)
{
lean_object* v___x_380_; 
lean_dec_ref_known(v_j_379_, 1);
lean_dec_ref_known(v_i_378_, 1);
lean_dec_ref(v_B_377_);
lean_dec_ref(v_P_376_);
v___x_380_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_380_;
}
else
{
lean_object* v_val_381_; lean_object* v_val_382_; lean_object* v___f_383_; lean_object* v___x_384_; lean_object* v___f_385_; lean_object* v___x_386_; 
v_val_381_ = lean_ctor_get(v_i_378_, 0);
lean_inc(v_val_381_);
lean_dec_ref_known(v_i_378_, 1);
v_val_382_ = lean_ctor_get(v_j_379_, 0);
lean_inc(v_val_382_);
lean_dec_ref_known(v_j_379_, 1);
v___f_383_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__0), 3, 2);
lean_closure_set(v___f_383_, 0, v_P_376_);
lean_closure_set(v___f_383_, 1, v_val_381_);
v___x_384_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentC), 4, 2);
lean_closure_set(v___x_384_, 0, lean_box(0));
lean_closure_set(v___x_384_, 1, v_B_377_);
v___f_385_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__1), 3, 2);
lean_closure_set(v___f_385_, 0, v___x_384_);
lean_closure_set(v___f_385_, 1, v_val_382_);
v___x_386_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_383_, v___f_385_);
return v___x_386_;
}
}
else
{
if (lean_obj_tag(v_j_379_) == 0)
{
lean_object* v_val_387_; lean_object* v_val_388_; lean_object* v___f_389_; lean_object* v___f_390_; lean_object* v___x_391_; 
v_val_387_ = lean_ctor_get(v_i_378_, 0);
lean_inc(v_val_387_);
lean_dec_ref_known(v_i_378_, 1);
v_val_388_ = lean_ctor_get(v_j_379_, 0);
lean_inc(v_val_388_);
lean_dec_ref_known(v_j_379_, 1);
v___f_389_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__2), 3, 2);
lean_closure_set(v___f_389_, 0, v_B_377_);
lean_closure_set(v___f_389_, 1, v_val_387_);
v___f_390_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__3), 3, 2);
lean_closure_set(v___f_390_, 0, v_P_376_);
lean_closure_set(v___f_390_, 1, v_val_388_);
v___x_391_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_389_, v___f_390_);
return v___x_391_;
}
else
{
lean_object* v_val_392_; lean_object* v_val_393_; lean_object* v___f_394_; lean_object* v___f_395_; lean_object* v___x_396_; lean_object* v___f_397_; lean_object* v___x_398_; 
lean_dec_ref(v_P_376_);
v_val_392_ = lean_ctor_get(v_i_378_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v_i_378_, 1);
v_val_393_ = lean_ctor_get(v_j_379_, 0);
lean_inc(v_val_393_);
lean_dec_ref_known(v_j_379_, 1);
lean_inc_ref(v_B_377_);
v___f_394_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__2), 3, 2);
lean_closure_set(v___f_394_, 0, v_B_377_);
lean_closure_set(v___f_394_, 1, v_val_392_);
v___f_395_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__4), 2, 1);
lean_closure_set(v___f_395_, 0, v___f_394_);
v___x_396_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentC), 4, 2);
lean_closure_set(v___x_396_, 0, lean_box(0));
lean_closure_set(v___x_396_, 1, v_B_377_);
v___f_397_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__1), 3, 2);
lean_closure_set(v___f_397_, 0, v___x_396_);
lean_closure_set(v___f_397_, 1, v_val_393_);
v___x_398_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_395_, v___f_397_);
return v___x_398_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic(lean_object* v_00_u03ba_399_, lean_object* v_P_400_, lean_object* v_B_401_, lean_object* v_i_402_, lean_object* v_j_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg(v_P_400_, v_B_401_, v_i_402_, v_j_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg___lam__1(lean_object* v_P_405_, lean_object* v_j_406_, lean_object* v_j_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = lean_apply_2(v_P_405_, v_j_407_, v_j_406_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg___lam__0(lean_object* v_P_409_, lean_object* v___f_410_, lean_object* v_j_411_){
_start:
{
lean_object* v___f_412_; lean_object* v___x_413_; 
v___f_412_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg___lam__1), 3, 2);
lean_closure_set(v___f_412_, 0, v_P_409_);
lean_closure_set(v___f_412_, 1, v_j_411_);
v___x_413_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_410_, v___f_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg(lean_object* v_P_414_, lean_object* v_B_415_, lean_object* v_i_416_, lean_object* v_j_417_){
_start:
{
if (lean_obj_tag(v_i_416_) == 1)
{
if (lean_obj_tag(v_j_417_) == 1)
{
lean_object* v_val_418_; lean_object* v_val_419_; lean_object* v___f_420_; lean_object* v___f_421_; lean_object* v___x_422_; lean_object* v___f_423_; lean_object* v___x_424_; 
v_val_418_ = lean_ctor_get(v_i_416_, 0);
lean_inc(v_val_418_);
lean_dec_ref_known(v_i_416_, 1);
v_val_419_ = lean_ctor_get(v_j_417_, 0);
lean_inc(v_val_419_);
lean_dec_ref_known(v_j_417_, 1);
lean_inc_ref(v_B_415_);
v___f_420_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__2), 3, 2);
lean_closure_set(v___f_420_, 0, v_B_415_);
lean_closure_set(v___f_420_, 1, v_val_418_);
v___f_421_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg___lam__0), 3, 2);
lean_closure_set(v___f_421_, 0, v_P_414_);
lean_closure_set(v___f_421_, 1, v___f_420_);
v___x_422_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentC), 4, 2);
lean_closure_set(v___x_422_, 0, lean_box(0));
lean_closure_set(v___x_422_, 1, v_B_415_);
v___f_423_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_tangentQuadratic___redArg___lam__1), 3, 2);
lean_closure_set(v___f_423_, 0, v___x_422_);
lean_closure_set(v___f_423_, 1, v_val_419_);
v___x_424_ = lp_PhaseRetrieval_dotProduct___at___00PhaseRetrieval_tangentC_spec__0(v___f_421_, v___f_423_);
return v___x_424_;
}
else
{
lean_object* v___x_425_; 
lean_dec_ref_known(v_i_416_, 1);
lean_dec_ref(v_j_417_);
lean_dec_ref(v_B_415_);
lean_dec_ref(v_P_414_);
v___x_425_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_425_;
}
}
else
{
lean_object* v___x_426_; 
lean_dec_ref(v_j_417_);
lean_dec_ref(v_i_416_);
lean_dec_ref(v_B_415_);
lean_dec_ref(v_P_414_);
v___x_426_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4, &lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4_once, _init_lp_PhaseRetrieval_PhaseRetrieval_tangentBase___closed__4);
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_tangentCubic(lean_object* v_00_u03ba_427_, lean_object* v_P_428_, lean_object* v_B_429_, lean_object* v_i_430_, lean_object* v_j_431_){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = lp_PhaseRetrieval_PhaseRetrieval_tangentCubic___redArg(v_P_428_, v_B_429_, v_i_430_, v_j_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentQuadratic_match__1_splitter___redArg(lean_object* v_i_433_, lean_object* v_j_434_, lean_object* v_h__1_435_, lean_object* v_h__2_436_, lean_object* v_h__3_437_, lean_object* v_h__4_438_){
_start:
{
if (lean_obj_tag(v_i_433_) == 0)
{
lean_dec(v_h__4_438_);
lean_dec(v_h__3_437_);
if (lean_obj_tag(v_j_434_) == 0)
{
lean_object* v_val_439_; lean_object* v_val_440_; lean_object* v___x_441_; 
lean_dec(v_h__2_436_);
v_val_439_ = lean_ctor_get(v_i_433_, 0);
lean_inc(v_val_439_);
lean_dec_ref_known(v_i_433_, 1);
v_val_440_ = lean_ctor_get(v_j_434_, 0);
lean_inc(v_val_440_);
lean_dec_ref_known(v_j_434_, 1);
v___x_441_ = lean_apply_2(v_h__1_435_, v_val_439_, v_val_440_);
return v___x_441_;
}
else
{
lean_object* v_val_442_; lean_object* v_val_443_; lean_object* v___x_444_; 
lean_dec(v_h__1_435_);
v_val_442_ = lean_ctor_get(v_i_433_, 0);
lean_inc(v_val_442_);
lean_dec_ref_known(v_i_433_, 1);
v_val_443_ = lean_ctor_get(v_j_434_, 0);
lean_inc(v_val_443_);
lean_dec_ref_known(v_j_434_, 1);
v___x_444_ = lean_apply_2(v_h__2_436_, v_val_442_, v_val_443_);
return v___x_444_;
}
}
else
{
lean_dec(v_h__2_436_);
lean_dec(v_h__1_435_);
if (lean_obj_tag(v_j_434_) == 0)
{
lean_object* v_val_445_; lean_object* v_val_446_; lean_object* v___x_447_; 
lean_dec(v_h__4_438_);
v_val_445_ = lean_ctor_get(v_i_433_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v_i_433_, 1);
v_val_446_ = lean_ctor_get(v_j_434_, 0);
lean_inc(v_val_446_);
lean_dec_ref_known(v_j_434_, 1);
v___x_447_ = lean_apply_2(v_h__3_437_, v_val_445_, v_val_446_);
return v___x_447_;
}
else
{
lean_object* v_val_448_; lean_object* v_val_449_; lean_object* v___x_450_; 
lean_dec(v_h__3_437_);
v_val_448_ = lean_ctor_get(v_i_433_, 0);
lean_inc(v_val_448_);
lean_dec_ref_known(v_i_433_, 1);
v_val_449_ = lean_ctor_get(v_j_434_, 0);
lean_inc(v_val_449_);
lean_dec_ref_known(v_j_434_, 1);
v___x_450_ = lean_apply_2(v_h__4_438_, v_val_448_, v_val_449_);
return v___x_450_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentQuadratic_match__1_splitter(lean_object* v_00_u03ba_451_, lean_object* v_motive_452_, lean_object* v_i_453_, lean_object* v_j_454_, lean_object* v_h__1_455_, lean_object* v_h__2_456_, lean_object* v_h__3_457_, lean_object* v_h__4_458_){
_start:
{
if (lean_obj_tag(v_i_453_) == 0)
{
lean_dec(v_h__4_458_);
lean_dec(v_h__3_457_);
if (lean_obj_tag(v_j_454_) == 0)
{
lean_object* v_val_459_; lean_object* v_val_460_; lean_object* v___x_461_; 
lean_dec(v_h__2_456_);
v_val_459_ = lean_ctor_get(v_i_453_, 0);
lean_inc(v_val_459_);
lean_dec_ref_known(v_i_453_, 1);
v_val_460_ = lean_ctor_get(v_j_454_, 0);
lean_inc(v_val_460_);
lean_dec_ref_known(v_j_454_, 1);
v___x_461_ = lean_apply_2(v_h__1_455_, v_val_459_, v_val_460_);
return v___x_461_;
}
else
{
lean_object* v_val_462_; lean_object* v_val_463_; lean_object* v___x_464_; 
lean_dec(v_h__1_455_);
v_val_462_ = lean_ctor_get(v_i_453_, 0);
lean_inc(v_val_462_);
lean_dec_ref_known(v_i_453_, 1);
v_val_463_ = lean_ctor_get(v_j_454_, 0);
lean_inc(v_val_463_);
lean_dec_ref_known(v_j_454_, 1);
v___x_464_ = lean_apply_2(v_h__2_456_, v_val_462_, v_val_463_);
return v___x_464_;
}
}
else
{
lean_dec(v_h__2_456_);
lean_dec(v_h__1_455_);
if (lean_obj_tag(v_j_454_) == 0)
{
lean_object* v_val_465_; lean_object* v_val_466_; lean_object* v___x_467_; 
lean_dec(v_h__4_458_);
v_val_465_ = lean_ctor_get(v_i_453_, 0);
lean_inc(v_val_465_);
lean_dec_ref_known(v_i_453_, 1);
v_val_466_ = lean_ctor_get(v_j_454_, 0);
lean_inc(v_val_466_);
lean_dec_ref_known(v_j_454_, 1);
v___x_467_ = lean_apply_2(v_h__3_457_, v_val_465_, v_val_466_);
return v___x_467_;
}
else
{
lean_object* v_val_468_; lean_object* v_val_469_; lean_object* v___x_470_; 
lean_dec(v_h__3_457_);
v_val_468_ = lean_ctor_get(v_i_453_, 0);
lean_inc(v_val_468_);
lean_dec_ref_known(v_i_453_, 1);
v_val_469_ = lean_ctor_get(v_j_454_, 0);
lean_inc(v_val_469_);
lean_dec_ref_known(v_j_454_, 1);
v___x_470_ = lean_apply_2(v_h__4_458_, v_val_468_, v_val_469_);
return v___x_470_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentCubic_match__1_splitter___redArg(lean_object* v_i_471_, lean_object* v_j_472_, lean_object* v_h__1_473_, lean_object* v_h__2_474_){
_start:
{
if (lean_obj_tag(v_i_471_) == 1)
{
if (lean_obj_tag(v_j_472_) == 1)
{
lean_object* v_val_475_; lean_object* v_val_476_; lean_object* v___x_477_; 
lean_dec(v_h__2_474_);
v_val_475_ = lean_ctor_get(v_i_471_, 0);
lean_inc(v_val_475_);
lean_dec_ref_known(v_i_471_, 1);
v_val_476_ = lean_ctor_get(v_j_472_, 0);
lean_inc(v_val_476_);
lean_dec_ref_known(v_j_472_, 1);
v___x_477_ = lean_apply_2(v_h__1_473_, v_val_475_, v_val_476_);
return v___x_477_;
}
else
{
lean_object* v___x_478_; 
lean_dec(v_h__1_473_);
v___x_478_ = lean_apply_3(v_h__2_474_, v_i_471_, v_j_472_, lean_box(0));
return v___x_478_;
}
}
else
{
lean_object* v___x_479_; 
lean_dec(v_h__1_473_);
v___x_479_ = lean_apply_3(v_h__2_474_, v_i_471_, v_j_472_, lean_box(0));
return v___x_479_;
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval___private_PhaseRetrieval_00__01__Lemma31_0__PhaseRetrieval_tangentCubic_match__1_splitter(lean_object* v_00_u03ba_480_, lean_object* v_motive_481_, lean_object* v_i_482_, lean_object* v_j_483_, lean_object* v_h__1_484_, lean_object* v_h__2_485_){
_start:
{
if (lean_obj_tag(v_i_482_) == 1)
{
if (lean_obj_tag(v_j_483_) == 1)
{
lean_object* v_val_486_; lean_object* v_val_487_; lean_object* v___x_488_; 
lean_dec(v_h__2_485_);
v_val_486_ = lean_ctor_get(v_i_482_, 0);
lean_inc(v_val_486_);
lean_dec_ref_known(v_i_482_, 1);
v_val_487_ = lean_ctor_get(v_j_483_, 0);
lean_inc(v_val_487_);
lean_dec_ref_known(v_j_483_, 1);
v___x_488_ = lean_apply_2(v_h__1_484_, v_val_486_, v_val_487_);
return v___x_488_;
}
else
{
lean_object* v___x_489_; 
lean_dec(v_h__1_484_);
v___x_489_ = lean_apply_3(v_h__2_485_, v_i_482_, v_j_483_, lean_box(0));
return v___x_489_;
}
}
else
{
lean_object* v___x_490_; 
lean_dec(v_h__1_484_);
v___x_490_ = lean_apply_3(v_h__2_485_, v_i_482_, v_j_483_, lean_box(0));
return v___x_490_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Matrix_PosDef(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_FDeriv_Mul(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_FDeriv_Pow(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_Matrix_SchurComplement(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_Complex_FiniteDimensional(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_Dimension_Constructions(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_FiniteDimensional_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__01__Lemma31(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Matrix_PosDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_FDeriv_Mul(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_FDeriv_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_Matrix_SchurComplement(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_Complex_FiniteDimensional(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_Dimension_Constructions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_FiniteDimensional_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_PhaseRetrieval_PhaseRetrieval_supportZero = _init_lp_PhaseRetrieval_PhaseRetrieval_supportZero();
lean_mark_persistent(lp_PhaseRetrieval_PhaseRetrieval_supportZero);
lp_PhaseRetrieval_PhaseRetrieval_supportOne = _init_lp_PhaseRetrieval_PhaseRetrieval_supportOne();
lean_mark_persistent(lp_PhaseRetrieval_PhaseRetrieval_supportOne);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
