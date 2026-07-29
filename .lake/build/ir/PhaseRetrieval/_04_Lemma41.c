// Lean compiler output
// Module: PhaseRetrieval._04_Lemma41
// Imports: public import Init public meta import Init public import PhaseRetrieval._03_NullCone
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
lean_object* l_Fin_cases___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_finRange(lean_object*);
extern lean_object* lp_mathlib_Real_definition_00___x40_Mathlib_Data_Real_Basic_1279875089____hygCtx___hyg_8_;
lean_object* lp_mathlib_Complex_ofReal(lean_object*);
extern lean_object* lp_mathlib_Complex_I;
lean_object* lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_(lean_object*, lean_object*);
lean_object* l_Sum_elim___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* lp_mathlib_Complex_instMul;
extern lean_object* lp_mathlib_Complex_instAddCommMonoid;
extern lean_object* lp_mathlib_Complex_instNonUnitalCommRing;
lean_object* lp_mathlib_NonUnitalNonAssocRing_toNonUnitalNonAssocSemiring___redArg(lean_object*);
lean_object* lp_mathlib_Multiset_disjSum___redArg(lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_mulVec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_dotProduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___lam__0(lean_object*, lean_object*);
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__0;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__1;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_splitVector___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_splitVector(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0_value;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1;
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__2;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___boxed(lean_object*);
static lean_once_cell_t lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___closed__0;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegOne(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegOne___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegI(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegI___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___lam__0(lean_object* v_00_u03c6_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_3_; lean_object* v_re_4_; lean_object* v_im_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_13_; 
v___x_3_ = lean_apply_1(v_00_u03c6_1_, v___y_2_);
v_re_4_ = lean_ctor_get(v___x_3_, 0);
v_im_5_ = lean_ctor_get(v___x_3_, 1);
v_isSharedCheck_13_ = !lean_is_exclusive(v___x_3_);
if (v_isSharedCheck_13_ == 0)
{
v___x_7_ = v___x_3_;
v_isShared_8_ = v_isSharedCheck_13_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_im_5_);
lean_inc(v_re_4_);
lean_dec(v___x_3_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_13_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___f_9_; lean_object* v___x_11_; 
v___f_9_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_9_, 0, v_im_5_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 1, v___f_9_);
v___x_11_ = v___x_7_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v_re_4_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v___f_9_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
return v___x_11_;
}
}
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__0(void){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lp_mathlib_Complex_instNonUnitalCommRing;
v___x_15_ = lp_mathlib_NonUnitalNonAssocRing_toNonUnitalNonAssocSemiring___redArg(v___x_14_);
return v___x_15_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__1(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(2u);
v___x_17_ = l_List_finRange(v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg(lean_object* v_inst_18_, lean_object* v_00_u03c6_19_, lean_object* v_H_20_){
_start:
{
lean_object* v___f_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
lean_inc_ref(v_00_u03c6_19_);
v___f_21_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___lam__0), 2, 1);
lean_closure_set(v___f_21_, 0, v_00_u03c6_19_);
v___x_22_ = lp_mathlib_Complex_instMul;
v___x_23_ = lp_mathlib_Complex_instAddCommMonoid;
v___x_24_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__0, &lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__0_once, _init_lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__0);
v___x_25_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg___closed__1);
v___x_26_ = lp_mathlib_Multiset_disjSum___redArg(v___x_25_, v_inst_18_);
lean_inc(v___x_26_);
v___x_27_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_mulVec), 8, 7);
lean_closure_set(v___x_27_, 0, lean_box(0));
lean_closure_set(v___x_27_, 1, lean_box(0));
lean_closure_set(v___x_27_, 2, lean_box(0));
lean_closure_set(v___x_27_, 3, v___x_24_);
lean_closure_set(v___x_27_, 4, v___x_26_);
lean_closure_set(v___x_27_, 5, v_H_20_);
lean_closure_set(v___x_27_, 6, v_00_u03c6_19_);
v___x_28_ = lp_mathlib_dotProduct___redArg(v___x_26_, v___x_22_, v___x_23_, v___f_21_, v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic(lean_object* v_00_u03ba_29_, lean_object* v_inst_30_, lean_object* v_00_u03c6_31_, lean_object* v_H_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = lp_PhaseRetrieval_PhaseRetrieval_matrixQuadratic___redArg(v_inst_30_, v_00_u03c6_31_, v_H_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_splitVector___redArg(lean_object* v_w_34_, lean_object* v_z_35_, lean_object* v_a_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Sum_elim___redArg(v_w_34_, v_z_35_, v_a_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_splitVector(lean_object* v_00_u03ba_38_, lean_object* v_w_39_, lean_object* v_z_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Sum_elim___redArg(v_w_39_, v_z_40_, v_a_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__0(lean_object* v___y_43_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__0___boxed(lean_object* v___y_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__0(v___y_44_);
lean_dec(v___y_44_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1(lean_object* v___x_46_, lean_object* v___f_47_, lean_object* v___y_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Fin_cases___redArg(v___x_46_, v___f_47_, v___y_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1___boxed(lean_object* v___x_50_, lean_object* v___f_51_, lean_object* v___y_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1(v___x_50_, v___f_51_, v___y_52_);
lean_dec(v___y_52_);
lean_dec_ref(v___x_50_);
return v_res_53_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = lp_mathlib_Real_definition_00___x40_Mathlib_Data_Real_Basic_1279875089____hygCtx___hyg_8_;
v___x_56_ = lp_mathlib_Complex_ofReal(v___x_55_);
return v___x_56_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__2(void){
_start:
{
lean_object* v___f_57_; lean_object* v___x_58_; lean_object* v___f_59_; 
v___f_57_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0));
v___x_58_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1);
v___f_59_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1___boxed), 3, 2);
lean_closure_set(v___f_59_, 0, v___x_58_);
lean_closure_set(v___f_59_, 1, v___f_57_);
return v___f_59_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne(lean_object* v_a_60_){
_start:
{
lean_object* v___x_61_; lean_object* v___f_62_; lean_object* v___x_63_; 
v___x_61_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1);
v___f_62_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__2, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__2_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__2);
v___x_63_ = l_Fin_cases___redArg(v___x_61_, v___f_62_, v_a_60_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___boxed(lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne(v_a_64_);
lean_dec(v_a_64_);
return v_res_65_;
}
}
static lean_object* _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___closed__0(void){
_start:
{
lean_object* v___f_66_; lean_object* v___x_67_; lean_object* v___f_68_; 
v___f_66_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0));
v___x_67_ = lp_mathlib_Complex_I;
v___f_68_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1___boxed), 3, 2);
lean_closure_set(v___f_68_, 0, v___x_67_);
lean_closure_set(v___f_68_, 1, v___f_66_);
return v___f_68_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI(lean_object* v_a_69_){
_start:
{
lean_object* v___x_70_; lean_object* v___f_71_; lean_object* v___x_72_; 
v___x_70_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1);
v___f_71_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___closed__0, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___closed__0_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___closed__0);
v___x_72_ = l_Fin_cases___redArg(v___x_70_, v___f_71_, v_a_69_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI___boxed(lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = lp_PhaseRetrieval_PhaseRetrieval_nullDirectionI(v_a_73_);
lean_dec(v_a_73_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegOne(lean_object* v_a_75_){
_start:
{
lean_object* v___x_76_; lean_object* v_re_77_; lean_object* v_im_78_; lean_object* v___f_79_; lean_object* v___f_80_; lean_object* v___f_81_; lean_object* v___x_82_; lean_object* v___f_83_; lean_object* v___x_84_; 
v___x_76_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1);
v_re_77_ = lean_ctor_get(v___x_76_, 0);
v_im_78_ = lean_ctor_get(v___x_76_, 1);
v___f_79_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0));
lean_inc(v_re_77_);
v___f_80_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_80_, 0, v_re_77_);
lean_inc(v_im_78_);
v___f_81_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_81_, 0, v_im_78_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v___f_80_);
lean_ctor_set(v___x_82_, 1, v___f_81_);
v___f_83_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1___boxed), 3, 2);
lean_closure_set(v___f_83_, 0, v___x_82_);
lean_closure_set(v___f_83_, 1, v___f_79_);
v___x_84_ = l_Fin_cases___redArg(v___x_76_, v___f_83_, v_a_75_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegOne___boxed(lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegOne(v_a_85_);
lean_dec(v_a_85_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegI(lean_object* v_a_87_){
_start:
{
lean_object* v___x_88_; lean_object* v_re_89_; lean_object* v_im_90_; lean_object* v___f_91_; lean_object* v___x_92_; lean_object* v___f_93_; lean_object* v___f_94_; lean_object* v___x_95_; lean_object* v___f_96_; lean_object* v___x_97_; 
v___x_88_ = lp_mathlib_Complex_I;
v_re_89_ = lean_ctor_get(v___x_88_, 0);
v_im_90_ = lean_ctor_get(v___x_88_, 1);
v___f_91_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__0));
v___x_92_ = lean_obj_once(&lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1, &lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1_once, _init_lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___closed__1);
lean_inc(v_re_89_);
v___f_93_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_93_, 0, v_re_89_);
lean_inc(v_im_90_);
v___f_94_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_94_, 0, v_im_90_);
v___x_95_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_95_, 0, v___f_93_);
lean_ctor_set(v___x_95_, 1, v___f_94_);
v___f_96_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_nullDirectionOne___lam__1___boxed), 3, 2);
lean_closure_set(v___f_96_, 0, v___x_95_);
lean_closure_set(v___f_96_, 1, v___f_91_);
v___x_97_ = l_Fin_cases___redArg(v___x_92_, v___f_96_, v_a_87_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegI___boxed(lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = lp_PhaseRetrieval_PhaseRetrieval_nullDirectionNegI(v_a_98_);
lean_dec(v_a_98_);
return v_res_99_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__03__NullCone(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__04__Lemma41(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_PhaseRetrieval_PhaseRetrieval_00__03__NullCone(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
