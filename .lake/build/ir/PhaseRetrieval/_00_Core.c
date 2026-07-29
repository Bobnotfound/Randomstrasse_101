// Lean compiler output
// Module: PhaseRetrieval._00_Core
// Imports: public import Init public meta import Init public import PhaseRetrieval._08_Lemma61 public import Mathlib.Analysis.Matrix.Order public import Mathlib.Analysis.Matrix.PosDef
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
extern lean_object* lp_mathlib_Complex_instMul;
extern lean_object* lp_mathlib_Complex_instAddCommMonoid;
lean_object* lp_mathlib_dotProduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instSMulOfMul___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Complex_mulAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Finset_sum___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Equiv_refl(lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lift___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lift___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_amplitude(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_mathlib___private_Mathlib_Data_Real_Basic_0__Real_mul, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__0 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__0_value;
static const lean_closure_object lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSMulOfMul___redArg___lam__0, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__0_value)} };
static const lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__1 = (const lean_object*)&lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_intensity___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_intensity(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lift___redArg___lam__0(lean_object* v_x_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_3_; lean_object* v_re_4_; lean_object* v_im_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_13_; 
v___x_3_ = lean_apply_1(v_x_1_, v___y_2_);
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
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___lam__0(lean_object* v_w_14_, lean_object* v_v_15_, lean_object* v_x_16_, lean_object* v_y_17_){
_start:
{
lean_object* v___x_18_; lean_object* v_re_19_; lean_object* v_im_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_18_ = lean_apply_1(v_w_14_, v_x_16_);
v_re_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_re_19_);
v_im_20_ = lean_ctor_get(v___x_18_, 1);
lean_inc(v_im_20_);
lean_dec_ref(v___x_18_);
v___x_21_ = lean_apply_1(v_v_15_, v_y_17_);
v___x_22_ = lp_PhaseRetrieval_Complex_mulAux___at___00PhaseRetrieval_tangentCore_spec__0(v_re_19_, v_im_20_, v___x_21_);
return v___x_22_;
}
}
static lean_object* _init_lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = lp_mathlib_Equiv_refl(lean_box(0));
return v___x_23_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg(lean_object* v_w_24_, lean_object* v_v_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v___x_28_; lean_object* v_toFun_29_; lean_object* v___f_30_; lean_object* v___x_31_; 
v___x_28_ = lean_obj_once(&lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___closed__0, &lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___closed__0_once, _init_lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___closed__0);
v_toFun_29_ = lean_ctor_get(v___x_28_, 0);
v___f_30_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg___lam__0), 4, 2);
lean_closure_set(v___f_30_, 0, v_w_24_);
lean_closure_set(v___f_30_, 1, v_v_25_);
lean_inc(v_toFun_29_);
v___x_31_ = lean_apply_3(v_toFun_29_, v___f_30_, v_a_26_, v_a_27_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lift___redArg(lean_object* v_x_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v___f_35_; lean_object* v___x_36_; 
lean_inc_ref(v_x_32_);
v___f_35_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_lift___redArg___lam__0), 2, 1);
lean_closure_set(v___f_35_, 0, v_x_32_);
v___x_36_ = lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg(v_x_32_, v___f_35_, v_a_33_, v_a_34_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_lift(lean_object* v_00_u03ba_37_, lean_object* v_x_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lp_PhaseRetrieval_PhaseRetrieval_lift___redArg(v_x_38_, v_a_39_, v_a_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0(lean_object* v_m_42_, lean_object* v_n_43_, lean_object* v_w_44_, lean_object* v_v_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = lp_PhaseRetrieval_Matrix_vecMulVec___at___00PhaseRetrieval_lift_spec__0___redArg(v_w_44_, v_v_45_, v_a_46_, v_a_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg___lam__0(lean_object* v_00_u03c6_49_, lean_object* v___y_50_){
_start:
{
lean_object* v___x_51_; lean_object* v_re_52_; lean_object* v_im_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_61_; 
v___x_51_ = lean_apply_1(v_00_u03c6_49_, v___y_50_);
v_re_52_ = lean_ctor_get(v___x_51_, 0);
v_im_53_ = lean_ctor_get(v___x_51_, 1);
v_isSharedCheck_61_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_61_ == 0)
{
v___x_55_ = v___x_51_;
v_isShared_56_ = v_isSharedCheck_61_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_im_53_);
lean_inc(v_re_52_);
lean_dec(v___x_51_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_61_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___f_57_; lean_object* v___x_59_; 
v___f_57_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_57_, 0, v_im_53_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v___f_57_);
v___x_59_ = v___x_55_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_60_; 
v_reuseFailAlloc_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_60_, 0, v_re_52_);
lean_ctor_set(v_reuseFailAlloc_60_, 1, v___f_57_);
v___x_59_ = v_reuseFailAlloc_60_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
return v___x_59_;
}
}
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg(lean_object* v_inst_62_, lean_object* v_00_u03c6_63_, lean_object* v_x_64_){
_start:
{
lean_object* v___f_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___f_65_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg___lam__0), 2, 1);
lean_closure_set(v___f_65_, 0, v_00_u03c6_63_);
v___x_66_ = lp_mathlib_Complex_instMul;
v___x_67_ = lp_mathlib_Complex_instAddCommMonoid;
v___x_68_ = lp_mathlib_dotProduct___redArg(v_inst_62_, v___x_66_, v___x_67_, v___f_65_, v_x_64_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_amplitude(lean_object* v_00_u03ba_69_, lean_object* v_inst_70_, lean_object* v_00_u03c6_71_, lean_object* v_x_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg(v_inst_70_, v_00_u03c6_71_, v_x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0(lean_object* v_00_u03c6_77_, lean_object* v_i_78_, lean_object* v_Q_79_, lean_object* v_j_80_){
_start:
{
lean_object* v___x_81_; lean_object* v_re_82_; lean_object* v_im_83_; lean_object* v___f_84_; lean_object* v___x_85_; lean_object* v___f_86_; lean_object* v___x_87_; lean_object* v_re_88_; lean_object* v_im_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
lean_inc_ref(v_00_u03c6_77_);
lean_inc(v_i_78_);
v___x_81_ = lean_apply_1(v_00_u03c6_77_, v_i_78_);
v_re_82_ = lean_ctor_get(v___x_81_, 0);
lean_inc(v_re_82_);
v_im_83_ = lean_ctor_get(v___x_81_, 1);
lean_inc(v_im_83_);
lean_dec_ref(v___x_81_);
v___f_84_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_84_, 0, v_im_83_);
lean_inc(v_j_80_);
v___x_85_ = lean_apply_2(v_Q_79_, v_i_78_, v_j_80_);
v___f_86_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__1));
v___x_87_ = lp_mathlib_Complex_mulAux___redArg(v___f_86_, v_re_82_, v___f_84_, v___x_85_);
v_re_88_ = lean_ctor_get(v___x_87_, 0);
lean_inc(v_re_88_);
v_im_89_ = lean_ctor_get(v___x_87_, 1);
lean_inc(v_im_89_);
lean_dec_ref(v___x_87_);
v___x_90_ = lean_apply_1(v_00_u03c6_77_, v_j_80_);
v___x_91_ = lp_mathlib_Complex_mulAux___redArg(v___f_86_, v_re_88_, v_im_89_, v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__1(lean_object* v_00_u03c6_92_, lean_object* v_Q_93_, lean_object* v___x_94_, lean_object* v_inst_95_, lean_object* v_i_96_){
_start:
{
lean_object* v___f_97_; lean_object* v___x_98_; 
v___f_97_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0), 4, 3);
lean_closure_set(v___f_97_, 0, v_00_u03c6_92_);
lean_closure_set(v___f_97_, 1, v_i_96_);
lean_closure_set(v___f_97_, 2, v_Q_93_);
v___x_98_ = lp_mathlib_Finset_sum___redArg(v___x_94_, v_inst_95_, v___f_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__1___boxed(lean_object* v_00_u03c6_99_, lean_object* v_Q_100_, lean_object* v___x_101_, lean_object* v_inst_102_, lean_object* v_i_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__1(v_00_u03c6_99_, v_Q_100_, v___x_101_, v_inst_102_, v_i_103_);
lean_dec_ref(v___x_101_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg(lean_object* v_inst_105_, lean_object* v_00_u03c6_106_, lean_object* v_Q_107_){
_start:
{
lean_object* v___x_108_; lean_object* v___f_109_; lean_object* v___x_110_; 
v___x_108_ = lp_mathlib_Complex_instAddCommMonoid;
lean_inc(v_inst_105_);
v___f_109_ = lean_alloc_closure((void*)(lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_109_, 0, v_00_u03c6_106_);
lean_closure_set(v___f_109_, 1, v_Q_107_);
lean_closure_set(v___f_109_, 2, v___x_108_);
lean_closure_set(v___f_109_, 3, v_inst_105_);
v___x_110_ = lp_mathlib_Finset_sum___redArg(v___x_108_, v_inst_105_, v___f_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_evaluate(lean_object* v_00_u03ba_111_, lean_object* v_inst_112_, lean_object* v_00_u03c6_113_, lean_object* v_Q_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg(v_inst_112_, v_00_u03c6_113_, v_Q_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_intensity___redArg(lean_object* v_inst_116_, lean_object* v_00_u03c6_117_, lean_object* v_x_118_){
_start:
{
lean_object* v___x_119_; lean_object* v_re_120_; lean_object* v_im_121_; lean_object* v___f_122_; lean_object* v___f_123_; lean_object* v___x_124_; 
v___x_119_ = lp_PhaseRetrieval_PhaseRetrieval_amplitude___redArg(v_inst_116_, v_00_u03c6_117_, v_x_118_);
v_re_120_ = lean_ctor_get(v___x_119_, 0);
lean_inc(v_re_120_);
v_im_121_ = lean_ctor_get(v___x_119_, 1);
lean_inc(v_im_121_);
v___f_122_ = lean_alloc_closure((void*)(lp_mathlib_Real_definition___lam__0_00___x40_Mathlib_Data_Real_Basic_2451848184____hygCtx___hyg_8_), 2, 1);
lean_closure_set(v___f_122_, 0, v_im_121_);
v___f_123_ = ((lean_object*)(lp_PhaseRetrieval_PhaseRetrieval_evaluate___redArg___lam__0___closed__1));
v___x_124_ = lp_mathlib_Complex_mulAux___redArg(v___f_123_, v_re_120_, v___f_122_, v___x_119_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* lp_PhaseRetrieval_PhaseRetrieval_intensity(lean_object* v_00_u03ba_125_, lean_object* v_inst_126_, lean_object* v_00_u03c6_127_, lean_object* v_x_128_){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = lp_PhaseRetrieval_PhaseRetrieval_intensity___redArg(v_inst_126_, v_00_u03c6_127_, v_x_128_);
return v___x_129_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__08__Lemma61(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Matrix_Order(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Matrix_PosDef(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_PhaseRetrieval_PhaseRetrieval_00__00__Core(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_PhaseRetrieval_PhaseRetrieval_00__08__Lemma61(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Matrix_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Matrix_PosDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
