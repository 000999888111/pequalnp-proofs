import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
abbrev K := ZMod 3
abbrev Word (t : ℕ) := Fin t → K
variable {t : ℕ} (U : Submodule K (Word t))

def allowed (i : Fin t) (e : ℕ) (x : Word t) :=
  x∈U ∧ x i=1 ∧ (∀ j : Fin t,j < i → x j=0) ∧ ∀ j : Fin t,e < j.val → x j=0
def Start (i : Fin t) := ∃ e : ℕ, ∃ x, allowed U i e x
abbrev Index := {i : Fin t // Start U i}
noncomputable def finish (i : Index U) : ℕ := by
  classical
  exact Nat.find i.2
theorem existsVec (i : Index U) : ∃ x, allowed U i.1 (finish U i) x := by
  classical
  exact Nat.find_spec i.2
noncomputable def gen (i : Index U) := (existsVec U i).choose
theorem spec (i : Index U) : allowed U i.1 (finish U i) (gen U i) := (existsVec U i).choose_spec
theorem optimal (i : Index U) {e : ℕ} {x : Word t} (hx : allowed U i.1 e x) : finish U i≤e := by
  classical
  exact Nat.find_min' i.2 ⟨x,hx⟩
lemma finish_lt (i : Index U) : finish U i < t := by
  have q := spec U i
  have h : finish U i≤t-1 := optimal U i (x := gen U i) ⟨q.1,q.2.1,q.2.2.1,fun j hj => by have := j.isLt;omega⟩
  have := i.val.isLt
  omega
lemma ordered (i : Index U) : i.val.val ≤ finish U i := by
  by_contra! h
  have q := spec U i
  have eq := q.2.2.2 i.val h
  rw [q.2.1] at eq
  exact one_ne_zero eq
lemma shrink (i : Index U) {b : Fin t} (eb : b.val=finish U i) (x : Word t)
    (h : allowed U i.val (finish U i) x) (zero : x b=0) : False := by
  have neq : i.val≠b := fun eq => one_ne_zero (h.2.1.symm.trans (eq ▸ zero))
  have pos : 0 < finish U i := by
    have le := ordered U i
    have ne : i.val.val≠b.val := fun eq => neq (Fin.ext eq)
    omega
  have smaller : finish U i≤finish U i-1 := by
    apply optimal U i (x := x)
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro j hj
    by_cases eq : j=b
    · exact eq ▸ zero
    · apply h.2.2.2
      have ne : j.val≠b.val := fun e => eq (Fin.ext e)
      omega
  omega
theorem last_nonzero (i : Index U) : gen U i ⟨finish U i,finish_lt U i⟩≠0 :=
  fun eq => shrink U i rfl _ (spec U i) eq
theorem different_last {i j : Index U} (lt : i.val < j.val) : finish U i≠finish U j := by
  intro eq
  let b : Fin t := ⟨finish U i,finish_lt U i⟩
  have nz : gen U j b≠0 := by
    have beq : b=(⟨finish U j,finish_lt U j⟩ : Fin t) := Fin.ext eq
    rw [beq];exact last_nonzero U j
  let a := gen U i b / gen U j b
  let x : Word t := gen U i - a • gen U j
  have si := spec U i
  have sj := spec U j
  apply shrink U i (b := b) rfl x
  · refine ⟨U.sub_mem si.1 (U.smul_mem _ sj.1),?_,?_,?_⟩
    · simp [x,Pi.smul_apply,si.2.1,sj.2.2.1 _ lt]
    · intro q hq
      simp [x,Pi.smul_apply,si.2.2.1 _ hq,sj.2.2.1 _ (hq.trans lt)]
    · intro q hq
      simp [x,Pi.smul_apply,si.2.2.2 _ hq,sj.2.2.2 _ (eq ▸ hq)]
  · simp [x,Pi.smul_apply,smul_eq_mul,a,div_mul_cancel₀ _ nz]
theorem distinct_ends : Function.Injective (finish U) := by
  intro i j eq
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (different_last U h eq).elim
  · exact h
  · exact (different_last U h eq.symm).elim

theorem start_of_nonzero (x : Word t) (hx : x∈U) (i : Fin t)
    (nz : x i≠0) (left : ∀ j,j < i → x j=0) : Start U i := by
  refine ⟨t,(x i)⁻¹ • x,U.smul_mem _ hx,?_,?_,?_⟩
  · simp [Pi.smul_apply,smul_eq_mul,nz]
  · intro j hj;simp [Pi.smul_apply,left _ hj]
  · intro j hj;have := j.isLt;omega
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t : ℕ} (U : Submodule K (Word t))
noncomputable def synth (a : Index U → K) (q : Fin t) := ∑ i,a i * gen U i q
theorem synth_mem (a : Index U → K) : synth U a∈U := by
  have eq : synth U a=∑ i,a i • gen U i := by
    funext q
    simp [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  exact U.sum_mem (fun i _ => U.smul_mem _ (spec U i).1)
theorem synth_add (a b : Index U → K) : synth U (a+b)=synth U a+synth U b := by
  funext q
  simp [synth,add_mul,Finset.sum_add_distrib]
theorem synth_sub (a b : Index U → K) : synth U (a-b)=synth U a-synth U b := by
  funext q
  simp [synth,sub_mul,Finset.sum_sub_distrib]
theorem leading (a : Index U → K) (i : Index U) (zero : ∀ j : Index U,j.val < i.val → a j=0) :
    synth U a i.val=a i := by
  unfold synth
  rw [sum_eq_single i]
  · simp [(spec U i).2.1]
  · intro j _ ne
    have n : j.val≠i.val := fun h => ne (Subtype.ext h)
    rcases lt_or_gt_of_ne n with lt|lt
    · simp [zero _ lt]
    · simp [(spec U j).2.2.1 _ lt]
  · simp
theorem trailing (a : Index U → K) (i : Index U) (zero : ∀ j,finish U i < finish U j → a j=0) :
    synth U a ⟨finish U i,finish_lt U i⟩ = a i * gen U i ⟨finish U i,finish_lt U i⟩ := by
  unfold synth
  apply sum_eq_single i
  · intro j _ ne
    have n : finish U j ≠ finish U i := fun h => ne (distinct_ends U h)
    rcases lt_or_gt_of_ne n with lt|lt
    · simp [(spec U j).2.2.2 ⟨finish U i,finish_lt U i⟩ lt]
    · simp [zero _ lt]
  · simp
theorem synth_injective : Function.Injective (synth U) := by
  intro a b eq
  classical
  by_contra ne
  let S := univ.filter fun i => a i≠b i
  have hn : S.Nonempty := by
    by_contra empty
    apply ne
    funext i
    by_contra h
    exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨i,hi,small⟩ := S.exists_min_image (fun i => i.val.val) hn
  have h := leading U (a-b) i (by
    intro j lt
    apply sub_eq_zero.mpr
    by_contra n
    have le := small j (mem_filter.mpr ⟨mem_univ _,n⟩)
    exact (not_le_of_gt lt) le)
  rw [synth_sub,eq,sub_self] at h
  have hi' := (mem_filter.mp hi).2
  exact hi' (sub_eq_zero.mp h.symm)
theorem synthesis (x : Word t) (hx : x∈U) : ∃ a,synth U a=x := by
  classical
  have aux (q : ℕ) : ∀ n≤t,t-n=q → ∀ y∈U,(∀ j : Fin t,j.val < n → y j=0) → ∃ a,synth U a=y := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro n nt qn y hy zeros
      by_cases done : n=t
      · refine ⟨0,?_⟩
        funext j
        simp [synth,zeros j (by omega)]
      let j : Fin t := ⟨n,by omega⟩
      have prev : ∀ i : Fin t,i < j → y i=0 := zeros
      by_cases off : y j=0
      · apply ih (t-(n+1)) (by omega) (n+1) (by omega) rfl y hy
        intro i hi
        by_cases e : i.val=n
        · exact (show i=j from Fin.ext e) ▸ off
        · exact zeros i (by omega)
      let idx : Index U := ⟨j,start_of_nonzero U y hy j off prev⟩
      let z := y-y j • gen U idx
      have zmem : z∈U := U.sub_mem hy (U.smul_mem _ (spec U idx).1)
      obtain ⟨b,hb⟩ := ih (t-(n+1)) (by omega) (n+1) (by omega) rfl z zmem (by
        intro i h
        by_cases e : i=j
        · subst i;simp [z,Pi.smul_apply,smul_eq_mul,(spec U idx).2.1,idx]
        · have lt : i < j := by
            change i.val < n
            have ine : i.val≠n := fun en => e (Fin.ext en)
            omega
          simp [z,Pi.smul_apply,prev _ lt,(spec U idx).2.2.1 i lt])
      let one : Index U → K := fun i => if i=idx then y j else 0
      have add : synth U one=y j • gen U idx := by
        funext i;simp [synth,one,ite_mul,Pi.smul_apply,smul_eq_mul]
      refine ⟨b+one,?_⟩
      rw [synth_add,hb,add]
      exact sub_add_cancel _ _
  exact aux t 0 (Nat.zero_le _) (by omega) x hx (fun j h => by omega)
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t : ℕ} (U : Submodule K (Word t))
noncomputable def words : Finset (Word t) := univ.filter (·∈U)
noncomputable def iso : (Index U → K) ≃ ↥(words U) := by
  classical
  apply Equiv.ofBijective (fun a => ⟨synth U a,mem_filter.mpr ⟨mem_univ _,synth_mem U a⟩⟩)
  constructor
  · exact fun _ _ h => synth_injective U (congrArg Subtype.val h)
  · intro x
    obtain ⟨a,ha⟩ := synthesis U x.val (mem_filter.mp x.property).2
    exact ⟨a,Subtype.ext ha⟩
theorem iso_apply (a : Index U → K) : (iso U a).val=synth U a := rfl
theorem totalCard : (words U).card=3^Fintype.card (Index U) := by
  classical
  simpa [Fintype.card_fun,ZMod.card] using (Fintype.card_congr (iso U)).symm
theorem leftZeros (a : Index U → K) (n : ℕ) (h : ∀ j : Fin t,n ≤ j.val → synth U a j=0) :
    ∀ i,n ≤ finish U i → a i=0 := by
  classical
  intro i hi
  by_contra nz
  let S := univ.filter fun k => a k≠0
  have inc : i∈S := mem_filter.mpr ⟨mem_univ _,nz⟩
  obtain ⟨k,hk,maxi⟩ := S.exists_max_image (finish U) ⟨i,inc⟩
  have eq := trailing U a k (by
    intro j hj
    by_contra ne
    exact (not_le_of_gt hj) (maxi j (mem_filter.mpr ⟨mem_univ _,ne⟩)))
  rw [h _ (hi.trans (maxi i inc))] at eq
  exact (mul_ne_zero (mem_filter.mp hk).2 (last_nonzero U k)) eq.symm
theorem rightZeros (a : Index U → K) (n : ℕ) (h : ∀ j : Fin t,j.val < n → synth U a j=0) :
    ∀ i : Index U,i.val.val < n → a i=0 := by
  classical
  intro i hi
  by_contra nz
  let S := univ.filter fun k => a k≠0
  have inc : i∈S := mem_filter.mpr ⟨mem_univ _,nz⟩
  obtain ⟨k,hk,mini⟩ := S.exists_min_image (fun q => q.val.val) ⟨i,inc⟩
  have eq := leading U a k (by
    intro j hj
    by_contra ne
    exact (not_le_of_gt hj) (mini j (mem_filter.mpr ⟨mem_univ _,ne⟩)))
  rw [h _ (lt_of_le_of_lt (mini i inc) hi)] at eq
  exact (mem_filter.mp hk).2 eq.symm
theorem supportedCard (F : Finset (Word t)) (S : Finset (Index U)) (sub : F⊆words U)
    (zero : ∀ a,synth U a∈F → ∀ i,i∉S → a i=0) : F.card ≤ 3^S.card := by
  classical
  let full (x : ↥F) : ↥(words U) := ⟨x.val,sub x.property⟩
  let cf (x : ↥F) := (iso U).symm (full x)
  have word (x : ↥F) : synth U (cf x)=x.val := (congrArg Subtype.val ((iso U).apply_symm_apply (full x)))
  let f (x : ↥F) (i : ↥S) := cf x i.val
  have inj : Function.Injective f := by
    intro x y eq
    have e : cf x=cf y := by
      funext i
      by_cases hi : i∈S
      · exact congrFun eq ⟨i,hi⟩
      · exact (zero (cf x) ((word x).symm ▸ x.property) i hi).trans (zero (cf y) ((word y).symm ▸ y.property) i hi).symm
    exact Subtype.ext ((word x).symm.trans ((congrArg (synth U) e).trans (word y)))
  simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective f inj
noncomputable def active (q : Fin t) : Finset (Index U) := univ.filter fun i => i.val ≤ q ∧ q.val ≤ finish U i
def CutBound (p : ℕ) := ∀ j : Fin (t+1), (words U).card  ≤  3^p *
  ((words U).filter fun x => ∀ i : Fin t,j.val ≤ i.val → x i=0).card *
  ((words U).filter fun x => ∀ i : Fin t,i.val < j.val → x i=0).card
theorem activeBound {p : ℕ} (bound : CutBound U p) (q : Fin t) : (active U q).card ≤ p+1 := by
  classical
  let n := q.val
  let L : Finset (Index U) := univ.filter (fun i => finish U i < n)
  let R : Finset (Index U) := univ.filter (fun i => n ≤ i.val.val)
  let X : Finset (Index U) := univ.filter (fun i => i.val.val < n ∧ n ≤ finish U i)
  have lcar := supportedCard U ((words U).filter fun x => ∀ i : Fin t,n ≤ i.val → x i=0) L
    (filter_subset ..) (by intro a ha i hi;apply leftZeros U a n (mem_filter.mp ha).2 i;simpa [L] using hi)
  have rcar := supportedCard U ((words U).filter fun x => ∀ i : Fin t,i.val < n → x i=0) R
    (filter_subset ..) (by intro a ha i hi;apply rightZeros U a n (mem_filter.mp ha).2 i;simpa [R] using hi)
  have h₁ : Disjoint L R := disjoint_left.mpr (by
    intro i li ri
    have lo := (mem_filter.mp li).2
    have ro := (mem_filter.mp ri).2
    exact (not_lt_of_ge (ro.trans (ordered U i))) lo)
  have h₂ : Disjoint (L∪R) X := disjoint_left.mpr (by
    intro i ri xi
    have ⟨sm,bg⟩ := (mem_filter.mp xi).2
    rcases mem_union.mp ri with li|ri
    · exact (not_lt_of_ge bg) (mem_filter.mp li).2
    · exact (not_lt_of_ge (mem_filter.mp ri).2) sm)
  have cover : L∪R∪X=univ := by
    ext i
    simp only [L,R,X,mem_union,mem_filter,mem_univ,true_and,iff_true]
    omega
  have cnt : Fintype.card (Index U)=L.card+R.card+X.card := by
    rw [←card_univ,←cover,card_union_of_disjoint h₂,card_union_of_disjoint h₁]
  have cut := bound ⟨n,by have := q.isLt;dsimp [n];omega⟩
  have power : 3^(Fintype.card (Index U))  ≤  (3:ℕ)^(p+L.card+R.card) := by
    rw [←totalCard,pow_add,pow_add]
    exact cut.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ lcar) rcar)
  have xc : X.card ≤ p := by
    have le := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp power
    omega
  by_cases start : Start U q
  · let i : Index U := ⟨q,start⟩
    have sub : active U q ⊆ insert i X := by
      intro j hj
      obtain ⟨lo,hi⟩ := (mem_filter.mp hj).2
      by_cases same : j.val=q
      · exact mem_insert.mpr (Or.inl (Subtype.ext same))
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne lo (fun e => same (Fin.ext e)),hi⟩))
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))
  · have sub : active U q⊆X := by
      intro j hj
      obtain ⟨lo,hi⟩ := (mem_filter.mp hj).2
      have ne : j.val≠q := fun e => start (e ▸ j.property)
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne lo (fun e => ne (Fin.ext e)),hi⟩
    exact (card_le_card sub).trans (by omega)
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p : ℕ} {U : Submodule K (Word t)} (b : CutBound U p)
noncomputable def pack (q : Fin t) (i : ↥(active U q)) : Fin (p+1) :=
  Fin.castLE (activeBound U b q) ((Fintype.equivFinOfCardEq (Fintype.card_coe _)) i)
theorem pack_inj (q : Fin t) : Function.Injective (pack b q) := by
  intro i j eq
  have vals := congrArg (fun k : Fin (p+1) => k.val) eq
  exact (Fintype.equivFinOfCardEq (Fintype.card_coe _)).injective (Fin.ext vals)
noncomputable def pick (q : Fin t) (k : Fin (p+1)) : Option (Index U) :=
  if h : ∃ i : ↥(active U q),pack b q i=k then some h.choose.val else none
theorem pick_at (q : Fin t) (i : ↥(active U q)) : pick b q (pack b q i)=some i.val := by
  classical
  unfold pick
  rw [dif_pos ⟨i,rfl⟩]
  congr 2
  exact pack_inj b q (Exists.choose_spec (show ∃ j,pack b q j=pack b q i from ⟨i,rfl⟩))
theorem pick_mem {q : Fin t} {k : Fin (p+1)} {i : Index U} (h : pick b q k=some i) : i∈active U q := by
  unfold pick at h
  split at h
  next e => exact Option.some.inj h ▸ e.choose.property
  next => contradiction
noncomputable def input (a : Index U → K) (q : Fin t) (k : Fin (p+1)) := (pick b q k).elim 0 a
noncomputable def weight (q : Fin t) (k : Fin (p+1)) := (pick b q k).elim 0 (fun i => gen U i q)
noncomputable def term (a : Index U → K) (q : Fin t) (k : Fin (p+1)) := input b a q k * weight b q k
theorem term_expand (a : Index U → K) (q : Fin t) (k : Fin (p+1)) :
    term b a q k = ∑ i : ↥(active U q),if pack b q i=k then a i.val * gen U i.val q else 0 := by
  classical
  by_cases h : ∃ i : ↥(active U q),pack b q i=k
  · obtain ⟨i,rfl⟩ := h
    rw [sum_eq_single i]
    · simp [term,input,weight,pick_at]
    · intro j _ ne
      exact if_neg (fun eq => ne (pack_inj b q eq))
    · simp
  · have z : ∀ i : ↥(active U q),pack b q i≠k := fun i hi => h ⟨i,hi⟩
    simp [term,input,weight,pick,h,z]
theorem terms_sum (a : Index U → K) (q : Fin t) :
    ∑ k,term b a q k=synth U a q := by
  classical
  simp_rw [term_expand b a q]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  change ∑ i ∈ (active U q).attach,a i.val * gen U i.val q=_
  rw [sum_attach (active U q) (fun i => a i * gen U i q)]
  apply sum_subset (subset_univ _)
  intro i _ h
  have g := spec U i
  have z : gen U i q=0 := by
    by_cases lt : q < i.val
    · exact g.2.2.1 q lt
    · apply g.2.2.2
      by_contra! le
      exact h (mem_filter.mpr ⟨mem_univ _,le_of_not_gt lt,le⟩)
  simp [z]
noncomputable def acc (a : Index U → K) (q : Fin t) (n : ℕ) :=
  ∑ k : Fin (p+1),if k.val < n then term b a q k else 0
theorem acc_zero (a : Index U → K) (q : Fin t) : acc b a q 0=0 := by simp [acc]
theorem acc_step (a : Index U → K) (q : Fin t) (k : Fin (p+1)) :
    acc b a q (k.val+1)=acc b a q k.val+term b a q k := by
  classical
  have eq (j : Fin (p+1)) : (if j.val < k.val+1 then term b a q j else 0)=
      (if j.val < k.val then term b a q j else 0)+(if k=j then term b a q j else 0) := by
    by_cases same : k=j
    · subst j;simp
    · have ne : k.val≠j.val := fun e => same (Fin.ext e)
      by_cases lt : j.val < k.val <;> simp [same,lt,show (j.val < k.val+1) ↔ j.val < k.val by omega]
  unfold acc
  simp_rw [eq]
  rw [sum_add_distrib]
  simp
theorem acc_all (a : Index U → K) (q : Fin t) : acc b a q (p+1)=synth U a q := by
  unfold acc
  simp only [Fin.is_lt,ite_true]
  exact terms_sum b a q
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux
abbrev Color := ZMod 3
abbrev Tuple (r : ℕ) := Fin r → Color
def compatible {r : ℕ} (x y : Tuple r) := ∀ j,x j≠y j
def proper {r : ℕ} (f : Tuple r → Color) := ∀ x y, compatible x y → f x≠f y

lemma third_exists : ∀ a b : Color, ∃ c : Color, c≠a ∧ c≠b := by decide +kernel
lemma add_row {a b : Color} (h : a≠b) (x : Color) : x+a≠x+b := fun e => h (add_left_cancel e)
lemma adjacent_slices : ∀ f g : Color → Color,
    (∀ a b,a≠b → f a≠g b) → Function.Bijective f → g=f := by decide +kernel
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 20000 in
lemma triangle_slice : ∀ f g h : Color → Color,
    (∀ a b,a≠b → f a≠g b) → (∀ a b,a≠b → g a≠h b) → (∀ a b,a≠b → h a≠f b) →
    (∀ a,f a=f 0) ∨ Function.Bijective f := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem projection (r : ℕ) (f : Tuple r → Color) (legal : proper f) :
    ∃ i : Fin r, ∃ perm : Color ≃ Color, ∀ x,f x=perm (x i) := by
  classical
  induction r with
  | zero =>
    have bad := legal (fun _ => 0) (fun _ => 0) (fun j => j.elim0)
    exact (bad rfl).elim
  | succ r ih =>
    let row (x : Tuple r) (a : Color) := f (Fin.cons a x)
    have adj {x y : Tuple r} (h : compatible x y) :
        ∀ a b : Color,a≠b → row x a≠row y b := by
      intro a b ab
      apply legal
      unfold compatible
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ab
      · simpa using h i
    have homogeneous (x : Tuple r) : (∀ a,row x a=row x 0) ∨ Function.Bijective (row x) := by
      let y : Tuple r := fun i => x i+1
      let z : Tuple r := fun i => x i+2
      apply triangle_slice (row x) (row y) (row z)
      · exact adj (fun i => by simp [y])
      · exact adj (fun i => add_row (by decide : (1:Color)≠2) (x i))
      · exact adj (fun i => by simpa [z] using (show (2 : Color)≠0 by decide))
    by_cases ex : ∃ x, Function.Bijective (row x)
    · obtain ⟨x,hx⟩ := ex
      let perm := Equiv.ofBijective (row x) hx
      have equal (y : Tuple r) : row y=row x := by
        let z : Tuple r := fun i => (third_exists (x i) (y i)).choose
        have xz : compatible x z := fun i => ((third_exists (x i) (y i)).choose_spec.1).symm
        have zy : compatible z y := fun i => (third_exists (x i) (y i)).choose_spec.2
        have hz := adjacent_slices (row x) (row z) (adj xz) hx
        exact (adjacent_slices (row z) (row y) (adj zy) (hz ▸ hx)).trans hz
      refine ⟨0,perm,?_⟩
      intro u
      have e := congrFun (equal (Fin.tail u)) (u 0)
      simpa [row,perm] using e
    · have const (x : Tuple r) (a : Color) : row x a=row x 0 :=
        ((homogeneous x).resolve_right fun h => ex ⟨x,h⟩) a
      let g (x : Tuple r) := row x 0
      have hg : proper g := by
        intro x y xy
        have ne := adj xy 0 1 (by decide)
        rwa [const y 1] at ne
      obtain ⟨i,perm,hp⟩ := ih g hg
      refine ⟨i.succ,perm,?_⟩
      intro u
      have h := (const (Fin.tail u) (u 0)).trans (hp (Fin.tail u))
      simpa [row,Fin.tail] using h
end PEqualNP.Outside.L_pcx_680_aux

namespace PEqualNP.Outside.L_pcx_680_aux
abbrev GateIndex := Color × Color
abbrev Site := GateIndex → Color
def adjacent (a b : Site) := ∀ i,a i≠b i
def legalSite (h : Site → Color) := ∀ a b,adjacent a b → h a≠h b
def pinned (h : Site → Color) (v : Site) (z : Color) := ∀ b,adjacent v b → z≠h b
def constant (k : Color) : Site := fun _ => k
def pinL : Site := Prod.fst
def pinR : Site := Prod.snd
def applyGate (op : Color → Color → Color) : Site := fun i => op i.1 i.2
set_option synthInstance.maxHeartbeats 300000 in
theorem three_values : ∀ a b c d : Color, (a==b || a==c || d==b || d==c || b==c || a==d)=true := by decide +kernel
theorem unique_third (a b c d : Color) (bc : b≠c) (ab : a≠b) (ac : a≠c) (db : d≠b) (dc : d≠c) : a=d := by
  simpa [Bool.or_eq_true,ab,ac,db,dc,bc] using three_values a b c d
theorem pinned_iff {h : Site → Color} (ok : legalSite h) (v : Site) (z : Color) :
    pinned h v z ↔ z=h v := by
  constructor
  · intro hz
    let a : Site := fun i => v i + 1
    let b : Site := fun i => v i + 2
    have va : adjacent v a := fun i => by simp [a]
    have vb : adjacent v b := fun i => by simp [b];decide
    have ab : adjacent a b := fun i => add_row (by decide : (1:Color)≠2) _
    exact unique_third _ _ _ _ (ok _ _ ab) (hz _ va) (hz _ vb) (ok _ _ va) (ok _ _ vb)
  · rintro rfl q hq
    exact ok _ _ hq

theorem project_site (h : Site → Color) (ok : legalSite h) :
    ∃ i : GateIndex,∃ perm : Color ≃ Color,∀ x,h x=perm (x i) := by
  classical
  let e := Fintype.equivFin GateIndex
  let f (a : Tuple (Fintype.card GateIndex)) := h (fun i => a (e i))
  have good : proper f := fun a b ab => ok _ _ (fun j => ab (e j))
  obtain ⟨j,perm,hp⟩ := projection _ f good
  refine ⟨e.symm j,perm,fun x => ?_⟩
  simpa [f] using hp (fun k => x (e.symm k))

def coloring (pal : Color ≃ Color) (a b : Color) (z : Site) :=
  pal (z (pal.symm a,pal.symm b))
theorem coloring_legal (pal : Color ≃ Color) (a b : Color) : legalSite (coloring pal a b) :=
  fun _ _ h e => h _ (pal.injective e)
theorem recovered (h : Site → Color) (ok : legalSite h) (pal : Color ≃ Color) (a b : Color)
    (hp : ∀ k,pinned h (constant k) (pal k)) (hl : pinned h pinL a) (hr : pinned h pinR b) :
    h=coloring pal a b := by
  obtain ⟨⟨i,j⟩,q,hq⟩ := project_site h ok
  have pq : pal=q := Equiv.ext fun k => ((pinned_iff ok _ _).mp (hp k)).trans (hq (constant k))
  subst q
  have li : pal.symm a=i := (pal.symm_apply_eq).mpr (((pinned_iff ok _ _).mp hl).trans (hq _))
  have ri : pal.symm b=j := (pal.symm_apply_eq).mpr (((pinned_iff ok _ _).mp hr).trans (hq _))
  funext x
  simpa [coloring,li,ri] using hq x

theorem gate_iff (op : Color → Color → Color) (pal : Color ≃ Color) (a b c : Color) :
    (∃! h : Site → Color, legalSite h ∧ (∀ k,pinned h (constant k) (pal k)) ∧
      pinned h pinL a ∧ pinned h pinR b ∧ pinned h (applyGate op) c) ↔
      c=pal (op (pal.symm a) (pal.symm b)) := by
  constructor
  · rintro ⟨h,⟨ok,hp,ha,hb,hc⟩,_⟩
    have out := (pinned_iff ok _ _).mp hc
    rw [recovered h ok pal a b hp ha hb] at out
    exact out
  · rintro rfl
    have ok := coloring_legal pal a b
    refine ⟨coloring pal a b,⟨ok,?_,?_,?_,?_⟩,?_⟩
    · intro k
      exact (pinned_iff ok _ _).mpr rfl
    · exact (pinned_iff ok _ _).mpr (pal.apply_symm_apply a).symm
    · exact (pinned_iff ok _ _).mpr (pal.apply_symm_apply b).symm
    · exact (pinned_iff ok _ _).mpr rfl
    · rintro h ⟨hv,hp,ha,hb,_⟩
      exact recovered h hv pal a b hp ha hb
end PEqualNP.Outside.L_pcx_680_aux

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p : ℕ} {U : Submodule K (Word t)}
abbrev Stage (t p : ℕ) := Fin t × Fin (p+1)
abbrev Hidden (U : Submodule K (Word t)) (p : ℕ) := Color ⊕ (Index U ⊕ ((Fin t × Fin p) ⊕ (Stage t p × Site)))
abbrev Vertex (U : Submodule K (Word t)) (p : ℕ) := Fin t ⊕ Hidden U p
def palV (c : Color) : Vertex U p := .inr (.inl c)
def coefV (i : Index U) : Vertex U p := .inr (.inr (.inl i))
def wireV (j : Fin t) (k : Fin p) : Vertex U p := .inr (.inr (.inr (.inl (j,k))))
def siteV (g : Stage t p) (s : Site) : Vertex U p := .inr (.inr (.inr (.inr (g,s))))
def leftV (g : Stage t p) : Vertex U p :=
  if h : 0 < g.2.val then wireV g.1 ⟨g.2.val-1,by have := g.2.isLt;omega⟩ else palV 0
def outV (g : Stage t p) : Vertex U p :=
  if h : g.2.val < p then wireV g.1 ⟨g.2.val,h⟩ else .inl g.1
variable (b : CutBound U p)
noncomputable def rightV (g : Stage t p) : Vertex U p :=
  (pick b g.1 g.2).elim (palV 0) coefV
noncomputable def operation (g : Stage t p) (a c : K) := a+c*weight b g.1 g.2
inductive Link : Vertex U p → Vertex U p → Prop
  | palette (a c : Color) (diff : a≠c) : Link (palV a) (palV c)
  | localEdge (g : Stage t p) (a c : Site) (edge : adjacent a c) : Link (siteV g a) (siteV g c)
  | fixPal (g : Stage t p) (c : Color) (a : Site) (edge : adjacent (constant c) a) : Link (palV c) (siteV g a)
  | left (g : Stage t p) (a : Site) (edge : adjacent pinL a) : Link (leftV g) (siteV g a)
  | right (g : Stage t p) (a : Site) (edge : adjacent pinR a) : Link (rightV b g) (siteV g a)
  | out (g : Stage t p) (a : Site) (edge : adjacent (applyGate (operation b g)) a) : Link (outV g) (siteV g a)
theorem link_ne {v w} (h : Link b v w) : v≠w := by
  cases h with
  | palette a c diff => simpa [palV] using diff
  | localEdge g a c edge =>
    intro eq
    have ac : a=c := by simpa [siteV] using eq
    exact edge (0,0) (congrFun ac _)
  | fixPal => simp [palV,siteV]
  | left g a _ => unfold leftV;split <;> simp [wireV,palV,siteV]
  | right g a _ => cases h : pick b g.1 g.2 <;> simp [rightV,h,palV,coefV,siteV]
  | out g a _ => unfold outV;split <;> simp [wireV,siteV]
def graph : SimpleGraph (Vertex U p) where
  Adj v w := Link b v w ∨ Link b w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => link_ne b e rfl) (fun e => link_ne b e rfl)⟩
def valid (c : Vertex U p → Color) := ∀ v w,(graph b).Adj v w → c v≠c w
structure Laws (c : Vertex U p → Color) : Prop where
  triangle : Function.Injective (fun k => c (palV k))
  localOK : ∀ g,legalSite (fun s => c (siteV g s))
  paletteOK : ∀ g k,pinned (fun s => c (siteV g s)) (constant k) (c (palV k))
  leftOK : ∀ g,pinned (fun s => c (siteV g s)) pinL (c (leftV g))
  rightOK : ∀ g,pinned (fun s => c (siteV g s)) pinR (c (rightV b g))
  outOK : ∀ g,pinned (fun s => c (siteV g s)) (applyGate (operation b g)) (c (outV g))
theorem valid_iff (c : Vertex U p → Color) : valid b c ↔ Laws b c := by
  constructor
  · intro h
    refine ⟨fun {i j} e => ?_,fun g a d ad => h _ _ (.inl (.localEdge g a d ad)),
      fun g k s e => h _ _ (.inl (.fixPal g k s e)),fun g s e => h _ _ (.inl (.left g s e)),
      fun g s e => h _ _ (.inl (.right g s e)),fun g s e => h _ _ (.inl (.out g s e))⟩
    by_contra ne
    exact h _ _ (.inl (.palette i j ne)) e
  · intro h
    have one {v w} (e : Link b v w) : c v≠c w := by
      cases e with
      | palette a d ne => exact fun eq => ne (h.triangle eq)
      | localEdge g a d ad => exact h.localOK g a d ad
      | fixPal g k s e => exact h.paletteOK g k s e
      | left g s e => exact h.leftOK g s e
      | right g s e => exact h.rightOK g s e
      | out g s e => exact h.outOK g s e
    exact fun _ _ h => h.elim one (fun e => (one e).symm)
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p : ℕ} {U : Submodule K (Word t)} (b : CutBound U p)
noncomputable def paint (e : Color ≃ Color) (a : Index U → K) : Vertex U p → Color
  | .inl q => e (synth U a q)
  | .inr (.inl k) => e k
  | .inr (.inr (.inl i)) => e (a i)
  | .inr (.inr (.inr (.inl (q,k)))) => e (acc b a q (k.val+1))
  | .inr (.inr (.inr (.inr ((q,k),s)))) => e (s (acc b a q k.val,input b a q k))
theorem paint_left (e : Color ≃ Color) (a : Index U → K) (g : Stage t p) :
    paint b e a (leftV g)=e (acc b a g.1 g.2.val) := by
  unfold leftV
  split
  next h => change e (acc b a g.1 (g.2.val-1+1))=_;rw [Nat.sub_add_cancel h]
  next h =>
    have z : g.2.val=0 := by omega
    simp [palV,paint,z,acc_zero]
theorem paint_right (e : Color ≃ Color) (a : Index U → K) (g : Stage t p) :
    paint b e a (rightV b g)=e (input b a g.1 g.2) := by
  cases h : pick b g.1 g.2 <;> simp [rightV,input,h,palV,coefV,paint]
theorem paint_out (e : Color ≃ Color) (a : Index U → K) (g : Stage t p) :
    paint b e a (outV g)=e (acc b a g.1 (g.2.val+1)) := by
  unfold outV
  split
  · rfl
  next h =>
    have eq : g.2.val=p := by have := g.2.isLt;omega
    simp [paint,eq,acc_all]
theorem paint_valid (e : Color ≃ Color) (a : Index U → K) : valid b (paint b e a) := by
  apply (valid_iff ..).mpr
  have legal (g : Stage t p) : legalSite (fun s => paint b e a (siteV g s)) :=
    fun _ _ h eq => h _ (e.injective eq)
  refine ⟨e.injective,legal,?_,?_,?_,?_⟩
  · intro g k;exact (pinned_iff (legal g) _ _).mpr rfl
  · intro g;exact (pinned_iff (legal g) _ _).mpr (paint_left b e a g)
  · intro g;exact (pinned_iff (legal g) _ _).mpr (paint_right b e a g)
  · intro g
    apply (pinned_iff (legal g) _ _).mpr
    rw [paint_out,acc_step]
    rfl
noncomputable def paletteOf (c : Vertex U p → Color) (h : valid b c) : Color ≃ Color :=
  Equiv.ofBijective (fun k => c (palV k)) ((valid_iff b c).mp h).triangle.bijective_of_finite
theorem classify (c : Vertex U p → Color) (h : valid b c) :
    ∃ (e : Color ≃ Color) (a : Index U → K), c=paint b e a := by
  let e := paletteOf b c h
  let a (i : Index U) := e.symm (c (coefV i))
  have laws := (valid_iff b c).mp h
  have right (g : Stage t p) : c (rightV b g)=e (input b a g.1 g.2) := by
    cases he : pick b g.1 g.2 with
    | none => simp [rightV,input,he];rfl
    | some i => simp [rightV,input,he,a]
  have loc (g : Stage t p) :
      (fun s => c (siteV g s))=coloring e (c (leftV g)) (c (rightV b g)) :=
    recovered _ (laws.localOK g) e _ _ (laws.paletteOK g) (laws.leftOK g) (laws.rightOK g)
  have step (g : Stage t p) (hl : c (leftV g)=e (acc b a g.1 g.2.val)) :
      c (outV g)=e (acc b a g.1 (g.2.val+1)) := by
    have pin := (pinned_iff (laws.localOK g) _ _).mp (laws.outOK g)
    have val := congrFun (loc g) (applyGate (operation b g))
    rw [hl,right] at val
    simpa [coloring,applyGate,operation,term,acc_step] using pin.trans val
  have run (q : Fin t) (k : Fin (p+1)) : c (leftV (q,k))=e (acc b a q k.val) := by
    induction k using Fin.induction with
    | zero => simp [leftV,acc_zero];rfl
    | succ k ih =>
      have lk : (leftV (q,k.succ) : Vertex U p)=outV (q,k.castSucc) := by
        simp [leftV,outV,k.isLt]
      rw [lk]
      exact step (q,k.castSucc) ih
  refine ⟨e,a,?_⟩
  funext v
  rcases v with q|pal
  · have out := step (q,Fin.last p) (run q _)
    simpa [outV,paint,acc_all] using out
  rcases pal with k|v
  · rfl
  rcases v with i|v
  · exact (e.apply_symm_apply _).symm
  rcases v with ⟨q,k⟩|⟨⟨q,k⟩,s⟩
  · have out := step (q,k.castSucc) (run q _)
    simpa [outV,k.isLt,paint,wireV] using out
  · have val := congrFun (loc (q,k)) s
    rw [run q k,right] at val
    simpa [coloring,paint,siteV] using val
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p : ℕ} {U : Submodule K (Word t)} (b : CutBound U p)
theorem ternaryRelation : ∀ a b c : K,(a==b || a==c || b==c || c==a+(b-a)*2)=true := by decide +kernel
theorem ternaryCases : ∀ x : K,x=0 ∨ x=1 ∨ x=2 := by decide +kernel
theorem affine (e : K ≃ K) (x : K) : e x=e 0+(e 1-e 0)*x := by
  rcases ternaryCases x with rfl|rfl|rfl
  · simp
  · ring
  · have h₁ : e 0≠e 1 := e.injective.ne (by decide)
    have h₂ : e 0≠e 2 := e.injective.ne (by decide)
    have h₃ : e 1≠e 2 := e.injective.ne (by decide)
    simpa [Bool.or_eq_true,h₁,h₂,h₃] using ternaryRelation (e 0) (e 1) (e 2)
theorem perm_mem (ones : (fun _ : Fin t => (1:K))∈U) (e : K ≃ K) {x : Word t} (hx : x∈U) :
    (fun j => e (x j))∈U := by
  have eq : (fun j => e (x j)) = e 0 • (fun _ : Fin t => (1:K)) + (e 1-e 0) • x := by
    funext j
    simpa [Pi.smul_apply,smul_eq_mul] using affine e (x j)
  rw [eq]
  exact U.add_mem (U.smul_mem _ ones) (U.smul_mem _ hx)
noncomputable def extensions (x : Word t) : Finset (Hidden U p → K) :=
  univ.filter (fun y => valid b (Sum.elim x y))
theorem extension_count (ones : (fun _ : Fin t => (1:K))∈U) (x : Word t) :
    (extensions b x).card = if x∈U then 6 else 0 := by
  classical
  by_cases hx : x∈U
  · rw [if_pos hx]
    let coeff (e : K ≃ K) := (iso U).symm ⟨fun j => e.symm (x j),
      mem_filter.mpr ⟨mem_univ _,perm_mem ones e.symm hx⟩⟩
    have eval (e : K ≃ K) : synth U (coeff e)=fun j => e.symm (x j) :=
      congrArg Subtype.val ((iso U).apply_symm_apply _)
    let y (e : K ≃ K) (v : Hidden U p) := paint b e (coeff e) (.inr v)
    have full (e : K ≃ K) : Sum.elim x (y e)=paint b e (coeff e) := by
      funext v
      cases v with
      | inl j => change x j=e (synth U (coeff e) j);rw [eval];simp
      | inr => rfl
    let make (e : K ≃ K) : ↥(extensions b x) := ⟨y e,mem_filter.mpr ⟨mem_univ _,
      (full e).symm ▸ paint_valid b e (coeff e)⟩⟩
    have inj : Function.Injective make := by
      intro e f h
      apply Equiv.ext
      intro k
      exact congrFun (congrArg Subtype.val h) (.inl k)
    have onto : Function.Surjective make := by
      intro sol
      obtain ⟨e,a,he⟩ := classify b (Sum.elim x sol.val) (mem_filter.mp sol.property).2
      have same : coeff e=a := by
        apply synth_injective U
        funext j
        have eq : x j=e (synth U a j) := congrFun he (.inl j)
        rw [eval]
        exact (e.symm_apply_eq).mpr eq
      refine ⟨e,Subtype.ext (funext fun v => ?_)⟩
      change paint b e (coeff e) (.inr v)=sol.val v
      rw [same]
      exact (congrFun he (.inr v)).symm
    have card := (Fintype.card_congr (Equiv.ofBijective make ⟨inj,onto⟩)).symm
    simpa [Fintype.card_perm,ZMod.card,Nat.factorial] using card
  · rw [if_neg hx,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨e,a,h⟩ := classify b (Sum.elim x y) (mem_filter.mp hy).2
    have eq : x=fun j => e (synth U a j) := funext fun j => congrFun h (.inl j)
    exact hx (eq ▸ perm_mem ones e (synth_mem U a))
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p : ℕ} {U : Submodule K (Word t)}
abbrev Time (t p : ℕ) := Fin (t*(p+1)+1)
def stamp (g : Stage t p) := (finProdFinEquiv g).val
def now (g : Stage t p) : Time t p := (finProdFinEquiv g).castSucc
def mark (q : Fin t) : Time t p := now (q,Fin.last p)
theorem stamp_formula (q : Fin t) (k : Fin (p+1)) : stamp (q,k)=k.val+(p+1)*q.val := rfl
theorem stamp_inj : Function.Injective (@stamp t p) := fun _ _ eq => finProdFinEquiv.injective (Fin.ext eq)
theorem stamp_lt (g : Stage t p) : stamp g < t*(p+1) := (finProdFinEquiv g).isLt
theorem row_lt {q r : Fin t} (h : q < r) (k l : Fin (p+1)) : stamp (q,k) < stamp (r,l) := by
  have mul := Nat.mul_le_mul_left (p+1) (show q.val+1 ≤ r.val from h)
  rw [Nat.mul_succ] at mul
  have := k.isLt
  simp only [stamp_formula]
  omega
theorem same_le (q : Fin t) {k l : Fin (p+1)} (h : k ≤ l) : stamp (q,k) ≤ stamp (q,l) :=
  Nat.add_le_add_right h _
theorem block_le {q r : Fin t} (h : q ≤ r) (k : Fin (p+1)) : stamp (q,(0 : Fin (p+1))) ≤ stamp (r,k) := by
  rcases lt_or_eq_of_le h with lt|rfl
  · exact (row_lt lt _ _).le
  · exact same_le _ (Fin.zero_le _)
theorem le_block {q r : Fin t} (h : q ≤ r) (k : Fin (p+1)) : stamp (q,k) ≤ stamp (r,Fin.last p) := by
  rcases lt_or_eq_of_le h with lt|rfl
  · exact (row_lt lt _ _).le
  · exact same_le _ (Fin.le_last _)
noncomputable def bounds : Vertex U p → ℕ × ℕ
  | .inl q => (stamp (q,Fin.last p),stamp (q,Fin.last p))
  | .inr (.inl _) => (0,t*(p+1))
  | .inr (.inr (.inl i)) => (stamp (i.val,(0 : Fin (p+1))),stamp ((⟨finish U i,finish_lt U i⟩ : Fin t),Fin.last p))
  | .inr (.inr (.inr (.inl (q,k)))) => (stamp (q,k.castSucc),stamp (q,k.succ))
  | .inr (.inr (.inr (.inr (g,_)))) => (stamp g,stamp g)
noncomputable def bag (z : Time t p) : Finset (Vertex U p) :=
  univ.filter fun v => (bounds v).1 ≤ z.val ∧ z.val ≤ (bounds v).2
theorem in_bag (z : Time t p) (v : Vertex U p) : v∈bag z ↔ (bounds v).1 ≤ z.val ∧ z.val ≤ (bounds v).2 := by
  simp [bag]
theorem mem_pal (z : Time t p) (k : K) : (palV k : Vertex U p)∈bag z :=
  (in_bag ..).mpr ⟨Nat.zero_le _,by exact Nat.le_of_lt_succ z.isLt⟩
theorem mem_site (g : Stage t p) (s : Site) : (siteV g s : Vertex U p)∈bag (now g) :=
  (in_bag ..).mpr ⟨le_rfl,le_rfl⟩
theorem mem_coef (g : Stage t p) (i : Index U) : coefV i∈bag (now g) ↔ i∈active U g.1 := by
  rw [in_bag]
  change (stamp (i.val,(0 : Fin (p+1))) ≤ stamp g ∧ stamp g ≤ stamp ((⟨finish U i,finish_lt U i⟩ : Fin t),Fin.last p)) ↔ _
  simp only [active,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · by_contra! lt
      exact (not_lt_of_ge lo) (row_lt lt g.2 0)
    · by_contra! lt
      exact (not_lt_of_ge hi) (row_lt (q := (⟨finish U i,finish_lt U i⟩ : Fin t)) (r := g.1) lt _ g.2)
  · rintro ⟨lo,hi⟩
    exact ⟨block_le lo _,le_block (r := (⟨finish U i,finish_lt U i⟩ : Fin t)) hi _⟩
theorem mem_left (g : Stage t p) : (leftV g : Vertex U p)∈bag (now g) := by
  unfold leftV
  split
  next h =>
    apply (in_bag ..).mpr
    exact ⟨same_le _ (show g.2.val-1 ≤ g.2.val by omega),same_le _ (show g.2.val ≤ g.2.val-1+1 by omega)⟩
  next => exact mem_pal .. 
theorem mem_out (g : Stage t p) : (outV g : Vertex U p)∈bag (now g) := by
  unfold outV
  split
  next h =>
    apply (in_bag ..).mpr
    exact ⟨le_rfl,same_le _ (Nat.le_succ _)⟩
  next h =>
    have eq : g.2=Fin.last p := Fin.ext (by have := g.2.isLt;change g.2.val=p;omega)
    apply (in_bag ..).mpr
    change stamp (g.1,Fin.last p) ≤ stamp (g.1,g.2) ∧ stamp (g.1,g.2) ≤ stamp (g.1,Fin.last p)
    rw [eq];exact ⟨le_rfl,le_rfl⟩
theorem mem_right (b : CutBound U p) (g : Stage t p) : rightV b g∈bag (now g) := by
  cases h : pick b g.1 g.2 with
  | none => simpa [rightV,h] using (mem_pal (U := U) (now g) 0)
  | some i => simpa [rightV,h] using (mem_coef g i).mpr (pick_mem b h)
theorem vertices_covered (v : Vertex U p) : ∃ z,v∈bag z := by
  rcases v with q|pal
  · exact ⟨mark q,(in_bag ..).mpr ⟨le_rfl,le_rfl⟩⟩
  rcases pal with k|v
  · exact ⟨0,mem_pal _ k⟩
  rcases v with i|v
  · refine ⟨now (i.val,0),(mem_coef _ i).mpr (mem_filter.mpr ⟨mem_univ _,le_rfl,ordered U i⟩)⟩
  rcases v with ⟨q,k⟩|⟨g,s⟩
  · refine ⟨now (q,k.castSucc),(in_bag ..).mpr ⟨le_rfl,same_le _ (Nat.le_succ _)⟩⟩
  · exact ⟨now g,mem_site g s⟩
theorem edges_covered (b : CutBound U p) {v w} (edge : (graph b).Adj v w) :
    ∃ z,v∈bag z ∧ w∈bag z := by
  have f {v w} (h : Link b v w) : ∃ z,v∈bag z ∧ w∈bag z := by
    cases h with
    | palette => exact ⟨0,mem_pal ..,mem_pal ..⟩
    | localEdge g a c _ => exact ⟨now g,mem_site ..,mem_site ..⟩
    | fixPal g k s _ => exact ⟨now g,mem_pal ..,mem_site ..⟩
    | left g s _ => exact ⟨now g,mem_left g,mem_site ..⟩
    | right g s _ => exact ⟨now g,mem_right b g,mem_site ..⟩
    | out g s _ => exact ⟨now g,mem_out g,mem_site ..⟩
  rcases edge with h|h
  · exact f h
  · obtain ⟨z,hw,hv⟩ := f h;exact ⟨z,hv,hw⟩
theorem interval {i j k : Time t p} (ij : i ≤ j) (jk : j ≤ k) (v : Vertex U p) (hi : v∈bag i) (hk : v∈bag k) : v∈bag j :=
  (in_bag ..).mpr ⟨((in_bag ..).mp hi).1.trans ij,(show j.val ≤ k.val from jk).trans ((in_bag ..).mp hk).2⟩
theorem mark_strict : StrictMono (@mark t p) := fun _ _ h => row_lt h _ _
theorem terminal_mem (q : Fin t) (j : Time t p) : (Sum.inl q : Vertex U p)∈bag j ↔ j=mark q := by
  rw [in_bag]
  exact ⟨fun h => Fin.ext (le_antisymm h.2 h.1),fun e => e ▸ ⟨le_rfl,le_rfl⟩⟩
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p : ℕ} {U : Submodule K (Word t)}
noncomputable def pals : Finset (Vertex U p) := univ.image palV
noncomputable def pieces (g : Stage t p) : Finset (Vertex U p) :=
  pals ∪ (active U g.1).image coefV ∪ {.inl g.1} ∪ {leftV g,outV g} ∪ univ.image (siteV g)
theorem in_pieces (g : Stage t p) : (bag (now g) : Finset (Vertex U p))⊆pieces g := by
  classical
  intro v h
  simp only [pieces,mem_union,mem_insert,mem_singleton,mem_image,mem_univ,true_and]
  rcases v with q|pal
  · have eq := (terminal_mem q _).mp h
    have same := stamp_inj (show stamp g=stamp (q,Fin.last p) from congrArg (fun z : Time t p => z.val) eq)
    exact .inl (.inl (.inr (congrArg Sum.inl (congrArg Prod.fst same).symm)))
  rcases pal with k|v
  · exact .inl (.inl (.inl (.inl (mem_image.mpr ⟨k,mem_univ _,rfl⟩))))
  rcases v with i|v
  · exact .inl (.inl (.inl (.inr ⟨i,(mem_coef _ _).mp h,rfl⟩)))
  rcases v with ⟨q,k⟩|⟨g',s⟩
  · have hh := (in_bag ..).mp h
    change stamp (q,k.castSucc) ≤ stamp g ∧ stamp g ≤ stamp (q,k.succ) at hh
    have step : stamp (q,k.succ)=stamp (q,k.castSucc)+1 := by
      simp only [stamp_formula,Fin.val_succ,Fin.val_castSucc];omega
    have opts : stamp g=stamp (q,k.castSucc) ∨ stamp g=stamp (q,k.succ) := by omega
    apply Or.inl;apply Or.inr
    rcases opts with lo|hi
    · right;rw [stamp_inj lo];simp [outV,k.isLt,wireV]
    · left;rw [stamp_inj hi];simp [leftV,wireV]
  · have hh := (in_bag ..).mp h
    have same := stamp_inj (show stamp g'=stamp g from le_antisymm hh.1 hh.2)
    exact .inr ⟨s,same ▸ rfl⟩
theorem coords_card : Fintype.card Site=19683 := by simp [ZMod.card]
theorem pals_card : (pals (U := U) (p := p)).card ≤ 3 := by
  simpa [pals,ZMod.card] using (card_image_le (f := (palV : Color → Vertex U p)) (s := univ))
theorem piece_card (b : CutBound U p) (g : Stage t p) : (pieces (U := U) g).card ≤ p+19690 := by
  classical
  let A := (active U g.1).image (coefV (p := p))
  let T : Finset (Vertex U p) := {.inl g.1}
  let E : Finset (Vertex U p) := {leftV g,outV g}
  let S : Finset (Vertex U p) := univ.image (siteV g)
  have ac : A.card ≤ p+1 := card_image_le.trans (activeBound U b g.1)
  have tc : T.card=1 := card_singleton _
  have ec : E.card ≤ 2 := (card_insert_le ..).trans (by simp)
  have sc : S.card ≤ 19683 := card_image_le.trans (by rw [card_univ,coords_card])
  have pc := pals_card (U := U) (p := p)
  have h₁ := card_union_le (pals (U := U) (p := p)) A
  have h₂ := card_union_le (pals∪A) T
  have h₃ := card_union_le (pals∪A∪T) E
  have h₄ := card_union_le (pals∪A∪T∪E) S
  change (pals∪A∪T∪E∪S).card ≤ _
  omega
theorem sentinel (z : Time t p) (last : z.val=t*(p+1)) : (bag z : Finset (Vertex U p))⊆pals := by
  intro v h
  have upper := ((in_bag ..).mp h).2
  rw [last] at upper
  rcases v with q|pal
  · exact ((not_le_of_gt (stamp_lt (q,Fin.last p))) upper).elim
  rcases pal with k|v
  · exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  rcases v with i|v
  · exact ((not_le_of_gt (stamp_lt ((⟨finish U i,finish_lt U i⟩ : Fin t),Fin.last p))) upper).elim
  rcases v with ⟨q,k⟩|⟨g,s⟩
  · exact ((not_le_of_gt (stamp_lt (q,k.succ))) upper).elim
  · exact ((not_le_of_gt (stamp_lt g)) upper).elim
theorem bag_card (b : CutBound U p) (z : Time t p) : (bag z : Finset (Vertex U p)).card ≤ p+19690 := by
  by_cases lt : z.val < t*(p+1)
  · let i : Fin (t*(p+1)) := ⟨z.val,lt⟩
    let g : Stage t p := finProdFinEquiv.symm i
    have eq : z=now g := by
      apply Fin.ext
      exact (congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)).symm
    rw [eq];exact (card_le_card (in_pieces g)).trans (piece_card b g)
  · have le := (card_le_card (sentinel (U := U) z (by have := z.isLt;omega))).trans pals_card
    omega
theorem total_size : Fintype.card (Hidden U p)+(t*(p+1)+1) ≤ 20000*(t+1)*(p+1) := by
  classical
  have ci : Fintype.card (Index U) ≤ t := by
    simpa using Fintype.card_le_of_injective (fun i : Index U => i.val) Subtype.val_injective
  have size : Fintype.card (Hidden U p)=3+ (Fintype.card (Index U)+(t*p+t*(p+1)*19683)) := by
    simp [Hidden,Stage,Fintype.card_sum,Fintype.card_prod,coords_card,ZMod.card]
  rw [size]
  nlinarith
end PEqualNP.Outside.L_pcx_680_aux.Trellis

namespace PEqualNP.Outside.L_pcx_680_aux.Trellis
open Finset
open scoped Classical
variable {t p h : ℕ} {U : Submodule K (Word t)} (b : CutBound U p) (e : Hidden U p ≃ Fin h)
abbrev rename := Equiv.sumCongr (Equiv.refl (Fin t)) e
def newGraph : SimpleGraph (Fin t ⊕ Fin h) := (graph b).comap (rename e).symm
def newOK (x : Word t) (y : Fin h → K) := ∀ v w,(newGraph b e).Adj v w → Sum.elim x y v ≠ Sum.elim x y w
theorem changeOK (x : Word t) (y : Fin h → K) :
    newOK b e x y ↔ valid b (Sum.elim x (fun i => y (e i))) := by
  have col (v : Vertex U p) : Sum.elim x y (rename e v)=Sum.elim x (fun i => y (e i)) v := by cases v <;> rfl
  constructor
  · intro ok v w edge
    rw [←col,←col]
    apply ok
    simpa [newGraph] using edge
  · intro ok v w edge
    have ne := ok _ _ edge
    rw [←col,←col] at ne
    simpa using ne
theorem relabel_count (ones : (fun _ : Fin t => (1:K))∈U) (x : Word t) :
    (univ.filter (newOK b e x)).card=if x∈U then 6 else 0 := by
  classical
  let F := univ.filter (newOK b e x)
  let f (y : ↥F) : ↥(extensions b x) := ⟨fun i => y.val (e i),mem_filter.mpr
      ⟨mem_univ _,(changeOK b e x y.val).mp (mem_filter.mp y.property).2⟩⟩
  have inj : Function.Injective f := by
    intro y z eq
    apply Subtype.ext
    funext j
    have val := congrFun (congrArg Subtype.val eq) (e.symm j)
    simpa [f] using val
  have onto : Function.Surjective f := by
    intro z
    let y (j : Fin h) := z.val (e.symm j)
    have eq : (fun i => y (e i))=z.val := by funext i;simp [y]
    have good : newOK b e x y := (changeOK b e x y).mpr (eq.symm ▸ (mem_filter.mp z.property).2)
    exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,good⟩⟩,Subtype.ext eq⟩
  have card := Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  exact (show F.card=(extensions b x).card by simpa using card).trans (extension_count b ones x)
end PEqualNP.Outside.L_pcx_680_aux.Trellis

open PEqualNP.Outside.L_pcx_680_aux.Trellis

set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_pcx_680 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ t p : ℕ,
  let W := Fin t → ZMod 3
  ∀ (U : Submodule (ZMod 3) W), (fun _ => (1 : ZMod 3)) ∈ U →
    let words := Finset.univ.filter (fun x : W => x ∈ U)
    (∀ j : Fin (t+1),
      let left := words.filter (fun x => ∀ i, j.val ≤ i.val → x i = 0)
      let right := words.filter (fun x => ∀ i, i.val < j.val → x i = 0)
      words.card ≤ 3 ^ p * left.card * right.card) →
    ∃ (h m : ℕ) (G : SimpleGraph (Fin t ⊕ Fin h))
        (B : Fin m → Finset (Fin t ⊕ Fin h)) (mark : Fin t → Fin m),
      h + m ≤ C * (t+1) * (p+1) ∧
      (∀ j, (B j).card ≤ p+C) ∧
      (∀ v, ∃ j, v ∈ B j) ∧
      (∀ v w, G.Adj v w → ∃ j, v ∈ B j ∧ w ∈ B j) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
      StrictMono mark ∧ (∀ i j, (Sum.inl i) ∈ B j ↔ j = mark i) ∧
      ∀ x : W, (Finset.univ.filter (fun y : Fin h → ZMod 3 =>
        let c := Sum.elim x y
        ∀ v w, G.Adj v w → c v ≠ c w)).card = if x ∈ U then 6 else 0) := by
  classical
  refine ⟨20000,by decide,?_⟩
  intro t p W U ones words hyp
  have wordsEq : PEqualNP.Outside.L_pcx_680_aux.Trellis.words U=words := by
    ext x
    simp [words,PEqualNP.Outside.L_pcx_680_aux.Trellis.words]
  have b : CutBound U p := by
    intro j
    calc
      _ = words.card := congrArg Finset.card wordsEq
      _ ≤ _ := hyp j
      _ = _ := by
        apply congrArg₂ (fun l r : ℕ => 3^p*l*r)
        all_goals
          apply congrArg Finset.card
          ext x
          simp only [Finset.mem_filter,wordsEq]
  let h := Fintype.card (Hidden U p)
  let e : Hidden U p ≃ Fin h := Fintype.equivFin _
  let v := rename e
  let B (j : Time t p) := (bag j).map v.toEmbedding
  have mem (w : Fin t ⊕ Fin h) (j : Time t p) : w∈B j ↔ v.symm w∈bag j := by
    constructor
    · intro hw
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hw
      exact (show v.symm w=u from (v.symm_apply_eq).mpr eq.symm) ▸ hu
    · intro hw;exact Finset.mem_map.mpr ⟨_,hw,v.apply_symm_apply _⟩
  refine ⟨h,t*(p+1)+1,newGraph b e,B,mark,total_size,?_,?_,?_,?_,mark_strict,?_,?_⟩
  · intro j
    have bound := bag_card b j
    simpa only [B,Finset.card_map] using (show (bag j : Finset (Vertex U p)).card ≤ p+20000 by omega)
  · intro w
    obtain ⟨j,hw⟩ := vertices_covered (v.symm w)
    exact ⟨j,(mem ..).mpr hw⟩
  · intro w u hu
    obtain ⟨j,hw,hu'⟩ := edges_covered b hu
    exact ⟨j,(mem ..).mpr hw,(mem ..).mpr hu'⟩
  · intro i j k ij jk w hi hk
    exact (mem ..).mpr (interval ij jk _ ((mem ..).mp hi) ((mem ..).mp hk))
  · intro q j
    exact (mem (.inl q) j).trans (terminal_mem q j)
  · intro x
    refine Eq.trans ?_ (relabel_count b e ones x)
    apply congrArg Finset.card
    ext y
    simp [newOK]

