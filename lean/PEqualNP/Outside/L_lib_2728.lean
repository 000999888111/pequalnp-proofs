import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2728_aux

open Classical

theorem choose_bound (n k : Nat) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (3*n/k)^k := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have f := Real.pow_div_factorial_le_exp (k:ℝ) (show (0:ℝ) ≤ k by positivity) k
  rw [show Real.exp (k:ℝ) = Real.exp 1 ^ k by
    simp [← Real.exp_nat_mul]] at f
  have g := f.trans (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le k)
  calc
    _ ≤ (n:ℝ)^k / (k.factorial:ℝ) := by exact Nat.choose_le_pow_div k n
    _ = ((n:ℝ)/k)^k * ((k:ℝ)^k / (k.factorial:ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((n:ℝ)/k)^k * (3:ℝ)^k := mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem ratio_bound (n m k : Nat) (hm : 0 < m) (hmn : 3*n ≤ 4*m)
    (hk : 0 < k) (hkn : 2*k ≤ n) :
    (n.choose k : ℝ) * (m.choose k : ℝ) * ((k:ℝ)/m)^(10*k) ≤ (1/2:ℝ)^k := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have a : (n:ℝ)/m ≤ 4/3 := (div_le_iff₀ mp).mpr (by
    have h : 3*(n:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hmn
    linarith)
  have b : (k:ℝ)/m ≤ 2/3 := (div_le_iff₀ mp).mpr (by
    have h : 3*(n:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hmn
    have g : 2*(k:ℝ) ≤ n := by exact_mod_cast hkn
    linarith)
  have c : 9*((n:ℝ)/m)*((k:ℝ)/m)^8 ≤ 1/2 := calc
    _ ≤ 9*(4/3:ℝ)*(2/3:ℝ)^8 := by
      gcongr
    _ ≤ _ := by norm_num
  calc
    _ ≤ (3*(n:ℝ)/k)^k * (3*(m:ℝ)/k)^k * ((k:ℝ)/m)^(10*k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (choose_bound n k hk) (choose_bound m k hk) (by positivity) (by positivity)
    _ = (9*((n:ℝ)/m)*((k:ℝ)/m)^8)^k := by
      rw [pow_mul,← mul_pow,← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) c k

abbrev Sample (n m : Nat) := Fin n → Fin 10 → Fin m

noncomputable def badSet {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    Finset (Sample n m) := by
  classical
  exact Fintype.piFinset (fun i : Fin n =>
    if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T) else Finset.univ)

theorem card_badSet {n m : Nat} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (badSet S T).card = T.card^(10*S.card) * m^(10*(n-S.card)) := by
  classical
  unfold badSet
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card,Fintype.card_piFinset_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sdiff_eq_filter,
    Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin,← pow_mul,← pow_mul]

theorem half_sum (l : Nat) : (∑ j ∈ Finset.range l, (1/2:ℝ)^(j+1)) = 1-(1/2:ℝ)^l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

theorem geom_bound (l : Nat) :
    (∑ k ∈ Finset.Icc 1 l, (1/2:ℝ)^k) < 1 := by
  have eq : Finset.Icc 1 l = (Finset.range l).image Nat.succ := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h
      exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨j,h,rfl⟩
      omega
  rw [eq,Finset.sum_image (fun a _ b _ h => Nat.succ.inj h),half_sum]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1/2) l]

theorem expanding (n m : Nat) (hm : 0 < m) (hmn : 3*n ≤ 4*m) :
    ∃ a : Sample n m, ∀ S : Finset (Fin n), 2*S.card ≤ n →
      S.card ≤ (S.biUnion (fun i => Finset.univ.image (a i))).card := by
  classical
  let pairs (k : Nat) := (Finset.univ.powersetCard k : Finset (Finset (Fin n))) ×ˢ
    (Finset.univ.powersetCard k : Finset (Finset (Fin m)))
  let bad (k : Nat) := (pairs k).biUnion (fun p => badSet p.1 p.2)
  let allBad := (Finset.Icc 1 (n/2)).biUnion bad
  have ac : Fintype.card (Sample n m) = m^(10*n) := by
    simp [Sample,pow_mul]
  have hc (k : Nat) (hk : k∈Finset.Icc 1 (n/2)) :
      ((bad k).card : ℝ) ≤ (m:ℝ)^(10*n) * (1/2:ℝ)^k := by
    have kpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have kn : 2*k ≤ n := by have h := (Finset.mem_Icc.mp hk).2; omega
    have bound : (bad k).card ≤ n.choose k * m.choose k *
        (k^(10*k)*m^(10*(n-k))) := by
      unfold bad
      have h := Finset.card_biUnion_le_card_mul (pairs k) (fun p => badSet p.1 p.2)
        (k^(10*k)*m^(10*(n-k))) (by
          intro p hp
          obtain ⟨a,b⟩ := Finset.mem_product.mp hp
          rw [card_badSet,(Finset.mem_powersetCard.mp a).2,(Finset.mem_powersetCard.mp b).2])
      simpa [pairs,Finset.card_powersetCard] using h
    have e : (m:ℝ)^(10*n) = (m:ℝ)^(10*k) * (m:ℝ)^(10*(n-k)) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      _ ≤ (n.choose k : ℝ) * (m.choose k : ℝ) *
          ((k:ℝ)^(10*k)*(m:ℝ)^(10*(n-k))) := by exact_mod_cast bound
      _ = (m:ℝ)^(10*n) * ((n.choose k : ℝ) * (m.choose k : ℝ) * ((k:ℝ)/m)^(10*k)) := by
        rw [e,div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_bound n m k hm hmn kpos kn) (by positivity)
  have lt : allBad.card < Fintype.card (Sample n m) := by
    have mpos : (0:ℝ) < m := by exact_mod_cast hm
    rw [ac]
    have h : (allBad.card:ℝ) < (m:ℝ)^(10*n) := calc
      _ ≤ ∑ k ∈ Finset.Icc 1 (n/2), ((bad k).card:ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.Icc 1 (n/2)) (t := bad))
      _ ≤ ∑ k ∈ Finset.Icc 1 (n/2), (m:ℝ)^(10*n)*(1/2:ℝ)^k := Finset.sum_le_sum hc
      _ < _ := by
        rw [← Finset.mul_sum,← mul_one ((m:ℝ)^(10*n))]
        simpa only [mul_one] using mul_lt_mul_of_pos_left (geom_bound (n/2)) (pow_pos mpos (10*n))
    exact_mod_cast h
  obtain ⟨a,_,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show allBad.card < (Finset.univ : Finset (Sample n m)).card by simpa using lt)
  refine ⟨a,fun S hs => ?_⟩
  by_contra! fail
  let k := S.card
  let nbr := S.biUnion (fun i => Finset.univ.image (a i))
  have kn : k ≤ m := by omega
  have extend : k ≤ ((Finset.univ : Finset (Fin m)) \ nbr).card + nbr.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have h : nbr.card ≤ m := by simpa using Finset.card_le_univ nbr
    omega
  obtain ⟨extra,he,hec⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)) \ nbr)
    (n := k-nbr.card) (by omega)
  let T := extra ∪ nbr
  have dt : Disjoint extra nbr := Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (he hx)).2)
  have tc : T.card=k := by
    rw [Finset.card_union_of_disjoint dt,hec]
    change nbr.card < k at fail
    omega
  apply outside
  have hki : k ∈ Finset.Icc 1 (n/2) := Finset.mem_Icc.mpr (by dsimp [k] at *; omega)
  refine Finset.mem_biUnion.mpr ⟨k,hki,Finset.mem_biUnion.mpr ⟨(S,T),?_,?_⟩⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,tc⟩⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ S
    · simp only [ite_eq_left,hi]
      exact Fintype.mem_piFinset.mpr (fun j => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩))
    · simp [hi]

theorem matching {n m : Nat} (a : Sample n m)
    (ha : ∀ S : Finset (Fin n), 2*S.card ≤ n →
      S.card ≤ (S.biUnion (fun i => Finset.univ.image (a i))).card)
    (S : Finset (Fin n)) (hs : 2*S.card ≤ n) :
    ∃ f : S → Fin m, Function.Injective f ∧ ∀ i, ∃ j, f i = a i.val j := by
  classical
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : S => Finset.univ.image (a i.val))).mp (by
      intro D
      let E := D.image (fun i : S => i.val)
      have e : E.card=D.card := Finset.card_image_of_injective _ Subtype.val_injective
      have sub : E ⊆ S := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
        exact j.property
      rw [← e]
      exact (ha E (by have z := Finset.card_le_card sub; omega)).trans (Finset.card_le_card (by
        intro x hx
        obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)))
  exact ⟨f,hf,fun i => by simpa [Finset.mem_image,eq_comm] using hm i⟩

abbrev V (n : Nat) (M : Type) := Fin n ⊕ (M ⊕ Fin n)
abbrev E (W : Type) := W × W

abbrev src {n : Nat} {M : Type} (i : Fin n) : V n M := Sum.inl i
abbrev snk {n : Nat} {M : Type} (i : Fin n) : V n M := Sum.inr (Sum.inr i)
abbrev mid {n : Nat} {M : Type} (i : M) : V n M := Sum.inr (Sum.inl i)

theorem src_inj {n : Nat} {M : Type} : Function.Injective (@src n M) := by
  intro a b h
  exact Sum.inl.inj h

theorem snk_inj {n : Nat} {M : Type} : Function.Injective (@snk n M) := by
  intro a b h
  exact Sum.inr.inj (Sum.inr.inj h)

theorem mid_inj {n : Nat} {M : Type} : Function.Injective (@mid n M) := by
  intro a b h
  exact Sum.inl.inj (Sum.inr.inj h)

noncomputable def deg {W : Type} (p : E W → W) (F : Finset (E W)) (v : W) : Nat := by
  classical
  exact (F.filter (fun e => p e=v)).card

noncomputable abbrev inc {W : Type} := @deg W Prod.snd
noncomputable abbrev out {W : Type} := @deg W Prod.fst

noncomputable def bit {W : Type} (S : Finset W) (v : W) : Nat := by
  classical
  exact if v∈S then 1 else 0

def Flow {W : Type} (F : Finset (E W)) (S T : Finset W) : Prop :=
  ∀ v, inc F v ≤ 1 ∧ out F v ≤ 1 ∧ out F v + bit T v = inc F v + bit S v

def Boundary {n : Nat} {M : Type} (G : Finset (E (V n M))) : Prop :=
  ∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)

def Rank {W : Type} (G : Finset (E W)) (h : W → Nat) : Prop :=
  ∀ e ∈ G, h e.1 < h e.2

def Network (n u : Nat) : Prop :=
  ∃ G : Finset (E (V n (Fin u))), u+G.card ≤ 100*n ∧ Boundary G ∧
    (∃ h, Rank G h) ∧ ∀ S T : Finset (Fin n), S.card=T.card →
      ∃ F ⊆ G, Flow F (S.image src) (T.image snk)

noncomputable def arcs {D W : Type} [DecidableEq W] (S : Finset D) (f g : D → W) : Finset (E W) := by
  exact S.image (fun i => (f i,g i))

theorem mem_arcs {D W : Type} [DecidableEq W] {S : Finset D} {f g : D → W} {e : E W} :
    e ∈ arcs S f g ↔ ∃ i∈S, (f i,g i)=e := by
  classical
  exact Finset.mem_image

theorem card_arcs_le {D W : Type} [DecidableEq W] (S : Finset D) (f g : D → W) :
    (arcs S f g).card ≤ S.card := by
  classical
  exact Finset.card_image_le

theorem bit_bound {W : Type} (S : Finset W) (v : W) : bit S v ≤ 1 := by
  classical
  simp only [bit]
  split <;> omega

theorem deg_zero {W : Type} (p : E W → W) (F : Finset (E W)) (v : W)
    (h : ∀ e∈F, p e ≠ v) : deg p F v = 0 := by
  classical
  rw [deg,Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr h

theorem deg_union {W : Type} [DecidableEq W] (p : E W → W) {F G : Finset (E W)} (h : Disjoint F G) (v : W) :
    deg p (F∪G) v = deg p F v + deg p G v := by
  classical
  simp only [deg,Finset.filter_union]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro e hf hg
  exact Finset.disjoint_left.mp h
    (@Finset.mem_filter _ _ (fun a => Classical.propDecidable (p a=v)) _ _ |>.mp hf).1
    (@Finset.mem_filter _ _ (fun a => Classical.propDecidable (p a=v)) _ _ |>.mp hg).1

theorem card_fiber {D W : Type} [DecidableEq W] (S : Finset D) (f : D→W) (hf : Function.Injective f)
    (v : W) : (S.filter (fun i => f i=v)).card = bit (S.image f) v := by
  classical
  by_cases hv : v∈S.image f
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have eq : S.filter (fun j => f j=f i) = {i} := by
      ext j
      simp only [Finset.mem_filter,hf.eq_iff,Finset.mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ hi,h⟩⟩
    simp [eq,bit,hv]
  · have z : S.filter (fun j => f j=v) = ∅ := Finset.filter_eq_empty_iff.mpr (fun j hj he =>
      hv (Finset.mem_image.mpr ⟨j,hj,he⟩))
    simp [bit,hv,z]

theorem out_arcs {D W : Type} [DecidableEq W] (S : Finset D) (f g : D→W)
    (hf : Function.Injective f) (v : W) :
    out (arcs S f g) v = bit (S.image f) v := by
  classical
  simp only [deg,arcs,Finset.filter_image]
  rw [Finset.card_image_of_injective _ (fun a b h => hf (congrArg Prod.fst h))]
  exact card_fiber S f hf v

theorem inc_arcs {D W : Type} [DecidableEq W] (S : Finset D) (f g : D→W)
    (hg : Function.Injective g) (v : W) :
    inc (arcs S f g) v = bit (S.image g) v := by
  classical
  simp only [deg,arcs,Finset.filter_image]
  rw [Finset.card_image_of_injective _ (fun a b h => hg (congrArg Prod.snd h))]
  exact card_fiber S g hg v

theorem bit_image {D W : Type} [DecidableEq W] (S : Finset D) (f : D→W) (hf : Function.Injective f) (x : D) :
    bit (S.image f) (f x) = bit S x := by
  classical
  simp [bit,hf.eq_iff,Finset.mem_image]

theorem bit_off {D W : Type} [DecidableEq W] (S : Finset D) (f : D→W) (v : W) (h : ∀ i, f i ≠ v) :
    bit (S.image f) v = 0 := by
  classical
  unfold bit
  have hn : v ∉ S.image f := fun hv => by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hv
    exact h i he
  simp [hn]

theorem image_subtype {D W : Type} [DecidableEq W] (S : Finset D) (f : D→W) :
    (Finset.univ : Finset S).image (fun i => f i.val) = S.image f := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

theorem flow_arcs {D W : Type} [DecidableEq W] (S : Finset D) (f g : D→W)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Flow (arcs S f g) (S.image f) (S.image g) := by
  classical
  intro v
  rw [out_arcs S f g hf,inc_arcs S f g hg]
  exact ⟨bit_bound _ _,bit_bound _ _,Nat.add_comm _ _⟩

theorem eq_card_equiv {D : Type} {S T : Finset D} (h : S.card=T.card) : Nonempty (S ≃ T) := by
  classical
  exact ⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h)⟩

theorem small (n : Nat) (hn : n ≤ 100) : ∃ u, Network n u := by
  classical
  let M := Fin 0
  let G : Finset (E (V n M)) :=
    arcs (Finset.univ : Finset (Fin n × Fin n)) (fun p => src p.1) (fun p => snk p.2)
  refine ⟨0,G,?_,?_,?_,?_⟩
  · have b := card_arcs_le (Finset.univ : Finset (Fin n × Fin n))
      (fun p => @src n M p.1) (fun p => @snk n M p.2)
    have c : G.card ≤ n*n := by simpa [G] using b
    simpa only [Nat.zero_add] using c.trans (Nat.mul_le_mul_right n hn)
  · intro e he
    obtain ⟨p,_,rfl⟩ := mem_arcs.mp he
    simp [src,snk]
  · refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),?_⟩
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_arcs.mp he
    exact Nat.zero_lt_one
  · intro S T eq
    obtain ⟨e⟩ := eq_card_equiv eq
    let f : S → V n M := fun i => src i.val
    let g : S → V n M := fun i => snk (e i).val
    let U : Finset S := Finset.univ
    refine ⟨arcs U f g,?_,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
      exact mem_arcs.mpr ⟨(i.val,(e i).val),Finset.mem_univ _,rfl⟩
    · have a : U.image f = S.image src := image_subtype _ _
      have b : U.image g = T.image snk := by
        ext v
        constructor
        · intro hv
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_image.mpr ⟨(e i).val,(e i).property,rfl⟩
        · intro hv
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_image.mpr ⟨e.symm ⟨j,hj⟩,Finset.mem_univ _,by simp [g]⟩
      rw [← a,← b]
      exact flow_arcs _ _ _ (src_inj.comp Subtype.val_injective)
        (snk_inj.comp (Subtype.val_injective.comp e.injective))

noncomputable def liftEdges {A B : Type} [DecidableEq B] (f : A→B) (G : Finset (E A)) : Finset (E B) :=
  G.image (fun e => (f e.1,f e.2))

theorem mem_lift {A B : Type} [DecidableEq B] {f : A→B} {G : Finset (E A)} {v : E B} :
    v∈liftEdges f G ↔ ∃ e∈G, (f e.1,f e.2)=v := Finset.mem_image

theorem lift_subset {A B : Type} [DecidableEq B] (f : A→B) {F G : Finset (E A)} (h : F⊆G) :
    liftEdges f F⊆liftEdges f G := Finset.image_subset_image h

theorem lift_card {A B : Type} [DecidableEq B] (f : A→B) (G : Finset (E A)) :
    (liftEdges f G).card ≤ G.card := Finset.card_image_le

theorem lift_out {A B : Type} [DecidableEq B] (f : A→B) (hf : Function.Injective f) (G : Finset (E A)) (v : A) :
    out (liftEdges f G) (f v) = out G v := by
  simp only [out,deg,liftEdges,Finset.filter_image,hf.eq_iff]
  exact Finset.card_image_of_injective _ (fun e e' h => Prod.ext
    (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h)))

theorem lift_inc {A B : Type} [DecidableEq B] (f : A→B) (hf : Function.Injective f) (G : Finset (E A)) (v : A) :
    inc (liftEdges f G) (f v) = inc G v := by
  simp only [inc,deg,liftEdges,Finset.filter_image,hf.eq_iff]
  exact Finset.card_image_of_injective _ (fun e e' h => Prod.ext
    (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h)))

theorem lift_off {A B : Type} [DecidableEq B] (f : A→B) (G : Finset (E A)) (v : B) (hv : ∀ a, f a ≠ v) :
    inc (liftEdges f G) v = 0 ∧ out (liftEdges f G) v = 0 := by
  constructor <;> apply deg_zero <;> intro e he <;>
    obtain ⟨z,_,rfl⟩ := mem_lift.mp he
  · exact hv z.2
  · exact hv z.1

theorem flow_lift {A B : Type} [DecidableEq B] (f : A ≃ B) {G : Finset (E A)} {S T : Finset A} (h : Flow G S T) :
    Flow (liftEdges f G) (S.image f) (T.image f) := by
  intro v
  obtain ⟨x,rfl⟩ := f.surjective v
  rw [lift_inc f f.injective,lift_out f f.injective,bit_image _ f f.injective,bit_image _ f f.injective]
  exact h x

theorem boundary_inc {n : Nat} {M : Type} {F G : Finset (E (V n M))}
    (b : Boundary G) (h : F⊆G) (i : Fin n) : inc F (src i)=0 :=
  deg_zero _ _ _ (fun e he => (b e (h he)).1 i)

theorem boundary_out {n : Nat} {M : Type} {F G : Finset (E (V n M))}
    (b : Boundary G) (h : F⊆G) (i : Fin n) : out F (snk i)=0 :=
  deg_zero _ _ _ (fun e he => (b e (h he)).2 i)

def vtag {n : Nat} {M : Type} : V n M→Nat := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

def etag {n : Nat} {M : Type} (e : E (V n M)) : Nat := 3*vtag e.1+vtag e.2

theorem deg_four {W : Type} [DecidableEq W] (c : E W→Nat) {A B C D : Finset (E W)}
    (ha : ∀ e∈A,c e=2) (hb : ∀ e∈B,c e=1)
    (hc : ∀ e∈C,c e=4) (hd : ∀ e∈D,c e=5) (p : E W→W) (v : W) :
    deg p (A∪B∪C∪D) v = deg p A v + deg p B v + deg p C v + deg p D v := by
  have d₁ : Disjoint A B := Finset.disjoint_left.mpr (fun e h h' => by
    have a := ha e h
    have b := hb e h'
    omega)
  have d₂ : Disjoint (A∪B) C := Finset.disjoint_left.mpr (fun e h h' => by
    have a := hc e h'
    rcases Finset.mem_union.mp h with h|h
    · have b := ha e h
      omega
    · have b := hb e h
      omega)
  have d₃ : Disjoint (A∪B∪C) D := Finset.disjoint_left.mpr (fun e h h' => by
    have a := hd e h'
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · have b := ha e h
        omega
      · have b := hb e h
        omega
    · have b := hc e h
      omega)
  rw [deg_union p d₃,deg_union p d₂,deg_union p d₁]

theorem split_bit {W : Type} [DecidableEq W] (S T : Finset W) (v : W) :
    bit (S∩T) v + bit (S \ T) v = bit S v := by
  classical
  by_cases a : v∈S <;> by_cases b : v∈T <;> simp [bit,a,b]

theorem split_bit_right {W : Type} [DecidableEq W] (S T : Finset W) (v : W) :
    bit (S∩T) v + bit (T \ S) v = bit T v := by
  rw [Finset.inter_comm,split_bit]

theorem add_bit_bound {W : Type} (A : Finset W) (v : W) (b : Nat)
    (hb : b ≤ 1) (hz : v∈A → b=0) : bit A v+b ≤ 1 := by
  classical
  by_cases h : v∈A
  · simp [bit,h,hz h]
  · simpa [bit,h] using hb

theorem splice_flow {n m u : Nat} {G F : Finset (E (V m (Fin u)))} (b : Boundary G) (hF : F⊆G)
    (S T : Finset (Fin n)) (f : ↥(S \ T)→Fin m) (g : ↥(T \ S)→Fin m)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Flow F ((Finset.univ.image f).image src) ((Finset.univ.image g).image snk)) :
    let M := V m (Fin u)
    let A : Finset (E (V n M)) := arcs (S∩T) src snk
    let B : Finset (E (V n M)) := arcs Finset.univ (fun i => src i.val) (fun i => mid (src (f i)))
    let C : Finset (E (V n M)) := liftEdges mid F
    let D : Finset (E (V n M)) := arcs Finset.univ (fun i => mid (snk (g i))) (fun i => snk i.val)
    Flow (A∪B∪C∪D) (S.image src) (T.image snk) := by
  classical
  intro M A B C D
  have hi (v : V n M) : inc (A∪B∪C∪D) v =
      bit ((S∩T).image snk) v + bit (((Finset.univ.image f).image src).image mid) v +
        inc C v + bit ((T \ S).image snk) v := by
    simp only [inc]
    rw [deg_four etag (A:=A) (B:=B) (C:=C) (D:=D) (p:=Prod.snd) (v:=v)]
    · dsimp only [A,B,D]
      have aa := inc_arcs (S∩T) (@src n M) snk snk_inj v
      have bb := inc_arcs (Finset.univ : Finset ↥(S \ T)) (fun i => src i.val)
        (fun i => mid (src (f i))) (mid_inj.comp (src_inj.comp hf)) v
      have dd := inc_arcs (Finset.univ : Finset ↥(T \ S)) (fun i => mid (snk (g i)))
        (fun i => snk i.val) (snk_inj.comp Subtype.val_injective) v
      simp only [inc] at aa bb dd
      rw [aa,bb,dd,image_subtype]
      simp only [Finset.image_image,Function.comp_def]
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_arcs.mp he
      rfl
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_arcs.mp he
      rfl
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_lift.mp he
      rfl
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_arcs.mp he
      rfl
  have ho (v : V n M) : out (A∪B∪C∪D) v =
      bit ((S∩T).image src) v + bit ((S \ T).image src) v +
        out C v + bit (((Finset.univ.image g).image snk).image mid) v := by
    simp only [out]
    rw [deg_four etag (A:=A) (B:=B) (C:=C) (D:=D) (p:=Prod.fst) (v:=v)]
    · dsimp only [A,B,D]
      have aa := out_arcs (S∩T) (@src n M) snk src_inj v
      have bb := out_arcs (Finset.univ : Finset ↥(S \ T)) (fun i => src i.val)
        (fun i => mid (src (f i))) (src_inj.comp Subtype.val_injective) v
      have dd := out_arcs (Finset.univ : Finset ↥(T \ S)) (fun i => mid (snk (g i)))
        (fun i => snk i.val) (mid_inj.comp (snk_inj.comp hg)) v
      simp only [out] at aa bb dd
      rw [aa,bb,dd,image_subtype]
      simp only [Finset.image_image,Function.comp_def]
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_arcs.mp he
      rfl
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_arcs.mp he
      rfl
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_lift.mp he
      rfl
    · intro e he
      obtain ⟨_,_,rfl⟩ := mem_arcs.mp he
      rfl
  have snk_src (i j : Fin n) : (@snk n M i) ≠ src j := by simp [src,snk]
  have mid_src (x : M) (j : Fin n) : mid x ≠ src j := by simp [src,mid]
  have mid_snk (x : M) (j : Fin n) : mid x ≠ snk j := by simp [snk,mid]
  intro v
  rw [hi,ho]
  dsimp only [C]
  rcases v with i | x | i
  · have ⟨zi,zo⟩ := lift_off (@mid n M) F (src i) (fun x => mid_src x i)
    rw [zi,zo,bit_off _ _ _ (fun j => snk_src j i),bit_off _ _ _ (fun j => snk_src j i),
      bit_off _ _ _ (fun j => snk_src j i),bit_off _ _ _ (fun x => mid_src x i),
      bit_off _ _ _ (fun x => mid_src x i)]
    simp only [bit_image _ _ src_inj,Nat.add_zero,Nat.zero_add]
    rw [split_bit]
    exact ⟨Nat.zero_le _,bit_bound _ _,rfl⟩
  · rw [lift_inc _ mid_inj,lift_out _ mid_inj,
      bit_off _ _ _ (fun j => (mid_snk x j).symm),bit_off _ _ _ (fun j => (mid_snk x j).symm),
      bit_off _ _ _ (fun j => (mid_snk x j).symm),
      bit_off _ _ _ (fun j => (mid_src x j).symm),bit_off _ _ _ (fun j => (mid_src x j).symm),
      bit_off _ _ _ (fun j => (mid_src x j).symm)]
    simp only [Nat.add_zero,Nat.zero_add,bit_image _ _ mid_inj]
    have ⟨a,c,d⟩ := h x
    refine ⟨add_bit_bound _ _ _ a ?_,?_,?_⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact boundary_inc b hF i
    · rw [Nat.add_comm]
      apply add_bit_bound _ _ _ c
      intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact boundary_out b hF i
    · omega
  · have ⟨zi,zo⟩ := lift_off (@mid n M) F (snk i) (fun x => mid_snk x i)
    rw [zi,zo,bit_off _ _ _ (fun j => (snk_src i j).symm),bit_off _ _ _ (fun j => (snk_src i j).symm),
      bit_off _ _ _ (fun j => (snk_src i j).symm),bit_off _ _ _ (fun x => mid_snk x i),
      bit_off _ _ _ (fun x => mid_snk x i)]
    simp only [bit_image _ _ snk_inj,Nat.add_zero,Nat.zero_add]
    rw [split_bit_right]
    exact ⟨bit_bound _ _,Nat.zero_le _,rfl⟩

theorem router_step {n m u : Nat} (cost : m+(u+m)+21*n+100*m ≤ u+100*n)
    (shrink : 3*n ≤ 4*m) (mp : 0 < m) (old : Network m u) :
    ∃ v, Network n v := by
  classical
  obtain ⟨K,kc,kb,⟨rank,kr⟩,kh⟩ := old
  obtain ⟨a,ha⟩ := expanding n m mp shrink
  let M := V m (Fin u)
  let U : Finset (Fin n) := Finset.univ
  let Z : Finset (Fin n × Fin 10) := Finset.univ
  let A : Finset (E (V n M)) := arcs U src snk
  let B : Finset (E (V n M)) := arcs Z (fun p => src p.1) (fun p => mid (src (a p.1 p.2)))
  let C := liftEdges (@mid n M) K
  let D : Finset (E (V n M)) := arcs Z (fun p => mid (snk (a p.1 p.2))) (fun p => snk p.1)
  let H := A∪B∪C∪D
  let eM : M ≃ Fin (m+(u+m)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let e : V n M ≃ V n (Fin (m+(u+m))) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr eM (Equiv.refl _))
  have es (i : Fin n) : e (src i)=src i := rfl
  have et (i : Fin n) : e (snk i)=snk i := rfl
  have hb : Boundary H := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · rcases Finset.mem_union.mp hv with hv|hv
      · rcases Finset.mem_union.mp hv with hv|hv
        · obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
          simp [src,snk]
        · obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
          simp [src,snk,mid]
      · obtain ⟨i,_,rfl⟩ := mem_lift.mp hv
        simp [src,snk,mid]
    · obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
      simp [src,snk,mid]
  let top := (Finset.univ.image rank).sup id + 2
  have bt (x : M) : rank x + 1 < top := by
    have hh := Finset.le_sup (f := fun j : Nat => j)
      (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩ :
        rank x ∈ Finset.univ.image rank)
    change rank x + 1 < (Finset.univ.image rank).sup (fun j : Nat => j) + 2
    change rank x ≤ (Finset.univ.image rank).sup (fun j : Nat => j) at hh
    omega
  let ht : V n M → Nat := Sum.elim (fun _ => 0)
    (Sum.elim (fun x => rank x+1) (fun _ => top))
  have hr : Rank H ht := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · rcases Finset.mem_union.mp hv with hv|hv
      · rcases Finset.mem_union.mp hv with hv|hv
        · obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
          change 0 < top
          dsimp [top]
          omega
        · obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
          exact Nat.succ_pos _
      · obtain ⟨edge,hedge,rfl⟩ := mem_lift.mp hv
        exact Nat.succ_lt_succ (kr edge hedge)
    · obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
      exact bt _
  have ca : A.card ≤ n := by simpa [A,U] using card_arcs_le U (@src n M) (@snk n M)
  have cb : B.card ≤ n*10 := by
    simpa [B,Z] using card_arcs_le Z (fun p => @src n M p.1) (fun p => mid (src (a p.1 p.2)))
  have cc : C.card ≤ K.card := lift_card _ _
  have cd : D.card ≤ n*10 := by
    simpa [D,Z] using card_arcs_le Z (fun p => mid (snk (a p.1 p.2))) (fun p => @snk n M p.1)
  have cH : H.card ≤ 21*n+K.card := by
    have h₁ : (A∪B).card ≤ A.card+B.card := Finset.card_union_le _ _
    have h₂ : (A∪B∪C).card ≤ (A∪B).card+C.card := Finset.card_union_le _ _
    have h₃ : H.card ≤ (A∪B∪C).card+D.card := Finset.card_union_le _ _
    omega
  refine ⟨m+(u+m),liftEdges e H,?_,?_,?_,?_⟩
  · have q := lift_card e H
    omega
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_lift.mp hv
    exact ⟨fun i hi => (hb z hz).1 i (e.injective (hi.trans (es i).symm)),
      fun i hi => (hb z hz).2 i (e.injective (hi.trans (et i).symm))⟩
  · refine ⟨ht ∘ e.symm,?_⟩
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_lift.mp hv
    simpa using hr z hz
  · intro S T same
    let X := S \ T
    let Y := T \ S
    have xy : X.card=Y.card := by
      dsimp only [X,Y]
      rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm T S,same]
    have dd : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
    have z : X.card+Y.card ≤ n := by
      rw [← Finset.card_union_of_disjoint dd]
      simpa using Finset.card_le_univ (X∪Y)
    obtain ⟨f,hf,af⟩ := matching a ha X (by omega)
    obtain ⟨g,hg,ag⟩ := matching a ha Y (by omega)
    have cz : (Finset.univ.image f).card=(Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ hf,Finset.card_image_of_injective _ hg]
      simpa only [Finset.card_univ,Fintype.card_coe] using xy
    obtain ⟨F,hF,flow⟩ := kh _ _ cz
    let A' : Finset (E (V n M)) := arcs (S∩T) src snk
    let B' : Finset (E (V n M)) := arcs Finset.univ (fun i => src i.val) (fun i => mid (src (f i)))
    let C' := liftEdges (@mid n M) F
    let D' : Finset (E (V n M)) := arcs Finset.univ (fun i => mid (snk (g i))) (fun i => snk i.val)
    have hA : A'⊆A := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
      exact mem_arcs.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hB : B'⊆B := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
      obtain ⟨j,hj⟩ := af i
      exact mem_arcs.mpr ⟨(i.val,j),Finset.mem_univ _,by simp [hj]⟩
    have hC : C'⊆C := lift_subset _ hF
    have hD : D'⊆D := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_arcs.mp hv
      obtain ⟨j,hj⟩ := ag i
      exact mem_arcs.mpr ⟨(i.val,j),Finset.mem_univ _,by simp [hj]⟩
    have all := splice_flow kb hF S T f g hf hg flow
    refine ⟨liftEdges e (A'∪B'∪C'∪D'),lift_subset _
      (Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union hA hB) hC) hD),?_⟩
    simpa only [Finset.image_image,Function.comp_def,es,et] using flow_lift e all

theorem has_network (n : Nat) : ∃ u, Network n u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 100
    · exact small n h
    · let m := (3*n+3)/4
      have mp : 0 < m := by dsimp [m]; omega
      have lt : m < n := by dsimp [m]; omega
      have sh : 3*n ≤ 4*m := by dsimp [m]; omega
      obtain ⟨u,g⟩ := ih m lt
      exact router_step (by dsimp [m]; omega) sh mp g

theorem image_decidable {A B : Type} (f : A→B) (S : Finset A) (a b : DecidableEq B) :
    @Finset.image A B a f S = @Finset.image A B b f S := by
  have h : a=b := by
    funext x y
    exact Subsingleton.elim _ _
  rw [h]

theorem bit_image_classical {A B : Type} (f : A→B) (S : Finset A) (v : B) (a b : DecidableEq B) :
    bit (@Finset.image A B a f S) v =
      @ite Nat (v∈@Finset.image A B b f S) (Classical.propDecidable _) 1 0 := by
  rw [image_decidable f S a b]
  unfold bit
  by_cases h : v∈@Finset.image A B b f S <;> simp [h]

theorem deg_classical {W : Type} (p : E W→W) (F : Finset (E W)) (v : W) :
    deg p F v =
      (@Finset.filter _ (fun e => p e=v) (fun e => Classical.propDecidable (p e=v)) F).card := by
  unfold deg
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

end PEqualNP.Outside.L_lib_2728_aux

open PEqualNP.Outside.L_lib_2728_aux in
theorem PEqualNP.Outside.L_lib_2728 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, ∃ u : Nat,
    let V := Sum (Fin n) (Sum (Fin u) (Fin n))
    let src : Fin n → V := Sum.inl
    let snk : Fin n → V := fun j => Sum.inr (Sum.inr j)
    let clean := fun (G : Finset (V × V)) =>
      (∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)) ∧
      ∃ ht : V → Nat, ∀ e ∈ G, ht e.1 < ht e.2
    let route := fun (F : Finset (V × V)) (S : Finset (Fin n)) (T : Finset (Fin n)) =>
      ∀ v : V,
        let inc := (F.filter (fun e => e.2 = v)).card
        let out := (F.filter (fun e => e.1 = v)).card
        inc ≤ 1 ∧ out ≤ 1 ∧
          out + (if v ∈ T.image snk then 1 else 0) =
          inc + (if v ∈ S.image src then 1 else 0)
    ∃ G : Finset (V × V), u + G.card ≤ 100*n ∧ clean G ∧
      ∀ S T : Finset (Fin n), S.card = T.card →
        ∃ F : Finset (V × V), F ⊆ G ∧ route F S T := by
  intro n
  obtain ⟨u,G,hc,hb,hr,hh⟩ := has_network n
  refine ⟨u,G,hc,⟨hb,hr⟩,?_⟩
  intro S T he
  obtain ⟨F,hF,hFlow⟩ := hh S T he
  refine ⟨F,hF,?_⟩
  intro v
  let d : DecidableEq (V n (Fin u)) := fun a b => Classical.propDecidable (a=b)
  let i := (@Finset.filter _ (fun e : E (V n (Fin u)) => e.2=v)
    (fun e => Classical.propDecidable (e.2=v)) F).card
  let o := (@Finset.filter _ (fun e : E (V n (Fin u)) => e.1=v)
    (fun e => Classical.propDecidable (e.1=v)) F).card
  let s := @ite Nat (v∈@Finset.image (Fin n) (V n (Fin u)) d src S) (Classical.propDecidable _) 1 0
  let t := @ite Nat (v∈@Finset.image (Fin n) (V n (Fin u)) d snk T) (Classical.propDecidable _) 1 0
  change i≤1 ∧ o≤1 ∧ o+t=i+s
  have ei : inc F v = i := deg_classical _ _ _
  have eo : out F v = o := deg_classical _ _ _
  obtain ⟨hi,ho,hbal⟩ := hFlow v
  rw [ei] at hi
  rw [eo] at ho
  rw [ei,eo] at hbal
  refine ⟨hi,ho,?_⟩
  convert hbal using 2
  · exact (bit_image_classical _ _ _ _ _).symm
  · exact (bit_image_classical _ _ _ _ _).symm
