import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1646
open Finset
abbrev S (n : Nat) := Finset (Fin n)
abbrev E (n : Nat) := Finset (Fin n × Fin n)
def Hit {n} (G : E n) (C : S n) := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
def Bip {n} (G : E n) (D T : S n) := ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ T ↔ e.2 ∉ T)
def Budget {n} (G : E n) (d : Nat) := ∃ D T, D.card ≤ d ∧ Bip G D T
def miss {n p} (s : Fin p → Fin n) (C : S n) : S p := univ.filter fun i => s i ∉ C
@[simp] theorem miss_mem {n p} {s : Fin p → Fin n} {C : S n} {i} : i ∈ miss s C ↔ s i ∉ C := by simp [miss]
noncomputable def tally {α : Type} [Fintype α] (P : α → Prop) : Nat := by classical exact (univ.filter P).card
theorem tally_pos {α : Type} [Fintype α] {P : α → Prop} : 0 < tally P ↔ ∃ x, P x := by classical simp [tally,card_pos,Finset.Nonempty]
theorem tally_congr {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : tally P = tally Q := by classical simp only [tally,show P = Q from funext fun x => propext (h x)]
noncomputable def support {p} (copies : S p → Nat) := univ.filter fun X => 0 < copies X
noncomputable def gap {p} (a : Fin p → Nat) (B : Finset (S p)) (h : B.Nonempty) (X : S p) := (B.image fun U => (U \ X).sum a).min' (h.image _)
noncomputable def best {p} (a : Fin p → Nat) (B : Finset (S p)) (h : B.Nonempty) (X : S p) := B.filter fun U => (U \ X).sum a = gap a B h X
lemma gap_le {p} {a : Fin p → Nat} {B : Finset (S p)} {h : B.Nonempty} {U X : S p} (hm : U ∈ B) : gap a B h X ≤ (U \ X).sum a := min'_le _ _ (mem_image_of_mem _ hm)
lemma gap_witness {p} {a : Fin p → Nat} {B : Finset (S p)} {h : B.Nonempty} (X : S p) : ∃ U ∈ B, (U \ X).sum a = gap a B h X := mem_image.mp (min'_mem _ _)
lemma gap_zero {p} {a : Fin p → Nat} {B : Finset (S p)} {h : B.Nonempty} {X : S p} (hx : X ∈ B) : gap a B h X = 0 := by have H := gap_le (a := a) (h := h) (X := X) hx; simpa using H
lemma gap_sub {p} {a : Fin p → Nat} (ha : ∀ i, 0 < a i) {U X : S p} (h : (U \ X).sum a = 0) : U ⊆ X := by
  intro i hi; by_contra hn
  have H := sum_le_sum_of_subset (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,hn⟩)) (f := a)
  rw [sum_singleton] at H; exact (ha i).not_ge (H.trans_eq h)
lemma best_eq {p q} {a : Fin p → Nat} (ha : ∀ i, 0 < a i) {B : Finset (S p)} {h : B.Nonempty} (hr : ∀ U ∈ B, U.card=q) {X : S p} (hx : X ∈ B) : best a B h X = {X} := by
  ext U; simp only [best,mem_filter,mem_singleton]; rw [gap_zero hx]; constructor
  · rintro ⟨hU,hz⟩; exact eq_of_subset_of_card_le (gap_sub ha hz) (by rw [hr U hU,hr X hx])
  · rintro rfl; simp [hx]
def Opt {n} (G : E n) (w : Fin n → Nat) (C : S n) := ∀ T, Hit G T → C.sum w ≤ T.sum w
def Ground {p n} (copies : S p → Nat) (G : E n) (s : Fin p → Fin n) (w : Fin n → Nat) := ∀ X, tally (fun C => Hit G C ∧ miss s C=X ∧ Opt G w C) = copies X
def Prices {p n} (a : Fin p → Nat) (copies : S p → Nat) (h : (support copies).Nonempty) (G : E n) (s : Fin p → Fin n) (w : Fin n → Nat) := (∀ i, w (s i)=a i) ∧ ∃ K : Nat, ∀ X, (∀ C, Hit G C → miss s C=X → K+gap a _ h X ≤ C.sum w) ∧ tally (fun C => Hit G C ∧ miss s C=X ∧ C.sum w=K+gap a _ h X) = (best a _ h X).sum copies
lemma reverse {p q n} {a : Fin p → Nat} {copies : S p → Nat} (ha : ∀ i, 0<a i) {h : (support copies).Nonempty} (hr : ∀ U ∈ support copies, U.card=q) {G : E n} {s : Fin p → Fin n} (hs : Function.Injective s) {w : Fin n → Nat} (pr : Prices a copies h G s w) : ∃ v, Ground copies G s v := by
  classical
  obtain ⟨hw,K,hK⟩ := pr
  let ports := univ.image s
  let v : Fin n → Nat := fun j => (p+1)*w j - (if j ∈ ports then 1 else 0)
  have unit (j : Fin n) : v j + (if j ∈ ports then 1 else 0) = (p+1)*w j := by
    by_cases hj : j ∈ ports
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      have pos := Nat.mul_pos (Nat.succ_pos p) (ha i)
      simp only [v,if_pos hj,hw]; exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos p) (ha i))
    · simp [v,hj]
  have score (C : S n) : C.sum v + p = (p+1)*C.sum w + (miss s C).card := by
    have H := sum_congr (s₁ := C) rfl (fun j _ => unit j)
    rw [sum_add_distrib,←mul_sum] at H
    have Hports : C.filter (fun j => j ∈ ports) = (miss s C)ᶜ.image s := by
      ext j; simp only [mem_filter,mem_image,mem_compl,miss_mem,not_not]; constructor
      · rintro ⟨hj,hp⟩; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact ⟨i,hj,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨hi,mem_image_of_mem _ (mem_univ _)⟩
    simp only [sum_boole,Hports,card_image_of_injective _ hs,card_compl,Fintype.card_fin] at H
    have H' : C.sum v + (p-(miss s C).card) = (p+1)*C.sum w := H
    have hh := (miss s C).card_le_univ; simp at hh; omega
  have cert (X : S p) (hX : X ∈ support copies) : ∃ C, Hit G C ∧ miss s C=X ∧ C.sum w=K := by
    have H := (hK X).2; rw [best_eq ha hr hX,sum_singleton,gap_zero hX,Nat.add_zero] at H
    apply tally_pos.mp; rw [H]; exact (mem_filter.mp hX).2
  obtain ⟨U,hU⟩ := id h
  obtain ⟨C0,h0,hm0,hw0⟩ := cert U hU
  have qle : q ≤ p := by simpa [hr U hU] using U.card_le_univ
  have low (C : S n) (hc : Hit G C) : K ≤ C.sum w := by have H := (hK (miss s C)).1 C hc rfl; omega
  have tight (C : S n) (hc : Hit G C) (ht : C.sum w = K) : ∃ V ∈ support copies, V ⊆ miss s C := by
    have H := (hK (miss s C)).1 C hc rfl
    obtain ⟨V,hV,hv⟩ := gap_witness (a := a) (h := h) (miss s C)
    exact ⟨V,hV,gap_sub ha (by omega)⟩
  have bound (T : S n) (ht : Hit G T) : (p+1)*K+q ≤ (p+1)*T.sum w+(miss s T).card := by
    by_cases eq : T.sum w = K
    · obtain ⟨V,hV,hsub⟩ := tight T ht eq; have H := card_le_card hsub; rw [hr V hV] at H; simpa [eq] using Nat.add_le_add_left H ((p+1)*K)
    · have lo := low T ht; have H : (p+1)*(K+1) ≤ (p+1)*T.sum w := Nat.mul_le_mul_left _ (by omega); rw [Nat.mul_add,Nat.mul_one] at H; omega
  have char (C : S n) (hc : Hit G C) : Opt G v C ↔ C.sum w=K ∧ miss s C ∈ support copies := by
    constructor
    · intro opt; have H := opt C0 h0; have S0 := score C0; rw [hm0,hw0,hr U hU] at S0; have SC := score C
      have eq : C.sum w=K := by
        by_contra ne; have lo := low C hc; have H' := Nat.mul_le_mul_left (p+1) (show K+1 ≤ C.sum w by omega); rw [Nat.mul_add,Nat.mul_one] at H'; omega
      obtain ⟨V,hV,hsub⟩ := tight C hc eq
      have HH := hr V hV; rw [eq] at SC
      have eq' := eq_of_subset_of_card_le hsub (show (miss s C).card ≤ V.card by omega)
      exact ⟨eq,eq' ▸ hV⟩
    · rintro ⟨eq,hm⟩ T ht; have SC := score C; rw [eq,hr _ hm] at SC; have ST := score T; have H := bound T ht; omega
  refine ⟨v,fun X => ?_⟩
  by_cases hx : X ∈ support copies
  · have H := (hK X).2; rw [best_eq ha hr hx,sum_singleton,gap_zero hx,Nat.add_zero] at H
    refine Eq.trans (tally_congr fun C => ?_) H; constructor
    · rintro ⟨hc,hm,ho⟩; exact ⟨hc,hm,((char C hc).mp ho).1⟩
    · rintro ⟨hc,hm,he⟩; exact ⟨hc,hm,(char C hc).mpr ⟨he,hm ▸ hx⟩⟩
  · have hz : copies X=0 := by simpa [support] using hx
    rw [hz]; apply Nat.eq_zero_of_not_pos; intro hpos
    obtain ⟨C,hc,hm,ho⟩ := tally_pos.mp hpos; exact hx (hm ▸ ((char C hc).mp ho).2)

section Geometry
variable {n p : Nat}
abbrev N (n p : Nat) := n+2*p
abbrev V (n p : Nat) := Fin n ⊕ Fin p ⊕ Fin p
def num : V n p ≃ Fin (N n p) := ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by unfold N; omega))
def old (i : Fin n) : Fin (N n p) := num (Sum.inl i)
def mid (i : Fin p) : Fin (N n p) := num (Sum.inr (Sum.inl i))
def out (i : Fin p) : Fin (N n p) := num (Sum.inr (Sum.inr i))
def pack (C : S n) (M O : S p) : S (N n p) := (C.disjSum (M.disjSum O)).map num.toEmbedding
@[simp] theorem old_pack {C : S n} {M O : S p} {i} : old i ∈ pack C M O ↔ i ∈ C := by simp [old,pack,mem_map_equiv]
@[simp] theorem mid_pack {C : S n} {M O : S p} {i} : mid i ∈ pack C M O ↔ i ∈ M := by simp [mid,pack,mem_map_equiv]
@[simp] theorem out_pack {C : S n} {M O : S p} {i} : out i ∈ pack C M O ↔ i ∈ O := by simp [out,pack,mem_map_equiv]
@[simp] theorem pack_card (C : S n) (M O : S p) : (pack C M O).card = C.card+(M.card+O.card) := by simp [pack]
lemma split_pack (W : S (N n p)) : ∃ (C : S n) (M O : S p), W=pack C M O := by
  let T := W.map num.symm.toEmbedding
  refine ⟨T.toLeft,T.toRight.toLeft,T.toRight.toRight,?_⟩
  simp only [pack,toLeft_disjSum_toRight,T]
  ext i; simp [mem_map_equiv]
lemma pack_first {C C' : S n} {M O M' O' : S p} (h : pack C M O=pack C' M' O') : C=C' := by
  ext i; rw [←old_pack (M := M) (O := O),h,old_pack]
def graph (G : E n) (s : Fin p → Fin n) : E (N n p) := (G.image fun e => (old e.1,old e.2)) ∪ (univ.image fun i => (old (s i),mid i)) ∪ (univ.image fun i => (mid i,out i))
lemma edges {G : E n} {s : Fin p → Fin n} {P : Fin (N n p) × Fin (N n p) → Prop} : (∀ e ∈ graph G s, P e) ↔ (∀ e ∈ G, P (old e.1,old e.2)) ∧ (∀ i, P (old (s i),mid i)) ∧ ∀ i, P (mid i,out i) := by simp only [graph,forall_mem_union,forall_mem_image,mem_univ,true_implies,and_assoc]
lemma simple_graph {G : E n} {s : Fin p → Fin n} (hg : ∀ e ∈ G,e.1<e.2) : ∀ e ∈ graph G s,e.1<e.2 := by
  refine (edges (P := fun e => e.1 < e.2)).mpr ⟨fun e he => ?_,fun i => ?_,fun i => ?_⟩
  · exact hg e he
  · change (s i).val < n+i.val; have H := (s i).isLt; omega
  · change n+i.val < n+(p+i.val); have H := i.isLt; omega
lemma budget_graph (G : E n) (s : Fin p → Fin n) (d : Nat) : Budget (graph G s) d ↔ Budget G d := by
  constructor
  · rintro ⟨D,T,hd,h⟩; obtain ⟨D',M,O,rfl⟩ := split_pack D; obtain ⟨T',M',O',rfl⟩ := split_pack T
    refine ⟨D',T',by simp at hd; omega,?_⟩
    simpa [Bip] using (edges.mp h).1
  · rintro ⟨D,T,hd,h⟩
    let L := miss s T
    refine ⟨pack D ∅ ∅,pack T L Lᶜ,by simpa using hd,edges.mpr ⟨?_,?_,?_⟩⟩
    · simpa [Bip] using h
    · simp [L]
    · simp
lemma hit_pack {G : E n} {s : Fin p → Fin n} {C : S n} {M O : S p} : Hit (graph G s) (pack C M O) ↔ Hit G C ∧ miss s C ∪ Oᶜ ⊆ M := by
  rw [Hit,edges]; simp only [old_pack,mid_pack,out_pack,union_subset_iff,Hit]; constructor
  · rintro ⟨h,h₁,h₂⟩; exact ⟨h,fun i hi => (h₁ i).resolve_left (miss_mem.mp hi),fun i hi => (h₂ i).resolve_right (mem_compl.mp hi)⟩
  · rintro ⟨h,h₁,h₂⟩; refine ⟨h,fun i => ?_,fun i => ?_⟩
    · by_cases hi : s i ∈ C; exact .inl hi; exact .inr (h₁ (miss_mem.mpr hi))
    · by_cases hi : i ∈ O; exact .inr hi; exact .inl (h₂ (mem_compl.mpr hi))
lemma miss_out (C : S n) (M O : S p) : miss out (pack C M O) = Oᶜ := by ext; simp
lemma out_inj : Function.Injective (out (n := n) (p := p)) := fun _ _ h => Sum.inr.inj (Sum.inr.inj (num.injective h))
def weights (a : Fin p → Nat) (w : Fin n → Nat) (m : Nat) (i : Fin (N n p)) := Sum.elim (fun j => m*w j) (Sum.elim a a) (num.symm i)
lemma wout (a : Fin p → Nat) (w : Fin n → Nat) (m : Nat) (i : Fin p) : weights a w m (out i) = a i := by simp [weights,out]
lemma pack_price (a : Fin p → Nat) (w : Fin n → Nat) (m : Nat) (C : S n) (M O : S p) : (pack C M O).sum (weights a w m) = m*C.sum w+M.sum a+O.sum a := by
  simp [pack,sum_map,sum_disjSum,weights,←mul_sum,Nat.add_assoc]
end Geometry

lemma extra_cost {p} (a : Fin p → Nat) (U X : S p) : (U ∪ X).sum a + Xᶜ.sum a = univ.sum a + (U \ X).sum a := by
  have hd : Disjoint (U \ X) X := disjoint_sdiff_self_left
  have he : (U \ X) ∪ X = U ∪ X := by ext; simp
  rw [←he,sum_union hd,Nat.add_assoc,sum_add_sum_compl,Nat.add_comm]
lemma sum_rigid {p} {a : Fin p → Nat} (ha : ∀ i, 0<a i) {X Y : S p} (h : X ⊆ Y) (eq : X.sum a=Y.sum a) : Y=X := by
  have H : (Y \ X).sum a + X.sum a = Y.sum a := sum_sdiff h
  exact Subset.antisymm (gap_sub ha (show (Y \ X).sum a=0 by omega)) h
lemma tally_image {α β : Type} [Fintype α] [Fintype β] {P : α → Prop} {Q : β → Prop} (f : α → β) (hf : Function.Injective f) (h : ∀ y, Q y ↔ ∃ x, P x ∧ f x=y) : tally Q = tally P := by
  classical
  have H : univ.filter Q = (univ.filter P).image f := by ext y; simp [h]
  simp [tally,H,card_image_of_injective _ hf]
lemma fiber_tally {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (P : α → Prop) (f : α → β) (B : Finset β) : tally (fun x => P x ∧ f x ∈ B) = B.sum fun y => tally (fun x => P x ∧ f x=y) := by
  classical
  letI : ∀ R : Prop, Decidable R := Classical.propDecidable
  let S := univ.filter fun x => P x ∧ f x ∈ B
  change S.card = _
  rw [card_eq_sum_card_fiberwise (f := f) (t := B) (fun x (hx : x ∈ S) => (mem_filter.mp hx).2.2)]
  apply sum_congr rfl; intro y hy
  unfold tally; congr 1; ext x; simp [S]; rintro he _; simpa [he] using hy

theorem forward {p n} {a : Fin p → Nat} {copies : S p → Nat} (ha : ∀ i, 0<a i) {h : (support copies).Nonempty} {G : E n} {s : Fin p → Fin n} {w : Fin n → Nat} (gr : Ground copies G s w) : Prices a copies h (graph G s) out (weights a w (univ.sum a+1)) := by
  classical
  obtain ⟨U0,hU0⟩ := id h
  have pos := (mem_filter.mp hU0).2; rw [←gr U0] at pos
  obtain ⟨C0,hC0,_,hO0⟩ := tally_pos.mp pos
  let m := univ.sum a+1
  let K := m*C0.sum w+univ.sum a
  refine ⟨wout a w m,K,fun X => ?_⟩
  let g := gap a _ h X
  let F := best a _ h X
  let can (C : S n) := pack C (miss s C ∪ X) Xᶜ
  let v := weights a w m
  have gBound : g ≤ univ.sum a := by
    obtain ⟨U,hU,H⟩ := gap_witness (a := a) (h := h) X
    change gap a _ h X ≤ _
    rw [←H]; exact sum_le_sum_of_subset (subset_univ _)
  have minimal {C : S n} (hc : Hit G C) : Opt G w C ↔ C.sum w = C0.sum w := ⟨fun ho => le_antisymm (ho C0 hC0) (hO0 C hc), fun eq T ht => eq ▸ hO0 T ht⟩
  have supported {C : S n} (hc : Hit G C) (ho : Opt G w C) : miss s C ∈ support copies := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; rw [←gr]; exact tally_pos.mpr ⟨C,hc,rfl,ho⟩
  have prices (C : S n) (M : S p) (hc : Hit G C) (hs : miss s C ∪ X ⊆ M) : K+g ≤ (pack C M Xᶜ).sum v ∧ ((pack C M Xᶜ).sum v=K+g ↔ Opt G w C ∧ miss s C ∈ F ∧ M=miss s C ∪ X) := by
    have H := extra_cost a (miss s C) X
    have hm : (miss s C ∪ X).sum a ≤ M.sum a := sum_le_sum_of_subset hs
    have hp : (pack C M Xᶜ).sum v = m*C.sum w + M.sum a + Xᶜ.sum a := pack_price _ _ _ _ _ _
    dsimp only [K]; rw [hp]
    by_cases eq : C.sum w=C0.sum w
    · have ho := (minimal hc).mpr eq; have hU := supported hc ho
      have hg : g ≤ (miss s C \ X).sum a := gap_le hU
      rw [eq]; refine ⟨by omega,?_,⟩; constructor
      · intro he; exact ⟨ho,mem_filter.mpr ⟨hU,by change _=g; omega⟩,sum_rigid ha hs (by omega)⟩
      · rintro ⟨_,hF,rfl⟩; have hEq : (miss s C \ X).sum a=g := (mem_filter.mp hF).2; omega
    · have lo := hO0 C hc
      have H' := Nat.mul_le_mul_left m (show C0.sum w+1 ≤ C.sum w by omega)
      rw [Nat.mul_add,Nat.mul_one] at H'
      have hm' : m = univ.sum a+1 := rfl
      have strict : m*C0.sum w + univ.sum a+g < m*C.sum w+M.sum a+Xᶜ.sum a := by omega
      exact ⟨strict.le,⟨fun he => (strict.ne' he).elim,fun hh => (eq ((minimal hc).mp hh.1)).elim⟩⟩
  constructor
  · intro W hw hX; obtain ⟨C,M,O,rfl⟩ := split_pack W
    rw [miss_out] at hX
    have hO : O=Xᶜ := by rw [←hX,compl_compl]
    subst O
    have hh := hit_pack.mp hw; simp only [compl_compl] at hh
    exact (prices C M hh.1 hh.2).1
  · let OK (C : S n) := (Hit G C ∧ Opt G w C) ∧ miss s C ∈ F
    have bij (W : S (N n p)) : (Hit (graph G s) W ∧ miss out W=X ∧ W.sum v=K+g) ↔ ∃ C, OK C ∧ can C=W := by
      constructor
      · rintro ⟨hw,hX,he⟩; obtain ⟨C,M,O,rfl⟩ := split_pack W
        rw [miss_out] at hX
        have hO : O=Xᶜ := by rw [←hX,compl_compl]
        subst O
        have hh := hit_pack.mp hw; simp only [compl_compl] at hh
        obtain ⟨ho,hU,rfl⟩ := (prices C M hh.1 hh.2).2.mp he
        exact ⟨C,⟨⟨hh.1,ho⟩,hU⟩,rfl⟩
      · rintro ⟨C,⟨⟨hc,ho⟩,hF⟩,rfl⟩
        exact ⟨hit_pack.mpr ⟨hc,by simp⟩,by simp [can,miss_out],(prices C _ hc (by rfl)).2.mpr ⟨ho,hF,rfl⟩⟩
    rw [tally_image can (fun _ _ he => pack_first he) bij]
    change tally (fun C => (Hit G C ∧ Opt G w C) ∧ miss s C ∈ F) = _
    rw [fiber_tally (fun C => Hit G C ∧ Opt G w C) (miss s) F]
    apply sum_congr rfl; intro U _; rw [←gr U]; apply tally_congr; intro C; tauto
end PEqualNP.Outside.L_lib_1646

theorem PEqualNP.Outside.L_lib_1646 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let simple := fun {n : Nat} (G : Finset (Fin n × Fin n)) => ∀ e ∈ G, e.1 < e.2
let budget := fun {n : Nat} (G : Finset (Fin n × Fin n)) (d : Nat) =>
  ∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ e ∈ G,
    e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
∀ (p q : Nat) (a : Fin p → Nat) (copies : Finset (Fin p) → Nat),
(∀ i, 0 < a i) →
let B := (Finset.univ : Finset (Finset (Fin p))).filter (fun U => 0 < copies U)
∀ hB : B.Nonempty, (∀ U ∈ B, U.card=q) →
let missing := fun {n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n)) =>
  Finset.univ.filter (fun i => s i ∉ C)
let gap := fun (X : Finset (Fin p)) =>
  (B.image (fun U => (U \ X).sum a)).min' (hB.image _)
let ground := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat) =>
  ∀ X : Finset (Fin p),
    (Finset.univ.filter (fun C : Finset (Fin n) => hit G C ∧ missing s C=X ∧
      ∀ T, hit G T → C.sum w ≤ T.sum w)).card = copies X
let prices := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat) =>
  (∀ i, w (s i)=a i) ∧ ∃ K : Nat, ∀ X : Finset (Fin p),
    (∀ C, hit G C → missing s C=X → K+gap X ≤ C.sum w) ∧
    (Finset.univ.filter (fun C : Finset (Fin n) => hit G C ∧ missing s C=X ∧ C.sum w=K+gap X)).card =
      (B.filter (fun U => (U \ X).sum a=gap X)).sum copies
∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
simple G → Function.Injective s →
(ground G s w →
  ∃ (H : Finset (Fin (n+2*p) × Fin (n+2*p))) (z : Fin p → Fin (n+2*p))
    (v : Fin (n+2*p) → Nat), simple H ∧ Function.Injective z ∧ prices H z v ∧
    (∀ d, budget H d ↔ budget G d)) ∧
(prices G s w → ∃ v : Fin n → Nat, ground G s v)) := by
  intro hit simple budget p q a copies ha B hB hr missing gap ground prices n G s w hg hs
  have es : B = PEqualNP.Outside.L_lib_1646.support copies := by ext; simp [B,PEqualNP.Outside.L_lib_1646.support]
  have hsupp : (PEqualNP.Outside.L_lib_1646.support copies).Nonempty := es ▸ hB
  have eMiss {m} (z : Fin p → Fin m) (C : Finset (Fin m)) : missing z C = PEqualNP.Outside.L_lib_1646.miss z C := by ext; simp [missing]
  have ed : (fun a b : Fin p => Classical.propDecidable (a=b)) = instDecidableEqFin p := Subsingleton.elim _ _
  have eGap (X : Finset (Fin p)) : gap X = PEqualNP.Outside.L_lib_1646.gap a _ hsupp X := by
    dsimp only [gap,PEqualNP.Outside.L_lib_1646.gap]; congr 1; ext v; simp only [Finset.mem_image,es]; rw [ed]
  have eGround {m} (H : Finset (Fin m × Fin m)) (z : Fin p → Fin m) (v : Fin m → Nat) : ground H z v ↔ PEqualNP.Outside.L_lib_1646.Ground copies H z v := by
    dsimp only [ground,PEqualNP.Outside.L_lib_1646.Ground,PEqualNP.Outside.L_lib_1646.tally,PEqualNP.Outside.L_lib_1646.Opt,PEqualNP.Outside.L_lib_1646.Hit,hit]; simp_rw [eMiss]; congr!
  have ePrices {m} (H : Finset (Fin m × Fin m)) (z : Fin p → Fin m) (v : Fin m → Nat) : prices H z v ↔ PEqualNP.Outside.L_lib_1646.Prices a copies hsupp H z v := by
    dsimp only [prices,PEqualNP.Outside.L_lib_1646.Prices,PEqualNP.Outside.L_lib_1646.best,PEqualNP.Outside.L_lib_1646.tally,PEqualNP.Outside.L_lib_1646.Hit,hit]; simp_rw [eMiss,eGap]; rw [ed,es]; congr!
  constructor
  · intro gr
    exact ⟨PEqualNP.Outside.L_lib_1646.graph G s,PEqualNP.Outside.L_lib_1646.out,_,PEqualNP.Outside.L_lib_1646.simple_graph hg,PEqualNP.Outside.L_lib_1646.out_inj,(ePrices _ _ _).mpr (PEqualNP.Outside.L_lib_1646.forward ha ((eGround _ _ _).mp gr)),PEqualNP.Outside.L_lib_1646.budget_graph G s⟩
  · intro pr
    obtain ⟨v,hv⟩ := PEqualNP.Outside.L_lib_1646.reverse ha (es ▸ hr) hs ((ePrices _ _ _).mp pr)
    exact ⟨v,(eGround _ _ _).mpr hv⟩
