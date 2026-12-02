import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace PEqualNP.Outside.L_pcx_522_aux.Singleton

def PM (n : Nat) (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A

def Query (n : Nat) (F S : Finset (Fin n × Fin n)) : Prop :=
  ∃ H : Finset (Fin n × Fin n), ∀ X ⊆ Finset.univ \ F,
    PM n ((F ∪ X) ∩ H) ↔ (X ∩ S).Nonempty

theorem singleton_iff (n : Nat) (F : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) (he : e ∉ F) :
    Query n F {e} ↔ ∃ p : Equiv.Perm (Fin n),
      p e.1 = e.2 ∧ ∀ i, i ≠ e.1 → (i,p i) ∈ F := by
  constructor
  · rintro ⟨H,hH⟩
    have hx : ({e} : Finset (Fin n × Fin n)) ⊆ Finset.univ \ F := by
      intro a ha
      have : a = e := Finset.mem_singleton.mp ha
      subst a
      simp [he]
    have hnon : (({e} : Finset (Fin n × Fin n)) ∩ {e}).Nonempty := by simp
    obtain ⟨p,hp⟩ := (hH {e} hx).mpr hnon
    have hpF : ∀ i, i ≠ e.1 → (i,p i) ∈ F := by
      intro i hi
      rcases Finset.mem_union.mp (Finset.mem_inter.mp (hp i)).1 with hf | hh
      · exact hf
      · have hEq : (i,p i) = e := Finset.mem_singleton.mp hh
        exact False.elim (hi (congrArg Prod.fst hEq))
    refine ⟨p,?_,hpF⟩
    by_contra hn
    have allF : ∀ i, (i,p i) ∈ F ∩ H := by
      intro i
      refine Finset.mem_inter.mpr ⟨?_,(Finset.mem_inter.mp (hp i)).2⟩
      rcases Finset.mem_union.mp (Finset.mem_inter.mp (hp i)).1 with hf | hh
      · exact hf
      · have hEq : (i,p i) = e := Finset.mem_singleton.mp hh
        have hi : i = e.1 := congrArg Prod.fst hEq
        have hv : p i = e.2 := congrArg Prod.snd hEq
        exact False.elim (hn (hi ▸ hv))
    have hzero := (hH ∅ (by simp)).mp (show PM n ((F ∪ ∅) ∩ H) from by simpa [PM] using (show PM n (F ∩ H) from ⟨p,allF⟩))
    simpa using hzero
  · rintro ⟨p,hp,hF⟩
    let H : Finset (Fin n × Fin n) := Finset.univ.image (fun i => (i,p i))
    refine ⟨H,?_⟩
    intro X hX
    constructor
    · rintro ⟨q,hq⟩
      have hqp : q e.1 = p e.1 := by
        have hmem : (e.1,q e.1) ∈ H := (Finset.mem_inter.mp (hq e.1)).2
        obtain ⟨j,hj,hEq⟩ := Finset.mem_image.mp hmem
        have heq : j = e.1 := congrArg Prod.fst hEq
        subst j
        exact (congrArg Prod.snd hEq).symm
      have hEq : (e.1,q e.1) = e := by
        apply Prod.ext
        · rfl
        · exact hqp.trans hp
      have hun : e ∈ F ∪ X := by rw [← hEq]; exact (Finset.mem_inter.mp (hq e.1)).1
      have hxe : e ∈ X := (Finset.mem_union.mp hun).resolve_left he
      exact ⟨e,by simp [hxe]⟩
    · intro hnon
      have hxe : e ∈ X := by
        obtain ⟨a,ha⟩ := hnon
        have hae : a = e := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).2
        exact hae ▸ (Finset.mem_inter.mp ha).1
      refine ⟨p,?_⟩
      intro i
      refine Finset.mem_inter.mpr ⟨?_,?_⟩
      · by_cases hi : i = e.1
        · subst i
          have hEq : (e.1,p e.1) = e := Prod.ext rfl hp
          exact Finset.mem_union_right F (hEq ▸ hxe)
        · exact Finset.mem_union_left X (hF i hi)
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

end PEqualNP.Outside.L_pcx_522_aux.Singleton

namespace PEqualNP.Outside.L_pcx_522_aux.Degrees
open Finset
abbrev Edge (n : Nat) := Fin n × Fin n

def Near {n} (F : Finset (Edge n)) : Prop := ∀ i j, (i,j) ∉ F →
  ∃ p : Equiv.Perm (Fin n), p i = j ∧ ∀ r, r ≠ i → (r,p r) ∈ F

def R {n} (F : Finset (Edge n)) (i : Fin n) := F.filter (fun e => e.1 = i)
def C {n} (F : Finset (Edge n)) (j : Fin n) := F.filter (fun e => e.2 = j)
def tr {n} (F : Finset (Edge n)) := (Finset.univ : Finset (Edge n)).filter (fun e => (e.2,e.1) ∈ F)

@[simp] theorem mem_tr {n} (F : Finset (Edge n)) (a b : Fin n) : (a,b) ∈ tr F ↔ (b,a) ∈ F := by simp [tr]

theorem tr_card {n} (F : Finset (Edge n)) : (tr F).card = F.card := by
  apply Finset.card_bij (fun e _ => (e.2,e.1))
  · intro e he; simpa [tr] using he
  · intro a ha b hb h; exact Prod.swap_injective h
  · intro e he; exact ⟨(e.2,e.1),by simpa using he,rfl⟩

theorem near_tr {n} {F : Finset (Edge n)} (h : Near F) : Near (tr F) := by
  intro i j he
  obtain ⟨p,hp,ho⟩ := h j i (by simpa using he)
  refine ⟨p.symm,?_,?_⟩
  · exact (p.symm_apply_eq).mpr hp.symm
  · intro r hr
    apply (mem_tr F r (p.symm r)).mpr
    have hn : p.symm r ≠ j := by
      intro hh
      apply hr
      calc
        r = p (p.symm r) := (p.apply_symm_apply r).symm
        _ = p j := congrArg p hh
        _ = i := hp
    simpa using ho (p.symm r) hn

theorem row_nonempty {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hcard : F.card ≤ 2*n) (h : Near F) (i : Fin n) : (R F i).Nonempty := by
  by_contra hempty
  have hzero : ∀ j, (i,j) ∉ F := by
    intro j hj
    exact hempty ⟨(i,j),by simp [R,hj]⟩
  have hfull : ∀ r, r ≠ i → ∀ j, (r,j) ∈ F := by
    intro r hr j
    by_contra he
    obtain ⟨p,hp,ho⟩ := h r j he
    exact hzero (p i) (ho i (Ne.symm hr))
  have hs : (Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin n)) ⊆ F := by
    intro e he
    rcases Finset.mem_product.mp he with ⟨hr,hc⟩
    exact hfull e.1 (Finset.ne_of_mem_erase hr) e.2
  have hc := Finset.card_le_card hs
  simp only [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
  have hh : 2*n < (n-1)*n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

theorem col_nonempty {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hcard : F.card ≤ 2*n) (h : Near F) (j : Fin n) : (C F j).Nonempty := by
  obtain ⟨e,he⟩ := row_nonempty hn (by simpa [tr_card] using hcard) (near_tr h) j
  have hm : (e.2,e.1) ∈ F := by simpa [R,tr] using (Finset.mem_filter.mp he).1
  have hh : e.1 = j := (Finset.mem_filter.mp he).2
  exact ⟨(e.2,e.1),by simpa [C,hh] using hm⟩

theorem row_leaf_full_col {n} {F : Finset (Edge n)} (h : Near F) (i : Fin n)
    (hc : (R F i).card = 1) : ∃ j, ∀ r, (r,j) ∈ F := by
  obtain ⟨⟨a,j⟩,he⟩ := Finset.card_eq_one.mp hc
  have hem : (a,j) ∈ R F i := by rw [he]; simp
  have heF : (a,j) ∈ F := (Finset.mem_filter.mp hem).1
  have hei : a = i := (Finset.mem_filter.mp hem).2
  subst a
  refine ⟨j,?_⟩
  intro r
  by_contra hr
  have hri : r ≠ i := by
    intro hh
    apply hr
    simpa [hh] using heF
  obtain ⟨p,hp,ho⟩ := h r j hr
  have hh : (i,p i) ∈ R F i := by simp [R,ho i (Ne.symm hri)]
  rw [he] at hh
  have hpj : p i = j := congrArg Prod.snd (Finset.mem_singleton.mp hh)
  exact hri (p.injective (hp.trans hpj.symm))

theorem R_tr_card {n} (F : Finset (Edge n)) (j : Fin n) : (R (tr F) j).card = (C F j).card := by
  apply Finset.card_bij (fun e _ => (e.2,e.1))
  · intro e he
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp he
    have hm' : (e.2,e.1) ∈ F := by simpa [tr] using hm
    exact Finset.mem_filter.mpr ⟨hm',hi⟩
  · intro a ha b hb hh; exact Prod.swap_injective hh
  · intro e he
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp he
    refine ⟨(e.2,e.1),?_,rfl⟩
    exact Finset.mem_filter.mpr ⟨by simpa using hm,hi⟩

theorem col_leaf_full_row {n} {F : Finset (Edge n)} (h : Near F) (j : Fin n)
    (hc : (C F j).card = 1) : ∃ i, ∀ c, (i,c) ∈ F := by
  obtain ⟨i,hi⟩ := row_leaf_full_col (near_tr h) j (by rw [R_tr_card]; exact hc)
  exact ⟨i,fun c => by simpa using hi c⟩

theorem sum_cols {n} (F : Finset (Edge n)) : ∑ j : Fin n, (C F j).card = F.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (by simp)

theorem full_col_card {n} {F : Finset (Edge n)} (j : Fin n)
    (h : ∀ i, (i,j) ∈ F) : (C F j).card = n := by
  have hh : (Finset.univ : Finset (Fin n)).card = (C F j).card := by
    apply Finset.card_bij (fun i _ => (i,j))
    · intro i hi; simp [C,h i]
    · intro a ha b hb he; exact congrArg Prod.fst he
    · intro e he
      have hh : e.2 = j := (Finset.mem_filter.mp he).2
      refine ⟨e.1,Finset.mem_univ _,?_⟩
      apply Prod.ext
      · rfl
      · exact hh.symm
  simpa using hh.symm

theorem full_col_has_leaf {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hcard : F.card ≤ 2*n) (h : Near F) (j : Fin n)
    (hj : ∀ i, (i,j) ∈ F) : ∃ k, (C F k).card = 1 := by
  by_contra! hall
  have hlo : ∀ k, 2 ≤ (C F k).card := by
    intro k
    have hh := Finset.card_pos.mpr (col_nonempty hn hcard h k)
    have := hall k
    omega
  have hjcard := full_col_card j hj
  have he : (∑ k ∈ Finset.univ.erase j, (C F k).card) + (C F j).card = F.card := by
    rw [← sum_cols F]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hb : 2*(n-1) ≤ ∑ k ∈ Finset.univ.erase j, (C F k).card := by
    calc
      _ = ∑ k ∈ Finset.univ.erase j, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun k hk => hlo k)
  omega

theorem choose_outside {n} (S : Finset (Fin n)) (h : S.card < n) : ∃ i, i ∉ S := by
  by_contra! hh
  have hcard := Finset.card_le_card (show (Finset.univ : Finset (Fin n)) ⊆ S from fun i hi => hh i)
  have hn : n ≤ S.card := by simpa using hcard
  omega

def rowStar {n} (i : Fin n) : Finset (Edge n) := Finset.univ.image (fun j => (i,j))
def colStar {n} (j : Fin n) : Finset (Edge n) := Finset.univ.image (fun i => (i,j))

@[simp] theorem mem_rowStar {n} (i a b : Fin n) : (a,b) ∈ rowStar i ↔ a = i := by
  simp [rowStar, Prod.ext_iff, eq_comm]
@[simp] theorem mem_colStar {n} (j a b : Fin n) : (a,b) ∈ colStar j ↔ b = j := by
  simp [colStar, Prod.ext_iff, eq_comm]

@[simp] theorem rowStar_card {n} (i : Fin n) : (rowStar i).card = n := by
  rw [rowStar,Finset.card_image_of_injective _ (by intro a b hh; exact congrArg Prod.snd hh)]
  simp
@[simp] theorem colStar_card {n} (j : Fin n) : (colStar j).card = n := by
  rw [colStar,Finset.card_image_of_injective _ (by intro a b hh; exact congrArg Prod.fst hh)]
  simp

theorem stars_inter {n} (i j : Fin n) : rowStar i ∩ colStar j = {(i,j)} := by
  ext ⟨a,b⟩
  simp [Prod.ext_iff]

theorem outside_stars_le_one {n} {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (i j : Fin n)
    (hi : ∀ c, (i,c) ∈ F) (hj : ∀ r, (r,j) ∈ F) :
    (F \ (rowStar i ∪ colStar j)).card ≤ 1 := by
  have hs : rowStar i ∪ colStar j ⊆ F := by
    intro e he
    rcases e with ⟨a,b⟩
    rcases Finset.mem_union.mp he with he | he
    · have hh : a = i := (mem_rowStar i a b).mp he
      simpa [hh] using hi b
    · have hh : b = j := (mem_colStar j a b).mp he
      simpa [hh] using hj a
  have hsize := Finset.card_union_add_card_inter (rowStar i) (colStar j)
  rw [stars_inter] at hsize
  simp only [Finset.card_singleton,rowStar_card,colStar_card] at hsize
  have heq := Finset.card_sdiff_add_card_eq_card hs
  omega

theorem stars_shape {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (i j : Fin n)
    (hi : ∀ c, (i,c) ∈ F) (hj : ∀ r, (r,j) ∈ F) :
    ∃ a b : Fin n, a ≠ i ∧ ∀ r c, (r,c) ∈ F → r = i ∨ c = j ∨ (r,c) = (a,b) := by
  let U := F \ (rowStar i ∪ colStar j)
  have hsmall : U.card ≤ 1 := outside_stars_le_one hc i j hi hj
  by_cases hu : U.Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := hu
    have hnstar : (a,b) ∉ rowStar i ∪ colStar j := (Finset.mem_sdiff.mp hab).2
    have hai : a ≠ i := by intro he; exact hnstar (by simp [he])
    refine ⟨a,b,hai,?_⟩
    intro r c hrc
    by_cases hr : r = i
    · exact Or.inl hr
    by_cases hcj : c = j
    · exact Or.inr (Or.inl hcj)
    have hmem : (r,c) ∈ U := by simp [U,hrc,hr,hcj]
    exact Or.inr (Or.inr ((Finset.card_le_one.mp hsmall) _ hmem _ hab))
  · have hcard : ([i] : List (Fin n)).toFinset.card < n := by
      have := List.toFinset_card_le (l := [i]); simp only [List.length_singleton] at this; omega
    obtain ⟨a,ha⟩ := choose_outside ([i] : List (Fin n)).toFinset hcard
    have hai : a ≠ i := by simpa using ha
    refine ⟨a,j,hai,?_⟩
    intro r c hrc
    by_cases hr : r = i
    · exact Or.inl hr
    by_cases hcj : c = j
    · exact Or.inr (Or.inl hcj)
    exact False.elim (hu ⟨(r,c),by simp [U,hrc,hr,hcj]⟩)

theorem no_full_stars {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (h : Near F) (i j : Fin n)
    (hi : ∀ c, (i,c) ∈ F) (hj : ∀ r, (r,j) ∈ F) : False := by
  obtain ⟨a,b,hai,shape⟩ := stars_shape hn hc i j hi hj
  have htwo : ([j,b] : List (Fin n)).toFinset.card < n := by
    have := List.toFinset_card_le (l := [j,b]); simp only [List.length_cons,List.length_nil] at this; omega
  obtain ⟨c,hc⟩ := choose_outside ([j,b] : List (Fin n)).toFinset htwo
  have hcj : c ≠ j := by intro hh; simp [hh] at hc
  have hcb : c ≠ b := by intro hh; simp [hh] at hc
  have he : (a,c) ∉ F := by
    intro he
    rcases shape a c he with h1 | h2 | h3
    · exact hai h1
    · exact hcj h2
    · exact hcb (congrArg Prod.snd h3)
  obtain ⟨p,hp,ho⟩ := h a c he
  have hsmall : ([a,i] : List (Fin n)).toFinset.card < n := by
    have := List.toFinset_card_le (l := [a,i]); simp only [List.length_cons,List.length_nil] at this; omega
  obtain ⟨r,hr⟩ := choose_outside ([a,i] : List (Fin n)).toFinset hsmall
  have hra : r ≠ a := by intro hh; simp [hh] at hr
  have hri : r ≠ i := by intro hh; simp [hh] at hr
  have hthree : ([a,i,r] : List (Fin n)).toFinset.card < n := by
    have := List.toFinset_card_le (l := [a,i,r]); simp only [List.length_cons,List.length_nil] at this; omega
  obtain ⟨s,hs⟩ := choose_outside ([a,i,r] : List (Fin n)).toFinset hthree
  have hsa : s ≠ a := by intro hh; simp [hh] at hs
  have hsi : s ≠ i := by intro hh; simp [hh] at hs
  have hsr : s ≠ r := by intro hh; simp [hh] at hs
  have hpj (v : Fin n) (hva : v ≠ a) (hvi : v ≠ i) : p v = j := by
    rcases shape v (p v) (ho v hva) with h1 | h2 | h3
    · exact False.elim (hvi h1)
    · exact h2
    · exact False.elim (hva (congrArg Prod.fst h3))
  exact hsr (p.injective ((hpj s hsa hsi).trans (hpj r hra hri).symm))

theorem row_min_two {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (h : Near F) (i : Fin n) : 2 ≤ (R F i).card := by
  have hpos := Finset.card_pos.mpr (row_nonempty hn hc h i)
  by_contra hh
  have hone : (R F i).card = 1 := by omega
  obtain ⟨j,hj⟩ := row_leaf_full_col h i hone
  obtain ⟨k,hk⟩ := full_col_has_leaf hn hc h j hj
  obtain ⟨l,hl⟩ := col_leaf_full_row h k hk
  exact no_full_stars hn hc h l j hl hj

theorem col_min_two {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (h : Near F) (j : Fin n) : 2 ≤ (C F j).card := by
  have hh := row_min_two hn (by simpa [tr_card] using hc) (near_tr h) j
  simpa [R_tr_card] using hh

theorem sum_rows {n} (F : Finset (Edge n)) : ∑ i : Fin n, (R F i).card = F.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)

theorem row_exact_two {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (h : Near F) (i : Fin n) : (R F i).card = 2 := by
  have hlo := row_min_two hn hc h i
  have he : (∑ k ∈ Finset.univ.erase i, (R F k).card) + (R F i).card = F.card := by
    rw [← sum_rows F]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hb : 2*(n-1) ≤ ∑ k ∈ Finset.univ.erase i, (R F k).card := by
    calc
      _ = ∑ k ∈ Finset.univ.erase i, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun k hk => row_min_two hn hc h k)
  omega

theorem col_exact_two {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (h : Near F) (j : Fin n) : (C F j).card = 2 := by
  have hh := row_exact_two hn (by simpa [tr_card] using hc) (near_tr h) j
  simpa [R_tr_card] using hh

theorem near_of_singletons {n} {F : Finset (Edge n)}
    (h : ∀ e ∈ Finset.univ \ F, PEqualNP.Outside.L_pcx_522_aux.Singleton.Query n F {e}) : Near F := by
  intro i j he
  obtain ⟨p,hp,ho⟩ := (PEqualNP.Outside.L_pcx_522_aux.Singleton.singleton_iff n F (i,j) he).mp (h (i,j) (by simp [he]))
  exact ⟨p,hp,ho⟩

theorem row_neighbor_card {n} (F : Finset (Edge n)) (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (fun j => (i,j) ∈ F)).card = (R F i).card := by
  apply Finset.card_bij (fun j _ => (i,j))
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,rfl⟩
  · intro a ha b hb he; exact congrArg Prod.snd he
  · intro e he
    rcases e with ⟨a,b⟩
    have hai : a = i := (Finset.mem_filter.mp he).2
    subst a
    exact ⟨b,by simpa using (Finset.mem_filter.mp he).1,rfl⟩

theorem col_neighbor_card {n} (F : Finset (Edge n)) (j : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => (i,j) ∈ F)).card = (C F j).card := by
  apply Finset.card_bij (fun i _ => (i,j))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,rfl⟩
  · intro a ha b hb he; exact congrArg Prod.fst he
  · intro e he
    rcases e with ⟨a,b⟩
    have hbj : b = j := (Finset.mem_filter.mp he).2
    subst b
    exact ⟨a,by simpa using (Finset.mem_filter.mp he).1,rfl⟩

theorem neighbor_exact_two {n} (hn : 4 ≤ n) {F : Finset (Edge n)}
    (hc : F.card ≤ 2*n) (h : Near F) :
    (∀ i, ((Finset.univ : Finset (Fin n)).filter (fun j => (i,j) ∈ F)).card = 2) ∧
    (∀ j, ((Finset.univ : Finset (Fin n)).filter (fun i => (i,j) ∈ F)).card = 2) := by
  constructor
  · intro i; rw [row_neighbor_card]; exact row_exact_two hn hc h i
  · intro j; rw [col_neighbor_card]; exact col_exact_two hn hc h j

end PEqualNP.Outside.L_pcx_522_aux.Degrees

namespace PEqualNP.Outside.L_pcx_522_aux.Decomposition

 theorem regular_two_exists_perm (n : Nat) (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hr : ∀ i, (Finset.univ.filter (R i)).card = 2)
    (hc : ∀ j, (Finset.univ.filter (fun i => R i j)).card = 2) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, R i (p i) := by
  classical
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (R i)
  have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    have hrow : ∀ i ∈ s, 2 ≤ (T.bipartiteAbove R i).card := by
      intro i hi
      have heq : T.bipartiteAbove R i = t i := by
        ext j
        simp only [Finset.mem_bipartiteAbove, t, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.right
        · intro h
          exact ⟨Finset.mem_biUnion.mpr ⟨i,hi,by simpa [t] using h⟩,h⟩
      rw [heq]
      exact (hr i).ge
    have hcol : ∀ j ∈ T, (s.bipartiteBelow R j).card ≤ 2 := by
      intro j hj
      rw [← hc j]
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    have hcount := Finset.card_nsmul_le_card_nsmul R hrow hcol
    simp only [nsmul_eq_mul] at hcount
    dsimp [T] at hcount
    omega
  obtain ⟨f,hfinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hfinj,Finite.surjective_of_injective hfinj⟩
  exact ⟨p,fun i => (Finset.mem_filter.mp (hf i)).2⟩

 theorem regular_two_decomposition (n : Nat) (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hr : ∀ i, (Finset.univ.filter (R i)).card = 2)
    (hc : ∀ j, (Finset.univ.filter (fun i => R i j)).card = 2) :
    ∃ p q : Equiv.Perm (Fin n), (∀ i, p i ≠ q i) ∧
      ∀ i j, R i j ↔ j = p i ∨ j = q i := by
  classical
  obtain ⟨p,hp⟩ := regular_two_exists_perm n R hr hc
  let t : Fin n → Finset (Fin n) := fun i => (Finset.univ.filter (R i)).erase (p i)
  have ht : ∀ i, (t i).card = 1 := by
    intro i
    simpa [t,hr i] using Finset.card_erase_of_mem (by simpa using hp i : p i ∈ Finset.univ.filter (R i))
  have hone : ∀ i, ∃ j, t i = {j} := fun i => Finset.card_eq_one.mp (ht i)
  choose q hq using hone
  have hqmem : ∀ i, R i (q i) ∧ q i ≠ p i := by
    intro i
    have hm : q i ∈ t i := by rw [hq i]; simp
    have h := Finset.mem_erase.mp hm
    exact ⟨(Finset.mem_filter.mp h.2).2,h.1⟩
  have hqinj : Function.Injective q := by
    intro i k heq
    let j := q i
    let U := (Finset.univ.filter (fun u => R u j)).erase (p.symm j)
    have hU : U.card = 1 := by
      have hmem : p.symm j ∈ Finset.univ.filter (fun u => R u j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hp (p.symm j)
      simp only [U, Finset.card_erase_of_mem hmem, hc, Nat.reduceSub]
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hU
    have hi : i ∈ U := by
      refine Finset.mem_erase.mpr ⟨?_,by simpa [j] using (hqmem i).1⟩
      intro e
      have : p i = q i := by simpa [j] using congrArg p e
      exact (hqmem i).2 this.symm
    have hk : k ∈ U := by
      refine Finset.mem_erase.mpr ⟨?_,by simpa [j,heq] using (hqmem k).1⟩
      intro e
      have : p k = q k := by simpa [j,heq] using congrArg p e
      exact (hqmem k).2 this.symm
    rw [hv] at hi hk
    exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm
  let Q : Equiv.Perm (Fin n) := Equiv.ofBijective q ⟨hqinj,Finite.surjective_of_injective hqinj⟩
  refine ⟨p,Q,fun i => (hqmem i).2.symm,?_⟩
  intro i j
  constructor
  · intro hij
    by_cases he : j = p i
    · exact Or.inl he
    · apply Or.inr
      have hm : j ∈ t i := Finset.mem_erase.mpr ⟨he,by simpa using hij⟩
      rw [hq i] at hm
      exact Finset.mem_singleton.mp hm
  · rintro (rfl | rfl)
    · exact hp i
    · exact (hqmem i).1

 theorem board_decomposition (n : Nat) (F : Finset (Fin n × Fin n))
    (hr : ∀ i, (Finset.univ.filter (fun j => (i,j) ∈ F)).card = 2)
    (hc : ∀ j, (Finset.univ.filter (fun i => (i,j) ∈ F)).card = 2) :
    ∃ p q : Equiv.Perm (Fin n),
      F = (Finset.univ.image (fun i => (i,p i))) ∪
        (Finset.univ.image (fun i => (i,q i))) ∧
      Disjoint (Finset.univ.image (fun i => (i,p i)))
        (Finset.univ.image (fun i => (i,q i))) := by
  classical
  obtain ⟨p,q,hpq,hR⟩ := regular_two_decomposition n (fun i j => (i,j) ∈ F) hr hc
  have hgraph (r : Equiv.Perm (Fin n)) (i j : Fin n) :
      (i,j) ∈ Finset.univ.image (fun k => (k,r k)) ↔ j = r i := by
    simp [Finset.mem_image, Prod.mk.injEq, eq_comm]
  refine ⟨p,q,?_,?_⟩
  · ext ⟨i,j⟩
    rw [Finset.mem_union,hgraph,hgraph]
    exact hR i j
  · apply Finset.disjoint_left.mpr
    intro ⟨i,j⟩ hi hj
    have hpi := (hgraph p i j).mp hi
    have hqj := (hgraph q i j).mp hj
    exact hpq i (hpi.symm.trans hqj)

end PEqualNP.Outside.L_pcx_522_aux.Decomposition

namespace PEqualNP.Outside.L_pcx_522_aux.TwoMatchings

 theorem choice_dichotomy {α : Type*} (r t : Equiv.Perm α)
    (htrans : ∀ i j, ∃ m : Nat, (r^[m]) i = j)
    (hchoice : ∀ i, t i = i ∨ t i = r i) :
    (∀ i, t i = i) ∨ (∀ i, t i = r i) := by
  have step : ∀ i, t i = r i → t (r i) = r (r i) := by
    intro i hi
    rcases hchoice (r i) with h | h
    · have he : i = r i := t.injective (hi.trans h.symm)
      exact h.trans (congrArg r he)
    · exact h
  classical
  by_cases h : ∃ i, t i = r i
  · obtain ⟨i,hi⟩ := h
    right
    intro j
    obtain ⟨m,hm⟩ := htrans i j
    have hprop : ∀ k : Nat, t ((r^[k]) i) = r ((r^[k]) i) := by
      intro k
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact step _ ih
    exact hm ▸ hprop m
  · left
    intro i
    exact (hchoice i).resolve_right (fun hi => h ⟨i,hi⟩)

 theorem only_two_permutations {n : Nat}
    (F : Finset (Fin n × Fin n)) (p q : Equiv.Perm (Fin n))
    (hF : ∀ i j, (i,j) ∈ F ↔ j = p i ∨ j = q i)
    (htrans : ∀ i j, ∃ h : Fin n, ((fun u => p.symm (q u))^[h.val]) i = j)
    (t : Equiv.Perm (Fin n)) (ht : ∀ i, (i,t i) ∈ F) : t = p ∨ t = q := by
  let r := q.trans p.symm
  let u := t.trans p.symm
  have hrt : ∀ i j, ∃ m : Nat, (r^[m]) i = j := by
    intro i j
    obtain ⟨h,hh⟩ := htrans i j
    exact ⟨h.val,hh⟩
  have hchoice : ∀ i, u i = i ∨ u i = r i := by
    intro i
    rcases (hF i (t i)).mp (ht i) with h | h
    · left
      change p.symm (t i) = i
      rw [h]
      simp
    · right
      change p.symm (t i) = p.symm (q i)
      rw [h]
  rcases choice_dichotomy r u hrt hchoice with h | h
  · left
    apply Equiv.ext
    intro i
    have hh := congrArg p (h i)
    simpa [u] using hh
  · right
    apply Equiv.ext
    intro i
    have hh := congrArg p (h i)
    simpa [u,r] using hh

 theorem subgraph_pm_iff {n : Nat}
    (F : Finset (Fin n × Fin n)) (p q : Equiv.Perm (Fin n))
    (hF : ∀ i j, (i,j) ∈ F ↔ j = p i ∨ j = q i)
    (htrans : ∀ i j, ∃ h : Fin n, ((fun u => p.symm (q u))^[h.val]) i = j)
    (A : Finset (Fin n × Fin n)) (hA : A ⊆ F) :
    (∃ t : Equiv.Perm (Fin n), ∀ i, (i,t i) ∈ A) ↔
      (Finset.univ.image (fun i => (i,p i))) ⊆ A ∨
      (Finset.univ.image (fun i => (i,q i))) ⊆ A := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    rcases only_two_permutations F p q hF htrans t (fun i => hA (ht i)) with h | h
    · subst t
      left
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact ht i
    · subst t
      right
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact ht i
  · rintro (h | h)
    · exact ⟨p,fun i => h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
    · exact ⟨q,fun i => h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩

end PEqualNP.Outside.L_pcx_522_aux.TwoMatchings

namespace PEqualNP.Outside.L_pcx_522_aux.OR

theorem query_iff_two_blockers {E : Type*} [Fintype E] [DecidableEq E]
    (pm : Finset E → Prop) (F P Q S : Finset E)
    (hmono : ∀ {A B}, A ⊆ B → pm A → pm B)
    (hP : P ⊆ F) (hQ : Q ⊆ F)
    (hclass : ∀ A ⊆ F, pm A ↔ P ⊆ A ∨ Q ⊆ A)
    (hS : S ⊆ Finset.univ \ F) :
    (∃ H : Finset E, ∀ X ⊆ Finset.univ \ F,
      pm ((F ∪ X) ∩ H) ↔ (X ∩ S).Nonempty) ↔
    ∃ a ∈ P, ∃ b ∈ Q, ∀ e ∈ S, pm (insert e ((F.erase a).erase b)) := by
  classical
  constructor
  · rintro ⟨H,hH⟩
    have hno : ¬ pm (F ∩ H) := by
      intro hp
      have hx := (hH ∅ (by simp)).mp (by simpa using hp)
      simpa using hx
    have hnP : ¬ P ⊆ F ∩ H := by
      intro h
      exact hno ((hclass _ Finset.inter_subset_left).mpr (Or.inl h))
    have hnQ : ¬ Q ⊆ F ∩ H := by
      intro h
      exact hno ((hclass _ Finset.inter_subset_left).mpr (Or.inr h))
    obtain ⟨a,ha,haH⟩ : ∃ a ∈ P, a ∉ H := by
      by_contra h
      apply hnP
      intro a ha
      exact Finset.mem_inter.mpr ⟨hP ha, by by_contra hn; exact h ⟨a,ha,hn⟩⟩
    obtain ⟨b,hb,hbH⟩ : ∃ b ∈ Q, b ∉ H := by
      by_contra h
      apply hnQ
      intro b hb
      exact Finset.mem_inter.mpr ⟨hQ hb, by by_contra hn; exact h ⟨b,hb,hn⟩⟩
    refine ⟨a,ha,b,hb,?_⟩
    intro e he
    have hxe : ({e} : Finset E) ⊆ Finset.univ \ F := by
      intro x hx
      exact Finset.mem_singleton.mp hx ▸ hS he
    have hp := (hH {e} hxe).mpr (show (({e} : Finset E) ∩ S).Nonempty from ⟨e,by simp [he]⟩)
    apply hmono (A := (F ∪ {e}) ∩ H) (B := insert e ((F.erase a).erase b)) _ hp
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx,hxH⟩
    rcases Finset.mem_union.mp hx with hxF | hxe
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨by intro h; subst x; exact hbH hxH,
        Finset.mem_erase.mpr ⟨by intro h; subst x; exact haH hxH,hxF⟩⟩
    · have heq : x = e := Finset.mem_singleton.mp hxe
      subst x
      exact Finset.mem_insert_self _ _
  · rintro ⟨a,ha,b,hb,hrepair⟩
    let B := (F.erase a).erase b
    have hBF : B ⊆ F := fun _ hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hno : ¬ pm B := by
      intro hp
      rcases (hclass B hBF).mp hp with h | h
      · have hx := h ha
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 rfl
      · have hx := h hb
        exact (Finset.mem_erase.mp hx).1 rfl
    refine ⟨B ∪ S,?_⟩
    intro X hX
    constructor
    · intro hp
      by_contra hn
      apply hno
      apply hmono (A := (F ∪ X) ∩ (B ∪ S)) (B := B) _ hp
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx,hxs⟩
      rcases Finset.mem_union.mp hxs with hxB | hxS
      · exact hxB
      · rcases Finset.mem_union.mp hx with hxF | hxX
        · exact False.elim ((Finset.mem_sdiff.mp (hS hxS)).2 hxF)
        · exact False.elim (hn ⟨x,Finset.mem_inter.mpr ⟨hxX,hxS⟩⟩)
    · rintro ⟨e,he⟩
      rcases Finset.mem_inter.mp he with ⟨heX,heS⟩
      apply hmono (A := insert e B) (B := (F ∪ X) ∩ (B ∪ S)) _ (hrepair e heS)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ heX,Finset.mem_union_right _ heS⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (hBF hxB),Finset.mem_union_left _ hxB⟩

end PEqualNP.Outside.L_pcx_522_aux.OR

namespace PEqualNP.Outside.L_pcx_522_aux.Cycle

theorem no_single_escape {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset α) (t : Equiv.Perm α) (i : α) (hi : i ∈ A)
    (hout : ∀ x, x ≠ i → x ∉ A → t x ∉ A) : t i ∈ A := by
  classical
  by_contra hti
  have hs : A.image t.symm ⊆ A.erase i := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hne : t.symm y ≠ i := by
      intro h
      have : y = t i := by simpa using congrArg t h
      exact hti (this ▸ hy)
    refine Finset.mem_erase.mpr ⟨hne, ?_⟩
    by_contra hn
    exact hout (t.symm y) hne hn (by simpa using hy)
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective A t.symm.injective,
    Finset.card_erase_of_mem hi] at hc
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem single_cycle_of_near_permutations {n : Nat}
    (r : Equiv.Perm (Fin n))
    (hnear : ∀ i j, j ≠ i → j ≠ r i →
      ∃ t : Equiv.Perm (Fin n), t i = j ∧
        ∀ x, x ≠ i → t x = x ∨ t x = r x) :
    ∀ i j, r.SameCycle i j := by
  classical
  intro i j
  by_cases hji : j = i
  · subst j
    exact Equiv.Perm.SameCycle.refl r i
  by_cases hjr : j = r i
  · subst j
    exact (Equiv.Perm.SameCycle.refl r i).apply_right
  obtain ⟨t, ht, hrest⟩ := hnear i j hji hjr
  let A := Finset.univ.filter (fun x => r.SameCycle i x)
  have hi : i ∈ A := by simp [A, Equiv.Perm.SameCycle.refl]
  have htA : t i ∈ A := no_single_escape A t i hi (by
    intro x hxi hx
    have hnc : ¬r.SameCycle i x := by simpa [A] using hx
    rcases hrest x hxi with hh | hh
    · simpa [hh] using hx
    · simpa [A, hh, Equiv.Perm.sameCycle_apply_right] using hnc)
  simpa [A, ht] using htA

theorem bounded_iterate_of_near_permutations {n : Nat}
    (r : Equiv.Perm (Fin n))
    (hnear : ∀ i j, j ≠ i → j ≠ r i →
      ∃ t : Equiv.Perm (Fin n), t i = j ∧
        ∀ x, x ≠ i → t x = x ∨ t x = r x) :
    ∀ i j, ∃ h : Fin n, (r^[h.val]) i = j := by
  intro i j
  have hs := single_cycle_of_near_permutations r hnear i j
  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  have hp : 0 < Function.minimalPeriod r i :=
    Function.minimalPeriod_pos_of_mem_periodicPts (r.injective.mem_periodicPts i)
  have hb : Function.minimalPeriod r i ≤ n := by
    simpa using (Function.minimalPeriod_le_card (f := r) (x := i))
  refine ⟨⟨k % Function.minimalPeriod r i, lt_of_lt_of_le (Nat.mod_lt _ hp) hb⟩, ?_⟩
  exact Function.iterate_mod_minimalPeriod_eq.trans hk

theorem background_one_cycle {n : Nat}
    (F : Finset (Fin n × Fin n)) (p q : Equiv.Perm (Fin n))
    (hF : ∀ i j, (i,j) ∈ F ↔ j = p i ∨ j = q i)
    (hread : ∀ i j, (i,j) ∉ F →
      ∃ t : Equiv.Perm (Fin n), t i = j ∧
        ∀ x, x ≠ i → (x,t x) ∈ F) :
    ∀ i j, ∃ h : Fin n, ((fun u => p.symm (q u))^[h.val]) i = j := by
  let r : Equiv.Perm (Fin n) := q.trans p.symm
  change ∀ i j, ∃ h : Fin n, (r^[h.val]) i = j
  apply bounded_iterate_of_near_permutations r
  intro i j hji hjr
  have he : (i,p j) ∉ F := by
    intro hm
    rcases (hF i (p j)).mp hm with hh | hh
    · exact hji (p.injective hh)
    · apply hjr
      change j = p.symm (q i)
      rw [← hh]
      simp
  obtain ⟨t, ht, hrest⟩ := hread i (p j) he
  refine ⟨t.trans p.symm, ?_, ?_⟩
  · change p.symm (t i) = j
    rw [ht]
    simp
  · intro x hxi
    rcases (hF x (t x)).mp (hrest x hxi) with hh | hh
    · left
      change p.symm (t x) = x
      rw [hh]
      simp
    · right
      change p.symm (t x) = p.symm (q x)
      rw [hh]

end PEqualNP.Outside.L_pcx_522_aux.Cycle

namespace PEqualNP.Outside.L_pcx_522_aux.Structural
theorem structural_and_queries : ∀ n : Nat, 4 ≤ n →
  let E := Fin n × Fin n
  let pm := fun A : Finset E =>
    ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A
  ∀ F : Finset E, F.card ≤ 2*n →
    let D := Finset.univ \ F
    let query := fun S : Finset E => ∃ H : Finset E,
      ∀ X ⊆ D, pm ((F ∪ X) ∩ H) ↔ (X ∩ S).Nonempty
    (∀ e ∈ D, query {e}) →
    ∃ p q : Equiv.Perm (Fin n),
      let P := Finset.univ.image (fun i => (i, p i))
      let Q := Finset.univ.image (fun i => (i, q i))
      F = P ∪ Q ∧ Disjoint P Q ∧
      (∀ i j : Fin n, ∃ h : Fin n, ((fun u => p.symm (q u))^[h.val]) i = j) ∧
      (∀ S ⊆ D, query S ↔ ∃ a ∈ P, ∃ b ∈ Q,
        ∀ e ∈ S, pm (insert e ((F.erase a).erase b))) := by
  classical
  intro n hn
  try dsimp only
  intro F hcard
  try dsimp only
  intro hread
  change (∀ e ∈ Finset.univ \ F, PEqualNP.Outside.L_pcx_522_aux.Singleton.Query n F {e}) at hread
  have hnear := PEqualNP.Outside.L_pcx_522_aux.Degrees.near_of_singletons hread
  obtain ⟨hr,hc⟩ := PEqualNP.Outside.L_pcx_522_aux.Degrees.neighbor_exact_two hn hcard hnear
  obtain ⟨p,q,hneq,hF⟩ := PEqualNP.Outside.L_pcx_522_aux.Decomposition.regular_two_decomposition n
    (fun i j => (i,j) ∈ F) hr hc
  let P : Finset (Fin n × Fin n) := Finset.univ.image (fun i => (i,p i))
  let Q : Finset (Fin n × Fin n) := Finset.univ.image (fun i => (i,q i))
  have hgraph (r : Equiv.Perm (Fin n)) (i j : Fin n) :
      (i,j) ∈ Finset.univ.image (fun k => (k,r k)) ↔ j = r i := by
    simp [Finset.mem_image, Prod.mk.injEq, eq_comm]
  have hP : P ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (hF i (p i)).mpr (Or.inl rfl)
  have hQ : Q ⊆ F := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (hF i (q i)).mpr (Or.inr rfl)
  have hUnion : F = P ∪ Q := by
    ext ⟨i,j⟩
    simp only [Finset.mem_union,P,Q,hgraph]
    exact hF i j
  have hdisjoint : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro ⟨i,j⟩ hi hj
    have hpi := (hgraph p i j).mp hi
    have hqj := (hgraph q i j).mp hj
    exact hneq i (hpi.symm.trans hqj)
  have hcycle := PEqualNP.Outside.L_pcx_522_aux.Cycle.background_one_cycle F p q hF hnear
  refine ⟨p,q,hUnion,hdisjoint,hcycle,?_⟩
  intro S hS
  exact PEqualNP.Outside.L_pcx_522_aux.OR.query_iff_two_blockers
    (fun A => ∃ t : Equiv.Perm (Fin n), ∀ i, (i,t i) ∈ A) F P Q S
    (fun {A B} h ⟨t,ht⟩ => ⟨t,fun i => h (ht i)⟩) hP hQ
    (fun A hA => PEqualNP.Outside.L_pcx_522_aux.TwoMatchings.subgraph_pm_iff F p q hF hcycle A hA) hS
end PEqualNP.Outside.L_pcx_522_aux.Structural
namespace PEqualNP.Outside.L_pcx_522_aux.Transport
open PEqualNP.Outside.L_pcx_522_aux.Singleton
open PEqualNP.Outside.L_pcx_522_aux.Degrees

def pull {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => (f e.1,g e.2) ∈ A)

def point {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : Fin n × Fin n :=
  (f.symm e.1,g.symm e.2)

@[simp] theorem mem_pull {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) : e ∈ pull f g A ↔ (f e.1,g e.2) ∈ A := by simp [pull]

theorem pull_card {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    (pull f g A).card = A.card := by
  apply Finset.card_bij (fun e _ => (f e.1,g e.2))
  · intro e he; exact (mem_pull f g A e).mp he
  · intro a ha b hb hh
    apply Prod.ext
    · exact f.injective (congrArg Prod.fst hh)
    · exact g.injective (congrArg Prod.snd hh)
  · intro e he
    exact ⟨point f g e,by simpa [point] using he,by simp [point]⟩

theorem pm_pull_iff {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    PM n A ↔ PM n (pull f g A) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨(f.trans t).trans g.symm,?_⟩
    intro i
    apply (mem_pull f g A _).mpr
    simpa using ht (f i)
  · rintro ⟨t,ht⟩
    refine ⟨(f.symm.trans t).trans g,?_⟩
    intro i
    have hh := (mem_pull f g A _).mp (ht (f.symm i))
    simpa using hh

theorem near_pull {n} (f g : Equiv.Perm (Fin n)) {F : Finset (Fin n × Fin n)}
    (h : Near F) : Near (pull f g F) := by
  intro i j he
  obtain ⟨p,hp,ho⟩ := h (f i) (g j) (by simpa using he)
  refine ⟨(f.trans p).trans g.symm,?_,?_⟩
  · simpa using congrArg g.symm hp
  · intro r hr
    apply (mem_pull f g F _).mpr
    have hn : f r ≠ f i := fun hh => hr (f.injective hh)
    simpa using ho (f r) hn

@[simp] theorem pull_union {n} (f g : Equiv.Perm (Fin n)) (A B : Finset (Fin n × Fin n)) :
    pull f g (A ∪ B) = pull f g A ∪ pull f g B := by
  ext e; simp
@[simp] theorem pull_inter {n} (f g : Equiv.Perm (Fin n)) (A B : Finset (Fin n × Fin n)) :
    pull f g (A ∩ B) = pull f g A ∩ pull f g B := by
  ext e; simp
@[simp] theorem pull_sdiff {n} (f g : Equiv.Perm (Fin n)) (A B : Finset (Fin n × Fin n)) :
    pull f g (A \ B) = pull f g A \ pull f g B := by
  ext e; simp
@[simp] theorem pull_univ {n} (f g : Equiv.Perm (Fin n)) :
    pull f g (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ := by
  ext e; simp

@[simp] theorem pull_singleton {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    pull f g {e} = {point f g e} := by
  ext ⟨a,b⟩
  simp [pull,point,Prod.ext_iff,Equiv.apply_eq_iff_eq_symm_apply]

@[simp] theorem pull_insert {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n)
    (A : Finset (Fin n × Fin n)) : pull f g (insert e A) = insert (point f g e) (pull f g A) := by
  rw [← Finset.singleton_union,pull_union,pull_singleton,Finset.singleton_union]

@[simp] theorem pull_erase {n} (f g : Equiv.Perm (Fin n)) (e : Fin n × Fin n)
    (A : Finset (Fin n × Fin n)) : pull f g (A.erase e) = (pull f g A).erase (point f g e) := by
  rw [← Finset.sdiff_singleton_eq_erase,pull_sdiff,pull_singleton,Finset.sdiff_singleton_eq_erase]

@[simp] theorem pull_inverse {n} (f g : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    pull f.symm g.symm (pull f g A) = A := by
  ext ⟨a,b⟩
  simp

theorem near_pull_iff {n} (f g : Equiv.Perm (Fin n)) (F : Finset (Fin n × Fin n)) :
    Near F ↔ Near (pull f g F) := by
  constructor
  · exact near_pull f g
  · intro h
    have hh := near_pull f.symm g.symm h
    simpa using hh

end PEqualNP.Outside.L_pcx_522_aux.Transport

namespace PEqualNP.Outside.L_pcx_522_aux.Cut

theorem product_bound (m a : Nat) (ha : a ≤ m) :
    a * (m-a) ≤ m^2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have hm : a + (m-a) = m := by omega
  have hs : 0 ≤ ((a : Int) - (m-a))^2 := sq_nonneg _
  have hi : ((a : Int) + (m-a)) = m := by exact_mod_cast hm
  have hb : ((a : Int) * (m-a)) * 4 ≤ (m : Int)^2 := by nlinarith
  exact_mod_cast hb

theorem middle_product (m : Nat) :
    (m/2) * (m-m/2) = m^2 / 4 := by
  have hs : m/2 + (m-m/2) = m := by omega
  have hm : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  rcases hm with hm | hm
  · have he : m^2 = ((m/2)*(m-m/2))*4 := by nlinarith
    rw [he, Nat.mul_div_cancel _ (by decide)]
  · have he : m^2 = ((m/2)*(m-m/2))*4+1 := by nlinarith
    omega

theorem cut_product_bound (n d : Nat) (hd : d < n) :
    (d+1)*(n-d)-2 ≤ (n+1)^2/4-2 := by
  have h := product_bound (n+1) (d+1) (by omega)
  have he : n+1-(d+1) = n-d := by omega
  rw [he] at h
  omega

theorem middle_cut (n : Nat) (hn : 4 ≤ n) :
    ∃ d < n, (d+1)*(n-d)-2 = (n+1)^2/4-2 := by
  refine ⟨(n+1)/2-1, by omega, ?_⟩
  have hp : (n+1)/2-1+1 = (n+1)/2 := by omega
  have hs : n-((n+1)/2-1) = n+1-(n+1)/2 := by omega
  rw [hp, hs, middle_product]

theorem downward_card_range {α : Type} [DecidableEq α]
    (P : Finset α → Prop) (M : Nat)
    (hdown : ∀ S T, S ⊆ T → P T → P S)
    (hbound : ∀ S, P S → S.card ≤ M)
    (hmax : ∃ T, T.card = M ∧ P T) :
    ∀ s, (∃ S, S.card = s ∧ P S) ↔ s ≤ M := by
  intro s
  constructor
  · rintro ⟨S, hs, hS⟩
    simpa [hs] using hbound S hS
  · intro hs
    obtain ⟨T, hT, hpT⟩ := hmax
    obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (by omega : s ≤ T.card)
    exact ⟨S, hS, hdown S T hST hpT⟩

theorem rectangle_minus_pair_card {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (a b : α × β)
    (ha : a ∈ A ×ˢ B) (hb : b ∈ A ×ˢ B) (hab : a ≠ b) :
    ((A ×ˢ B) \ {a,b}).card = A.card * B.card - 2 := by
  have hs : ({a,b} : Finset (α × β)) ⊆ A ×ˢ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · have he : x = b := Finset.mem_singleton.mp hx
      exact he ▸ hb
  rw [Finset.card_sdiff_of_subset hs, Finset.card_product]
  simp [hab]

end PEqualNP.Outside.L_pcx_522_aux.Cut

namespace PEqualNP.Outside.L_pcx_522_aux.Repair

theorem repair_crosses_hall_gap {n : Nat}
    (A B : Finset (Fin n)) (G : Finset (Fin n × Fin n))
    (hgap : B.card < A.card)
    (hclosed : ∀ x ∈ A, ∀ y, (x,y) ∈ G → y ∈ B)
    (e : Fin n × Fin n)
    (hrepair : ∃ t : Equiv.Perm (Fin n), ∀ x, (x,t x) ∈ insert e G) :
    e.1 ∈ A ∧ e.2 ∉ B := by
  classical
  obtain ⟨t, ht⟩ := hrepair
  by_contra hn
  have hs : A.image t ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_insert.mp (ht x) with he | hg
    · have hr : x = e.1 := congrArg Prod.fst he
      have hc : t x = e.2 := congrArg Prod.snd he
      have hcol : e.2 ∈ B := by
        by_contra hnb
        exact hn ⟨hr ▸ hx, hnb⟩
      exact hc ▸ hcol
    · exact hclosed x hx (t x) hg
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective A t.injective] at hc
  omega

theorem repair_set_subset_rectangle {n : Nat}
    (A B : Finset (Fin n)) (G S : Finset (Fin n × Fin n))
    (hgap : B.card < A.card)
    (hclosed : ∀ x ∈ A, ∀ y, (x,y) ∈ G → y ∈ B)
    (hrepair : ∀ e ∈ S, ∃ t : Equiv.Perm (Fin n), ∀ x, (x,t x) ∈ insert e G) :
    S ⊆ A ×ˢ (Finset.univ \ B) := by
  classical
  intro e he
  obtain ⟨ha, hb⟩ := repair_crosses_hall_gap A B G hgap hclosed e (hrepair e he)
  exact Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩

theorem repair_set_card_bound {n : Nat}
    (A B : Finset (Fin n)) (G S : Finset (Fin n × Fin n))
    (hgap : B.card < A.card)
    (hclosed : ∀ x ∈ A, ∀ y, (x,y) ∈ G → y ∈ B)
    (hrepair : ∀ e ∈ S, ∃ t : Equiv.Perm (Fin n), ∀ x, (x,t x) ∈ insert e G) :
    S.card ≤ A.card * (n-B.card) := by
  classical
  have h := Finset.card_le_card (repair_set_subset_rectangle A B G S hgap hclosed hrepair)
  simpa only [Finset.card_product,
    Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ, Fintype.card_fin] using h

theorem unique_crossing {n : Nat}
    (A B : Finset (Fin n)) (t : Equiv.Perm (Fin n)) (u : Fin n)
    (hsize : A.card = B.card+1) (hu : u ∈ A) (htu : t u ∉ B)
    (hpre : ∀ x, t x ∈ B → x ∈ A) :
    ∀ x ∈ A, t x ∉ B → x = u := by
  classical
  have hs : B.image t.symm ⊆ A.erase u := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have ht : t (t.symm y) ∈ B := by simpa using hy
    refine Finset.mem_erase.mpr ⟨?_, hpre _ ht⟩
    intro he
    exact htu (he ▸ ht)
  have heq : B.image t.symm = A.erase u := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injective B t.symm.injective,
      Finset.card_erase_of_mem hu]
    omega
  intro x hx htx
  by_contra hne
  have him : x ∈ B.image t.symm := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hne, hx⟩
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp him
  apply htx
  rw [← he]
  simpa using hy

theorem repair_after_two_crossings {n : Nat}
    (F : Finset (Fin n × Fin n)) (A B : Finset (Fin n))
    (a b e : Fin n × Fin n)
    (hsize : A.card = B.card+1)
    (hnoin : ∀ x y, (x,y) ∈ F → y ∈ B → x ∈ A)
    (ha : a.1 ∈ A ∧ a.2 ∉ B) (hb : b.1 ∈ A ∧ b.2 ∉ B)
    (he : e.1 ∈ A ∧ e.2 ∉ B) (hea : e ≠ a) (heb : e ≠ b)
    (hnear : ∃ t : Equiv.Perm (Fin n), t e.1 = e.2 ∧
      ∀ x, x ≠ e.1 → (x,t x) ∈ F) :
    ∃ t : Equiv.Perm (Fin n), ∀ x,
      (x,t x) ∈ insert e ((F.erase a).erase b) := by
  classical
  obtain ⟨t, ht, hrest⟩ := hnear
  have hpre : ∀ x, t x ∈ B → x ∈ A := by
    intro x hx
    by_cases hxe : x = e.1
    · subst x
      exact he.1
    · exact hnoin x (t x) (hrest x hxe) hx
  have huniq := unique_crossing A B t e.1 hsize he.1 (by simpa [ht] using he.2) hpre
  have havoid (c : Fin n × Fin n) (hc : c.1 ∈ A ∧ c.2 ∉ B)
      (hce : e ≠ c) : ∀ x, (x,t x) ≠ c := by
    intro x hx
    have hrow : x = c.1 := congrArg Prod.fst hx
    have hcol : t x = c.2 := congrArg Prod.snd hx
    have hu : x = e.1 := huniq x (hrow ▸ hc.1) (by simpa [hcol] using hc.2)
    apply hce
    apply Prod.ext
    · exact hu.symm.trans hrow
    · exact ht.symm.trans ((congrArg t hu).symm.trans hcol)
  refine ⟨t, ?_⟩
  intro x
  by_cases hxe : x = e.1
  · have heq : (x,t x) = e := Prod.ext hxe (by simpa [hxe] using ht)
    exact Finset.mem_insert.mpr (Or.inl heq)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
      ⟨havoid b hb heb x, Finset.mem_erase.mpr ⟨havoid a ha hea x, hrest x hxe⟩⟩))

end PEqualNP.Outside.L_pcx_522_aux.Repair

namespace PEqualNP.Outside.L_pcx_522_aux.Orbit

open Function

theorem period_eq_n {n : Nat} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) :
    minimalPeriod r i = n := by
  have hp : 0 < minimalPeriod r i :=
    minimalPeriod_pos_of_mem_periodicPts (r.injective.mem_periodicPts i)
  let f : Fin (minimalPeriod r i) → Fin n := fun k => (r^[k.val]) i
  have hf : Surjective f := by
    intro j
    obtain ⟨k, hk⟩ := htrans j
    refine ⟨⟨k.val % minimalPeriod r i, Nat.mod_lt _ hp⟩, ?_⟩
    exact iterate_mod_minimalPeriod_eq.trans hk
  have hl := Fintype.card_le_of_surjective f hf
  have hu : minimalPeriod r i ≤ n := by
    simpa using (minimalPeriod_le_card (f := r) (x := i))
  simp only [Fintype.card_fin] at hl
  omega

noncomputable def coordinates {n : Nat} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun k : Fin n => (r^[k.val]) i) (by
    have hp := period_eq_n r i htrans
    constructor
    · intro a b hab
      apply Fin.ext
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by simpa [hp] using a.isLt) (by simpa [hp] using b.isLt)).mp hab
    · exact htrans)

theorem coordinates_apply {n : Nat} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) (k : Fin n) :
    coordinates r i htrans k = (r^[k.val]) i := rfl

theorem coordinates_zero {n : Nat} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) (hn : 0 < n) :
    coordinates r i htrans ⟨0, hn⟩ = i := rfl

theorem coordinates_succ {n : Nat} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) (k : Fin n) :
    r (coordinates r i htrans k) =
      coordinates r i htrans ⟨(k.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by
  change r ((r^[k.val]) i) = (r^[(k.val+1)%n]) i
  rw [← iterate_succ_apply' r k.val i]
  have hp := period_eq_n r i htrans
  simpa only [hp] using
    (iterate_mod_minimalPeriod_eq (f := r) (x := i) (n := k.val+1)).symm

end PEqualNP.Outside.L_pcx_522_aux.Orbit

namespace PEqualNP.Outside.L_pcx_522_aux.Canonical

def cyclicSucc {n : Nat} (x : Fin n) : Fin n :=
  ⟨(x.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem cut_closed {n : Nat} (z d : Fin n) (hz : z.val = 0)
    (G : Finset (Fin n × Fin n))
    (hG : ∀ x y, (x,y) ∈ G →
      (y = x ∨ y = cyclicSucc x) ∧ (x,y) ≠ (z,z) ∧
        (x,y) ≠ (d,cyclicSucc d)) :
    ∀ x ∈ Finset.Iic d, ∀ y, (x,y) ∈ G →
      y ∈ (Finset.Iic d).erase z := by
  intro x hx y hy
  have hxd : x ≤ d := Finset.mem_Iic.mp hx
  obtain ⟨he, h0, hd⟩ := hG x y hy
  rcases he with rfl | rfl
  · refine Finset.mem_erase.mpr ⟨?_, hx⟩
    intro heq
    exact h0 (Prod.ext heq heq)
  · have hne : x ≠ d := by
      intro h
      subst x
      exact hd rfl
    have hlt : x.val < d.val := by
      have hle : x.val ≤ d.val := hxd
      have hn : x.val ≠ d.val := fun h => hne (Fin.ext h)
      omega
    have hv : (cyclicSucc x).val = x.val+1 := by
      exact Nat.mod_eq_of_lt (by omega)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Iic.mpr ?_⟩
    · intro h
      have heq := congrArg Fin.val h
      rw [hv, hz] at heq
      omega
    · change (cyclicSucc x).val ≤ d.val
      rw [hv]
      omega

theorem cut_gap {n : Nat} (z d : Fin n) (hz : z.val = 0) :
    ((Finset.Iic d).erase z).card < (Finset.Iic d).card := by
  have hm : z ∈ Finset.Iic d := Finset.mem_Iic.mpr (by change z.val ≤ d.val; omega)
  exact Finset.card_erase_lt_of_mem hm

theorem cut_sizes {n : Nat} (z d : Fin n) (hz : z.val = 0) :
    (Finset.Iic d).card = d.val+1 ∧ ((Finset.Iic d).erase z).card = d.val := by
  have hm : z ∈ Finset.Iic d := Finset.mem_Iic.mpr (by change z.val ≤ d.val; omega)
  constructor
  · exact Fin.card_Iic d
  · rw [Finset.card_erase_of_mem hm, Fin.card_Iic]
    omega

theorem cut_noincoming {n : Nat} (z d : Fin n) (hz : z.val = 0)
    (F : Finset (Fin n × Fin n))
    (hF : ∀ x y, (x,y) ∈ F → y = x ∨ y = cyclicSucc x) :
    ∀ x y, (x,y) ∈ F → y ∈ (Finset.Iic d).erase z →
      x ∈ Finset.Iic d := by
  intro x y hxy hy
  obtain ⟨hyne, hyle⟩ := Finset.mem_erase.mp hy
  have hlefin : y ≤ d := Finset.mem_Iic.mp hyle
  have hval : y.val ≤ d.val := hlefin
  rcases hF x y hxy with he | he
  · subst y
    exact hyle
  · subst y
    have hv : (cyclicSucc x).val = x.val+1 := by
      by_cases hw : x.val+1 < n
      · exact Nat.mod_eq_of_lt hw
      · have heq : x.val+1 = n := by omega
        have heqz : cyclicSucc x = z := by
          apply Fin.ext
          simp [cyclicSucc, heq, hz]
        exact False.elim (hyne heqz)
    apply Finset.mem_Iic.mpr
    change x.val ≤ d.val
    rw [hv] at hval
    omega

theorem cut_crossings {n : Nat} (hn : 2 ≤ n) (z d : Fin n) (hz : z.val = 0) :
    z ∈ Finset.Iic d ∧ z ∉ (Finset.Iic d).erase z ∧
    d ∈ Finset.Iic d ∧ cyclicSucc d ∉ (Finset.Iic d).erase z ∧
    (z,z) ≠ (d,cyclicSucc d) := by
  have hzA : z ∈ Finset.Iic d := Finset.mem_Iic.mpr (by change z.val ≤ d.val; omega)
  refine ⟨hzA, by simp, by simp, ?_, ?_⟩
  · intro hm
    obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hm
    have hlefin : cyclicSucc d ≤ d := Finset.mem_Iic.mp hle
    have hval : (cyclicSucc d).val ≤ d.val := hlefin
    by_cases hw : d.val+1 < n
    · have he : (cyclicSucc d).val = d.val+1 := Nat.mod_eq_of_lt hw
      omega
    · have he : d.val+1 = n := by omega
      apply hne
      apply Fin.ext
      simp [cyclicSucc, he, hz]
  · intro he
    have hd : d.val = 0 := by
      have h := congrArg (fun e : Fin n × Fin n => e.1.val) he
      change z.val = d.val at h
      omega
    have hc := congrArg (fun e : Fin n × Fin n => e.2.val) he
    change z.val = (cyclicSucc d).val at hc
    have hs : (cyclicSucc d).val = 1 := by
      change (d.val+1)%n = 1
      rw [hd]
      exact Nat.mod_eq_of_lt (by omega)
    omega

end PEqualNP.Outside.L_pcx_522_aux.Canonical
namespace PEqualNP.Outside.L_pcx_522_aux.Count

open PEqualNP.Outside.L_pcx_522_aux.Canonical PEqualNP.Outside.L_pcx_522_aux.Repair
  PEqualNP.Outside.L_pcx_522_aux.Cut

theorem canonical_repair_set {n : Nat} (hn : 4 ≤ n) (z d : Fin n) (hz : z.val = 0)
    (F : Finset (Fin n × Fin n))
    (hF : ∀ x y, (x,y) ∈ F ↔ y = x ∨ y = cyclicSucc x)
    (hnear : ∀ x y, (x,y) ∉ F → ∃ t : Equiv.Perm (Fin n),
      t x = y ∧ ∀ u, u ≠ x → (u,t u) ∈ F) :
    ∃ S : Finset (Fin n × Fin n), S ⊆ Finset.univ \ F ∧
      S.card = (d.val+1)*(n-d.val)-2 ∧
      ∀ e ∈ Finset.univ \ F,
        (∃ t : Equiv.Perm (Fin n), ∀ x,
          (x,t x) ∈ insert e ((F.erase (z,z)).erase (d,cyclicSucc d))) ↔ e ∈ S := by
  classical
  let A := Finset.Iic d
  let B := A.erase z
  let a := (z,z)
  let b := (d,cyclicSucc d)
  let G := (F.erase a).erase b
  let R := A ×ˢ (Finset.univ \ B)
  let S := R \ {a,b}
  have hgf : ∀ x y, (x,y) ∈ G →
      (y=x ∨ y=cyclicSucc x) ∧ (x,y) ≠ (z,z) ∧ (x,y) ≠ (d,cyclicSucc d) := by
    intro x y h
    obtain ⟨hb,ha⟩ := Finset.mem_erase.mp h
    obtain ⟨ha,hmem⟩ := Finset.mem_erase.mp ha
    exact ⟨(hF x y).mp hmem,ha,hb⟩
  have hclosed : ∀ x ∈ A, ∀ y, (x,y) ∈ G → y ∈ B := cut_closed z d hz G hgf
  have hgap : B.card < A.card := cut_gap z d hz
  have hsizes := cut_sizes z d hz
  have hsize : A.card = B.card+1 := by dsimp [A,B]; omega
  obtain ⟨hzA,hzB,hdA,hdB,hab⟩ := cut_crossings (by omega : 2 ≤ n) z d hz
  have haR : a ∈ R := Finset.mem_product.mpr
    ⟨hzA,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hzB⟩⟩
  have hbR : b ∈ R := Finset.mem_product.mpr
    ⟨hdA,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hdB⟩⟩
  have haF : a ∈ F := (hF z z).mpr (Or.inl rfl)
  have hbF : b ∈ F := (hF d (cyclicSucc d)).mpr (Or.inr rfl)
  have hSD : S ⊆ Finset.univ \ F := by
    intro e he
    obtain ⟨heR,hecut⟩ := Finset.mem_sdiff.mp he
    have hea : e ≠ a := by intro h; exact hecut (by simp [h])
    have heb : e ≠ b := by intro h; exact hecut (by simp [h])
    obtain ⟨heA,heB⟩ := Finset.mem_product.mp heR
    have heB' : e.2 ∉ B := (Finset.mem_sdiff.mp heB).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro heF
    have heG : e ∈ G := Finset.mem_erase.mpr ⟨heb,Finset.mem_erase.mpr ⟨hea,heF⟩⟩
    exact heB' (hclosed e.1 heA e.2 heG)
  refine ⟨S,hSD,?_,?_⟩
  · have hcard := rectangle_minus_pair_card A (Finset.univ \ B) a b haR hbR hab
    have hcB : (Finset.univ \ B).card = n-d.val := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin]
      dsimp [B,A]
      rw [hsizes.2]
    change (R \ {a,b}).card = _
    rw [hcard,hcB]
    dsimp [A]
    rw [hsizes.1]
  · intro e heD
    constructor
    · intro hp
      have hc := repair_crosses_hall_gap A B G hgap hclosed e hp
      have heR : e ∈ R := Finset.mem_product.mpr
        ⟨hc.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc.2⟩⟩
      have heF : e ∉ F := (Finset.mem_sdiff.mp heD).2
      refine Finset.mem_sdiff.mpr ⟨heR,?_⟩
      intro hm
      rcases Finset.mem_insert.mp hm with heq | heq
      · exact heF (heq ▸ haF)
      · exact heF ((Finset.mem_singleton.mp heq) ▸ hbF)
    · intro heS
      have heR := (Finset.mem_sdiff.mp heS).1
      have hcuts := (Finset.mem_sdiff.mp heS).2
      obtain ⟨heA,heB⟩ := Finset.mem_product.mp heR
      apply repair_after_two_crossings F A B a b e hsize
        (cut_noincoming z d hz F (fun x y h => (hF x y).mp h))
        ⟨hzA,hzB⟩ ⟨hdA,hdB⟩ ⟨heA,(Finset.mem_sdiff.mp heB).2⟩
        (by intro h; exact hcuts (by simp [h]))
        (by intro h; exact hcuts (by simp [h]))
      exact hnear e.1 e.2 (Finset.mem_sdiff.mp heD).2

end PEqualNP.Outside.L_pcx_522_aux.Count
namespace PEqualNP.Outside.L_pcx_522_aux.Transfer

open PEqualNP.Outside.L_pcx_522_aux.Singleton PEqualNP.Outside.L_pcx_522_aux.Degrees
  PEqualNP.Outside.L_pcx_522_aux.Transport PEqualNP.Outside.L_pcx_522_aux.Canonical
  PEqualNP.Outside.L_pcx_522_aux.Count

theorem transport_cutset {n : Nat} (hn : 4 ≤ n)
    (F : Finset (Fin n × Fin n)) (hnear : Near F)
    (f g : Equiv.Perm (Fin n)) (z d : Fin n) (hz : z.val = 0)
    (hnorm : ∀ x y, (x,y) ∈ pull f g F ↔ y = x ∨ y = cyclicSucc x)
    (a b : Fin n × Fin n) (ha : point f g a = (z,z))
    (hb : point f g b = (d,cyclicSucc d)) :
    ∃ S : Finset (Fin n × Fin n), S ⊆ Finset.univ \ F ∧
      S.card = (d.val+1)*(n-d.val)-2 ∧
      ∀ e ∈ Finset.univ \ F,
        PM n (insert e ((F.erase a).erase b)) ↔ e ∈ S := by
  classical
  obtain ⟨K,hKD,hcard,hK⟩ := canonical_repair_set hn z d hz (pull f g F)
    hnorm (near_pull f g hnear)
  let S := pull f.symm g.symm K
  have hSK : pull f g S = K := by
    simpa [S] using pull_inverse f.symm g.symm K
  have hmem (e : Fin n × Fin n) : point f g e ∈ K ↔ e ∈ S := by
    rw [← hSK]
    simp [point]
  have hSD : S ⊆ Finset.univ \ F := by
    intro e he
    have hk := hKD ((hmem e).mpr he)
    simpa [point] using hk
  refine ⟨S,hSD,?_,?_⟩
  · have hc := pull_card f g S
    rw [hSK,hcard] at hc
    exact hc.symm
  · intro e he
    have he0 : point f g e ∈ Finset.univ \ pull f g F := by
      simpa [point] using he
    have hh := pm_pull_iff f g (insert e ((F.erase a).erase b))
    have hpm : PM n (insert e ((F.erase a).erase b)) ↔
        PM n (insert (point f g e)
          (((pull f g F).erase (z,z)).erase (d,cyclicSucc d))) := by
      simpa only [pull_insert,pull_erase,ha,hb] using hh
    exact hpm.trans ((hK (point f g e) he0).trans (hmem e))

end PEqualNP.Outside.L_pcx_522_aux.Transfer
namespace PEqualNP.Outside.L_pcx_522_aux.Normalization
open PEqualNP.Outside.L_pcx_522_aux.Transport
open PEqualNP.Outside.L_pcx_522_aux.Canonical
open PEqualNP.Outside.L_pcx_522_aux.Orbit

theorem q_coordinates {n} (f p q : Equiv.Perm (Fin n))
    (hstep : ∀ x, (q.trans p.symm) (f x) = f (cyclicSucc x)) :
    ∀ x, q (f x) = p (f (cyclicSucc x)) := by
  intro x
  have hh := congrArg p (hstep x)
  simpa using hh

theorem normalized_membership {n} (f p q : Equiv.Perm (Fin n))
    (F : Finset (Fin n × Fin n))
    (hF : ∀ a b, (a,b) ∈ F ↔ b = p a ∨ b = q a)
    (hstep : ∀ x, (q.trans p.symm) (f x) = f (cyclicSucc x)) :
    ∀ x y, (x,y) ∈ pull f (f.trans p) F ↔ y = x ∨ y = cyclicSucc x := by
  have hq := q_coordinates f p q hstep
  intro x y
  rw [mem_pull,hF]
  change (p (f y) = p (f x) ∨ p (f y) = q (f x)) ↔ _
  constructor
  · rintro (hh | hh)
    · exact Or.inl (f.injective (p.injective hh))
    · exact Or.inr (f.injective (p.injective (hh.trans (hq x))))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (hq x).symm

theorem point_p {n} (f p : Equiv.Perm (Fin n)) (i : Fin n) :
    point f (f.trans p) (i,p i) = (f.symm i,f.symm i) := by
  simp [point]

theorem point_q {n} (f p q : Equiv.Perm (Fin n))
    (hstep : ∀ x, (q.trans p.symm) (f x) = f (cyclicSucc x)) (j : Fin n) :
    point f (f.trans p) (j,q j) = (f.symm j,cyclicSucc (f.symm j)) := by
  apply Prod.ext
  · rfl
  · change (f.trans p).symm (q j) = cyclicSucc (f.symm j)
    apply (f.trans p).injective
    have hh := q_coordinates f p q hstep (f.symm j)
    simpa using hh

theorem actual_coordinate_steps {n} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) :
    ∀ x, r (coordinates r i htrans x) = coordinates r i htrans (cyclicSucc x) := by
  intro x
  exact coordinates_succ r i htrans x

theorem zero_coordinate {n} (r : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, (r^[k.val]) i = j) :
    (coordinates r i htrans).symm i = ⟨0,Nat.zero_lt_of_lt i.isLt⟩ := by
  apply (coordinates r i htrans).injective
  simp only [Equiv.apply_symm_apply]
  exact (coordinates_zero r i htrans _).symm

theorem normalize_board {n} (p q : Equiv.Perm (Fin n)) (i : Fin n)
    (htrans : ∀ j, ∃ k : Fin n, ((q.trans p.symm)^[k.val]) i = j)
    (F : Finset (Fin n × Fin n))
    (hF : ∀ a b, (a,b) ∈ F ↔ b = p a ∨ b = q a) :
    let f := coordinates (q.trans p.symm) i htrans
    ∀ x y, (x,y) ∈ pull f (f.trans p) F ↔ y = x ∨ y = cyclicSucc x := by
  dsimp only
  exact normalized_membership _ p q F hF (actual_coordinate_steps _ i htrans)

theorem normalize_cuts {n} (p q : Equiv.Perm (Fin n)) (i j : Fin n)
    (htrans : ∀ k, ∃ h : Fin n, ((q.trans p.symm)^[h.val]) i = k) :
    let f := coordinates (q.trans p.symm) i htrans
    let g := f.trans p
    let z := f.symm i
    let d := f.symm j
    z.val = 0 ∧ point f g (i,p i) = (z,z) ∧
      point f g (j,q j) = (d,cyclicSucc d) := by
  dsimp only
  refine ⟨?_,point_p _ p i,?_⟩
  · rw [zero_coordinate]
  · exact point_q _ p q (actual_coordinate_steps _ i htrans) j

end PEqualNP.Outside.L_pcx_522_aux.Normalization

namespace PEqualNP.Outside.L_pcx_522_aux.CardRange

theorem cut_card_range {E : Type*} [DecidableEq E]
    (D P Q : Finset E) (query : Finset E → Prop)
    (repair : E → E → E → Prop) (M : Nat)
    (hquery : ∀ S ⊆ D, query S ↔
      ∃ a ∈ P, ∃ b ∈ Q, ∀ e ∈ S, repair a b e)
    (hbound : ∀ a ∈ P, ∀ b ∈ Q,
      ∃ K : Finset E, K ⊆ D ∧
        (∀ e ∈ D, repair a b e ↔ e ∈ K) ∧ K.card ≤ M)
    (hmax : ∃ a ∈ P, ∃ b ∈ Q, ∃ K : Finset E,
      K ⊆ D ∧ K.card = M ∧ ∀ e ∈ K, repair a b e) :
    ∀ s : Nat, (∃ S ⊆ D, S.card = s ∧ query S) ↔ s ≤ M := by
  intro s
  constructor
  · rintro ⟨S, hSD, hcard, hS⟩
    obtain ⟨a, ha, b, hb, hrepair⟩ := (hquery S hSD).mp hS
    obtain ⟨K, hKD, hK, hKM⟩ := hbound a ha b hb
    have hSK : S ⊆ K := by
      intro e he
      exact (hK e (hSD he)).mp (hrepair e he)
    have hcard_le := (Finset.card_le_card hSK).trans hKM
    simpa only [hcard] using hcard_le
  · intro hs
    obtain ⟨a, ha, b, hb, K, hKD, hKcard, hrepair⟩ := hmax
    obtain ⟨S, hSK, hScard⟩ :=
      Finset.exists_subset_card_eq (by omega : s ≤ K.card)
    have hSD : S ⊆ D := hSK.trans hKD
    refine ⟨S, hSD, hScard, (hquery S hSD).mpr ?_⟩
    exact ⟨a, ha, b, hb, fun e he => hrepair e (hSK he)⟩

end PEqualNP.Outside.L_pcx_522_aux.CardRange
namespace PEqualNP.Outside.L_pcx_522_aux.CutSizes

open PEqualNP.Outside.L_pcx_522_aux.Singleton PEqualNP.Outside.L_pcx_522_aux.Degrees
  PEqualNP.Outside.L_pcx_522_aux.Orbit PEqualNP.Outside.L_pcx_522_aux.Normalization
  PEqualNP.Outside.L_pcx_522_aux.Transfer PEqualNP.Outside.L_pcx_522_aux.Cut

theorem indexed_cut_set {n : Nat} (hn : 4 ≤ n)
    (F : Finset (Fin n × Fin n)) (p q : Equiv.Perm (Fin n))
    (hF : ∀ x y, (x,y) ∈ F ↔ y = p x ∨ y = q x)
    (htrans : ∀ i j, ∃ k : Fin n, ((fun u => p.symm (q u))^[k.val]) i = j)
    (hnear : Near F) (i d : Fin n) :
    let f := coordinates (q.trans p.symm) i (htrans i)
    ∃ S : Finset (Fin n × Fin n), S ⊆ Finset.univ \ F ∧
      S.card = (d.val+1)*(n-d.val)-2 ∧
      ∀ e ∈ Finset.univ \ F,
        PM n (insert e ((F.erase (i,p i)).erase (f d,q (f d)))) ↔ e ∈ S := by
  let f := coordinates (q.trans p.symm) i (htrans i)
  have hnorm := normalize_board p q i (htrans i) F hF
  have hcuts := normalize_cuts p q i (f d) (htrans i)
  change (f.symm i).val = 0 ∧
    PEqualNP.Outside.L_pcx_522_aux.Transport.point f (f.trans p) (i,p i) = (f.symm i,f.symm i) ∧
    PEqualNP.Outside.L_pcx_522_aux.Transport.point f (f.trans p) (f d,q (f d)) =
      (f.symm (f d), PEqualNP.Outside.L_pcx_522_aux.Canonical.cyclicSucc (f.symm (f d))) at hcuts
  simp only [Equiv.symm_apply_apply] at hcuts
  exact transport_cutset hn F hnear f (f.trans p) (f.symm i) d hcuts.1
    hnorm (i,p i) (f d,q (f d)) hcuts.2.1 hcuts.2.2

theorem query_card_range {n : Nat} (hn : 4 ≤ n)
    (F : Finset (Fin n × Fin n)) (p q : Equiv.Perm (Fin n))
    (hF : ∀ x y, (x,y) ∈ F ↔ y = p x ∨ y = q x)
    (htrans : ∀ i j, ∃ k : Fin n, ((fun u => p.symm (q u))^[k.val]) i = j)
    (hnear : Near F)
    (query : Finset (Fin n × Fin n) → Prop)
    (hquery : ∀ S ⊆ Finset.univ \ F, query S ↔
      ∃ a ∈ Finset.univ.image (fun i => (i,p i)),
        ∃ b ∈ Finset.univ.image (fun i => (i,q i)),
          ∀ e ∈ S, PM n (insert e ((F.erase a).erase b))) :
    ∀ s : Nat, (∃ S ⊆ Finset.univ \ F, S.card = s ∧ query S) ↔
      s ≤ (n+1)^2/4-2 := by
  classical
  apply PEqualNP.Outside.L_pcx_522_aux.CardRange.cut_card_range (Finset.univ \ F)
    (Finset.univ.image (fun i => (i,p i))) (Finset.univ.image (fun i => (i,q i)))
    query (fun a b e => PM n (insert e ((F.erase a).erase b))) ((n+1)^2/4-2) hquery
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    let f := coordinates (q.trans p.symm) i (htrans i)
    let d := f.symm j
    obtain ⟨K,hKD,hKcard,hK⟩ := indexed_cut_set hn F p q hF htrans hnear i d
    have hfd : f d = j := f.apply_symm_apply j
    change ∀ e ∈ Finset.univ \ F,
      PM n (insert e ((F.erase (i,p i)).erase (f d,q (f d)))) ↔ e ∈ K at hK
    rw [hfd] at hK
    refine ⟨K,hKD,hK,?_⟩
    rw [hKcard]
    exact cut_product_bound n d.val d.isLt
  · let i : Fin n := ⟨0,by omega⟩
    obtain ⟨d,hd,heq⟩ := middle_cut n hn
    let d' : Fin n := ⟨d,hd⟩
    let f := coordinates (q.trans p.symm) i (htrans i)
    obtain ⟨K,hKD,hKcard,hK⟩ := indexed_cut_set hn F p q hF htrans hnear i d'
    refine ⟨(i,p i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
      (f d',q (f d')),Finset.mem_image.mpr ⟨f d',Finset.mem_univ _,rfl⟩,
      K,hKD,?_,?_⟩
    · exact hKcard.trans heq
    · intro e he
      exact (hK e (hKD he)).mpr he

end PEqualNP.Outside.L_pcx_522_aux.CutSizes

theorem PEqualNP.Outside.L_pcx_522 : (∀ n : Nat, 4 ≤ n →
  let E := Fin n × Fin n
  let pm := fun A : Finset E =>
    ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A
  ∀ F : Finset E, F.card ≤ 2*n →
    let D := Finset.univ \ F
    let query := fun S : Finset E => ∃ H : Finset E,
      ∀ X ⊆ D, pm ((F ∪ X) ∩ H) ↔ (X ∩ S).Nonempty
    (∀ e ∈ D, query {e}) →
    ∃ p q : Equiv.Perm (Fin n),
      let P := Finset.univ.image (fun i => (i, p i))
      let Q := Finset.univ.image (fun i => (i, q i))
      F = P ∪ Q ∧ Disjoint P Q ∧
      (∀ i j : Fin n, ∃ h : Fin n, ((fun u => p.symm (q u))^[h.val]) i = j) ∧
      (∀ S ⊆ D, query S ↔ ∃ a ∈ P, ∃ b ∈ Q,
        ∀ e ∈ S, pm (insert e ((F.erase a).erase b))) ∧
      (∀ s : Nat, (∃ S ⊆ D, S.card = s ∧ query S) ↔ s ≤ (n+1)^2 / 4 - 2))  := by
  classical
  intro n hn
  dsimp only
  intro F hcard
  intro hread
  obtain ⟨p,q,hUnion,hdisjoint,hcycle,hquery⟩ :=
    PEqualNP.Outside.L_pcx_522_aux.Structural.structural_and_queries n hn F hcard hread
  refine ⟨p,q,hUnion,hdisjoint,hcycle,hquery,?_⟩
  have hread' : ∀ e ∈ Finset.univ \ F,
      PEqualNP.Outside.L_pcx_522_aux.Singleton.Query n F {e} := hread
  have hnear := PEqualNP.Outside.L_pcx_522_aux.Degrees.near_of_singletons hread'
  have hgraph (r : Equiv.Perm (Fin n)) (i j : Fin n) :
      (i,j) ∈ Finset.univ.image (fun k => (k,r k)) ↔ j = r i := by
    simp [Finset.mem_image, Prod.mk.injEq, eq_comm]
  have hF : ∀ i j, (i,j) ∈ F ↔ j = p i ∨ j = q i := by
    intro i j
    rw [hUnion,Finset.mem_union,hgraph,hgraph]
  exact PEqualNP.Outside.L_pcx_522_aux.CutSizes.query_card_range hn F p q hF hcycle hnear _ hquery
