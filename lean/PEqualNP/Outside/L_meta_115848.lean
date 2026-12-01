import PEqualNP.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_meta_115848_aux

abbrev N (v : ℕ) := v * (v-1) / 2
abbrev E (v : ℕ) := Fin (N v)
abbrev Word (n : ℕ) := Fin n → Bool
abbrev wt {n : ℕ} (x : Word n) := (List.ofFn x).count true

def supp {n : ℕ} (x : Word n) := Finset.univ.filter fun i => x i = true
def vec {n : ℕ} (s : Finset (Fin n)) : Word n := fun i => decide (i ∈ s)

theorem count_supp {n : ℕ} (x : Word n) : wt x = (supp x).card := List.count_ofFn x true

theorem supp_vec {n : ℕ} (s : Finset (Fin n)) : supp (vec s) = s := by
  ext i; simp [supp,vec]

theorem wt_vec {n : ℕ} (s : Finset (Fin n)) : wt (vec s) = s.card := by rw [count_supp,supp_vec]

theorem succN (j : ℕ) : N (j+1) = N j + j := by
  change (j+1)*((j+1)-1)/2 = j*(j-1)/2 + j
  simp only [← Nat.choose_two_right]
  rw [show 2 = 1+1 from rfl, Nat.choose_succ_succ']; simp [Nat.add_comm]

theorem monoN {a b : ℕ} (h : a ≤ b) : N a ≤ N b := by
  simpa only [Nat.choose_two_right] using Nat.choose_le_choose 2 h

theorem below {i j v : ℕ} (h : i < j) (h' : j < v) : N j + i < N v := by
  have t := monoN (a:=j+1) (b:=v) h'
  rw [succN] at t
  omega

def edge {v : ℕ} (i j : Fin v) (ij : i < j) : E v := ⟨N j.val + i.val, below ij j.isLt⟩

def Tri (v : ℕ) (x : Word (N v)) : Prop := ∃ i j k : Fin v, i < j ∧ j < k ∧
  (∀ e : E v, e.val = N j.val + i.val → x e = true) ∧
  (∀ e : E v, e.val = N k.val + i.val → x e = true) ∧
  (∀ e : E v, e.val = N k.val + j.val → x e = true)

theorem triangle_row {v : ℕ} {x : Word (N v)} (h : Tri v x) (w : wt x = 3) :
    ((supp x).filter (fun e => N (v-1) ≤ e.val)).card = 0 ∨
    ((supp x).filter (fun e => N (v-1) ≤ e.val)).card = 2 := by
  obtain ⟨i,j,k,ij,jk,h1,h2,h3⟩ := h
  let a := edge i j ij
  let b := edge i k (lt_trans ij jk)
  let c := edge j k jk
  have hj : j.val < k.val := jk
  have hi : i.val < j.val := ij
  have t := below hi hj
  have ab : a.val < b.val := by change N j.val + i.val < N k.val + i.val; omega
  have bc : b.val < c.val := by change N k.val + i.val < N k.val + j.val; omega
  have hab : a ≠ b := fun he => (Nat.ne_of_lt ab) (congrArg Fin.val he)
  have hbc : b ≠ c := fun he => (Nat.ne_of_lt bc) (congrArg Fin.val he)
  have hac : a ≠ c := fun he => (Nat.ne_of_lt (lt_trans ab bc)) (congrArg Fin.val he)
  have sub : ({a,b,c} : Finset (E v)) ⊆ supp x := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa [supp] using h1 a rfl
    · simpa [supp] using h2 b rfl
    · simpa [supp] using h3 c rfl
  have spaces : ({a,b,c} : Finset (E v)) = supp x := Finset.eq_of_subset_of_card_le sub (by
    rw [← count_supp,w]; simp [hab,hac,hbc])
  have ak : ¬ N (v-1) ≤ a.val := by
    change ¬ N (v-1) ≤ N j.val + i.val
    exact Nat.not_le.mpr (below hi (by have := k.isLt; omega))
  rw [← spaces]
  by_cases hk : k.val = v-1
  · right
    have hb : N (v-1) ≤ b.val := by change N (v-1) ≤ N k.val + i.val; rw [hk]; omega
    have hc : N (v-1) ≤ c.val := by change N (v-1) ≤ N k.val + j.val; rw [hk]; omega
    simp [Finset.filter_insert,Finset.filter_singleton,ak,hb,hc,hbc]
  · left
    have kk : k.val < v-1 := by have := k.isLt; omega
    have hb : ¬ N (v-1) ≤ b.val := Nat.not_le.mpr (below (lt_trans hi hj) kk)
    have hc : ¬ N (v-1) ≤ c.val := Nat.not_le.mpr (below hj kk)
    simp [Finset.filter_insert,Finset.filter_singleton,ak,hb,hc]

theorem freshInterval {n : ℕ} (D : Finset (Fin n)) (hd : D.card ≤ 2) (lo : ℕ) (bound : lo+2 < n) :
    ∃ e : Fin n, e ∉ D ∧ lo ≤ e.val ∧ e.val ≤ lo+2 := by
  let a : Fin n := ⟨lo, by omega⟩
  let b : Fin n := ⟨lo+1, by omega⟩
  let c : Fin n := ⟨lo+2,bound⟩
  have hab : a ≠ b := by intro h; have h' := congrArg Fin.val h; change lo = lo+1 at h'; omega
  have hac : a ≠ c := by intro h; have h' := congrArg Fin.val h; change lo = lo+2 at h'; omega
  have hbc : b ≠ c := by intro h; have h' := congrArg Fin.val h; change lo+1 = lo+2 at h'; omega
  have card : ({a,b,c} : Finset (Fin n)).card = 3 := by simp [hab,hac,hbc]
  obtain ⟨e,he,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < ({a,b,c} : Finset _).card by omega)
  refine ⟨e,hne,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [a,b,c]

theorem spare_pair {v : ℕ} (hv : 4 ≤ v) (a b : E v) :
    ∃ z : Word (N v), wt z = 3 ∧ ¬ Tri v z ∧ z a = true ∧ z b = true := by
  classical
  have h3 : 3 ≤ N (v-1) := by have h := monoN (a:=3) (b:=v-1) (by omega); exact h
  have endrow : N v = N (v-1) + (v-1) := by
    have h := succN (v-1); rwa [show v-1+1=v by omega] at h
  obtain ⟨D,hsub,hD⟩ := Finset.exists_superset_card_eq (s:=({a,b} : Finset (E v)))
    (show ({a,b} : Finset (E v)).card ≤ 2 from Finset.card_le_two) (show 2 ≤ Fintype.card (E v) by simp; omega)
  let P := fun e : E v => N (v-1) ≤ e.val
  have hk : (D.filter P).card ≤ 2 := (Finset.card_filter_le _ _).trans hD.le
  have neTri (e : E v) (hne : e ∉ D) (odd : ((insert e D).filter P).card ≠ 0 ∧ ((insert e D).filter P).card ≠ 2) :
      ∃ z : Word (N v), wt z = 3 ∧ ¬ Tri v z ∧ z a = true ∧ z b = true := by
    have size : wt (vec (insert e D)) = 3 := by rw [wt_vec,Finset.card_insert_of_notMem hne,hD]
    refine ⟨vec (insert e D),size,?_,?_,?_⟩
    · intro ht
      have hd := triangle_row ht size
      rw [supp_vec] at hd
      exact hd.elim odd.1 odd.2
    · exact decide_eq_true (Finset.mem_insert_of_mem (hsub (by simp)))
    · exact decide_eq_true (Finset.mem_insert_of_mem (hsub (by simp)))
  by_cases hone : (D.filter P).card = 1
  · obtain ⟨e,he,_,le⟩ := freshInterval D hD.le 0 (by omega)
    have hnot : ¬ P e := by dsimp [P]; omega
    exact neTri e he (by simp [Finset.filter_insert,hnot,hone])
  · obtain ⟨e,he,ge,_⟩ := freshInterval D hD.le (N (v-1)) (by omega)
    have hy : P e := ge
    have nof : e ∉ D.filter P := fun h => he (Finset.mem_filter.mp h).1
    apply neTri e he
    rw [Finset.filter_insert,if_pos hy,Finset.card_insert_of_notMem nof]
    omega

def coord {n : ℕ} (a : Fin n) : Finset (Word n) := Finset.univ.filter fun x => x a = true

def allThree {n : ℕ} (S : Finset (Word n)) : Prop := ∀ x : Word n, wt x = 3 → x ∈ S

def generator {n : ℕ} (y : Word n) (S : Finset (Word n)) : Prop :=
  (∃ i : Fin n, y i = true ∧ S = coord i) ∨ (∃ j : Fin n, j.val+1 ≤ wt y ∧ S = Finset.univ.filter fun x : Word n => j.val+1 ≤ wt x)

def simple {n : ℕ} (S : Finset (Word n)) : Prop := (∃ i : Fin n, S = coord i) ∨ allThree S

theorem simplify_gen {n : ℕ} {S : Finset (Word n)} {y : Word n} (w : wt y = 3) : generator y S → simple S := by
  rintro (⟨i,_,h⟩ | ⟨j,h,rfl⟩)
  · exact Or.inl ⟨i,h⟩
  · right; intro x wx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem enough_vertices {v : ℕ} {x y : Word (N v)} (wx : wt x = 3) (wy : wt y = 3) (ne : x ≠ y) : 4 ≤ v := by
  by_contra! h
  have small : N v ≤ 3 := monoN (a:=v) (b:=3) (by omega)
  have allOn {z : Word (N v)} (wz : wt z = 3) (i : E v) : z i = true := by
    have H : supp z = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [← count_supp,wz,Finset.card_univ,Fintype.card_fin]; exact small)
    have hi : i ∈ supp z := H ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  exact ne (funext fun i => (allOn wx i).trans (allOn wy i).symm)

def excepted {n : ℕ} (A S T G : Finset (Word n)) : Prop := ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  S = coord a ∧ T = coord b ∧ G = coord c ∧ ∃ z ∈ A, wt z = 3 ∧ z a = true ∧ z b = true ∧ z c = true

theorem combine {v : ℕ} (hv : 4 ≤ v) (A S T G : Finset (Word (N v)))
    (spec : ∀ x, x ∈ A ↔ 3 < wt x ∨ wt x = 3 ∧ Tri v x)
    (hs : simple S) (ht : simple T) (hg : simple G) (exc : ¬ excepted A S T G) :
    ((S \ A) ∩ (T \ A) ∩ (G \ A)).Nonempty := by
  classical
  have nv : 0 < N v := by have q := monoN (a:=4) (b:=v) hv; change 6 ≤ N v at q; omega
  let d : E v := ⟨0,nv⟩
  let C := fun (i : E v) (V : Finset (Word (N v))) => ∀ z : Word (N v), wt z = 3 → z i = true → z ∈ V
  have pick {V : Finset (Word (N v))} (h : simple V) : ∃ i : E v, C i V := by
    rcases h with ⟨i,rfl⟩ | hh
    · exact ⟨i, fun z _ e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    · exact ⟨d,fun z w _ => hh z w⟩
  have hco (i : E v) : C i (coord i) := fun z _ e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  have hpair (a b : E v) : ∃ z : Word (N v), wt z = 3 ∧ z ∉ A ∧ z a = true ∧ z b = true := by
    obtain ⟨z,w,nt,ha,hb⟩ := spare_pair hv a b
    refine ⟨z,w,?_,ha,hb⟩
    intro hz; rcases (spec z).mp hz with h | h
    · omega
    · exact nt h.2
  have finish (z : Word (N v)) (na : z ∉ A) (s : z ∈ S) (t : z ∈ T) (g : z ∈ G) :
      ((S \ A) ∩ (T \ A) ∩ (G \ A)).Nonempty := by
    exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨s,na⟩,Finset.mem_sdiff.mpr ⟨t,na⟩⟩,Finset.mem_sdiff.mpr ⟨g,na⟩⟩⟩
  rcases hs with ⟨a,hs⟩ | sAll
  · rcases ht with ⟨b,ht⟩ | tAll
    · rcases hg with ⟨c,hg⟩ | gAll
      · have sa : C a S := hs ▸ hco a
        have tb : C b T := ht ▸ hco b
        have gc : C c G := hg ▸ hco c
        by_cases hab : a=b
        · subst b; obtain ⟨z,w,na,za,zc⟩ := hpair a c
          exact finish z na (sa z w za) (tb z w za) (gc z w zc)
        by_cases hac : a=c
        · subst c; obtain ⟨z,w,na,za,zb⟩ := hpair a b
          exact finish z na (sa z w za) (tb z w zb) (gc z w za)
        by_cases hbc : b=c
        · subst c; obtain ⟨z,w,na,za,zb⟩ := hpair a b
          exact finish z na (sa z w za) (tb z w zb) (gc z w zb)
        let z := vec ({a,b,c} : Finset (E v))
        have w : wt z = 3 := by change wt (vec _) = _; rw [wt_vec]; simp [hab,hac,hbc]
        have za : z a = true := by simp [z,vec]
        have zb : z b = true := by simp [z,vec]
        have zc : z c = true := by simp [z,vec]
        exact finish z (fun h => exc ⟨a,b,c,hab,hac,hbc,hs,ht,hg,z,h,w,za,zb,zc⟩) (sa z w za) (tb z w zb) (gc z w zc)
      · obtain ⟨z,w,na,za,zb⟩ := hpair a b
        exact finish z na (hs ▸ hco a z w za) (ht ▸ hco b z w zb) (gAll z w)
    · obtain ⟨b,pb⟩ := pick hg
      obtain ⟨z,w,na,za,zb⟩ := hpair a b
      exact finish z na (hs ▸ hco a z w za) (tAll z w) (pb z w zb)
  · obtain ⟨a,pa⟩ := pick ht
    obtain ⟨b,pb⟩ := pick hg
    obtain ⟨z,w,na,za,zb⟩ := hpair a b
    exact finish z na (sAll z w) (pa z w za) (pb z w zb)

end PEqualNP.Outside.L_meta_115848_aux

theorem PEqualNP.Outside.L_meta_115848 : (∀ v : ℕ, ∀ A : Finset (Fin (v * (v - 1) / 2) → Bool),
  (∀ x : Fin (v * (v - 1) / 2) → Bool, x ∈ A ↔
    (3 < (List.ofFn x).count true ∨
      ((List.ofFn x).count true = 3 ∧
        ∃ i j k : Fin v, i < j ∧ j < k ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = j.val * (j.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + i.val → x e = true) ∧
          (∀ e : Fin (v * (v - 1) / 2), e.val = k.val * (k.val - 1) / 2 + j.val → x e = true)))) →
  ∀ y₁ ∈ A, ∀ y₂ ∈ A, (List.ofFn y₁).count true = 3 → (List.ofFn y₂).count true = 3 → y₁ ≠ y₂ →
    ∀ S₁ S₂ G : Finset (Fin (v * (v - 1) / 2) → Bool),
      ((∃ i : Fin (v * (v - 1) / 2), y₁ i = true ∧ S₁ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₁).count true ∧
         S₁ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
      ((∃ i : Fin (v * (v - 1) / 2), y₂ i = true ∧ S₂ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₂).count true ∧
         S₂ = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) →
      (((∃ i : Fin (v * (v - 1) / 2), y₁ i = true ∧ G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₁).count true ∧
         G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true)) ∨
       ((∃ i : Fin (v * (v - 1) / 2), y₂ i = true ∧ G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x i = true) ∨
       (∃ j : Fin (v * (v - 1) / 2), j.val + 1 ≤ (List.ofFn y₂).count true ∧
         G = Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => j.val + 1 ≤ (List.ofFn x).count true))) →
      ¬ (∃ a b c : Fin (v * (v - 1) / 2), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          S₁ = (Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x a = true) ∧
          S₂ = (Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x b = true) ∧
          G = (Finset.univ.filter fun x : Fin (v * (v - 1) / 2) → Bool => x c = true) ∧
          ∃ z ∈ A, (List.ofFn z).count true = 3 ∧ z a = true ∧ z b = true ∧ z c = true) →
      ((S₁ \ A) ∩ (S₂ \ A) ∩ (G \ A)).Nonempty) := by
  intro v A spec y₁ _ y₂ _ w₁ w₂ ne S T G hs ht hg exc
  apply PEqualNP.Outside.L_meta_115848_aux.combine
    (PEqualNP.Outside.L_meta_115848_aux.enough_vertices w₁ w₂ ne) A S T G spec
    (PEqualNP.Outside.L_meta_115848_aux.simplify_gen w₁ hs)
    (PEqualNP.Outside.L_meta_115848_aux.simplify_gen w₂ ht) _ exc
  rcases hg with h | h
  · exact PEqualNP.Outside.L_meta_115848_aux.simplify_gen w₁ h
  · exact PEqualNP.Outside.L_meta_115848_aux.simplify_gen w₂ h
