import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2897_aux

def bm (a b c : Bool) : Bool := (a && b) || (c && (a || b))

def imaj (a b c : Int) : Int := if a = b then a else c

lemma bm_aac : ∀ a c : Bool, bm a a c = a := by decide
lemma bm_anc : ∀ a c : Bool, bm a (!a) c = c := by decide
lemma bflip : ∀ p q : Bool, p ≠ q → p = !q := by decide

lemma imaj_lev (L : Bool → Int) (a b c : Bool) : imaj (L a) (L b) (L c) = L (bm a b c) := by
  cases a <;> cases b <;> cases c <;> simp only [imaj] <;> split_ifs with h <;>
    first | rfl | exact h | exact h.symm | exact absurd rfl h

lemma pig (La Lb : Bool → Int) (R2 : Int → Int → Prop) (a1 a2 a3 b1 b2 b3 : Bool)
    (h1 : R2 (La a1) (Lb b1)) (h2 : R2 (La a2) (Lb b2)) (h3 : R2 (La a3) (Lb b3)) :
    R2 (imaj (La a1) (La a2) (La a3)) (imaj (Lb b1) (Lb b2) (Lb b3)) := by
  rw [imaj_lev, imaj_lev]
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    first | exact h1 | exact h2 | exact h3

lemma edge {n : Nat} {β : Type} (f : (Fin n → Bool) → β) (x y : Fin n → Bool)
    (hxy : f x ≠ f y) :
    ∃ z : Fin n → Bool, ∃ i, f z ≠ f (Function.update z i (!z i)) := by
  by_contra hc
  push_neg at hc
  have hup : ∀ z i b, f (Function.update z i b) = f z := by
    intro z i b
    by_cases hb : b = z i
    · rw [hb, Function.update_eq_self]
    · rw [bflip _ _ hb]
      exact (hc z i).symm
  have key : ∀ t : Nat, f (fun j : Fin n => if j.val < t then y j else x j) = f x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      by_cases ht : t < n
      · have e : (fun j : Fin n => if j.val < t + 1 then y j else x j) =
            Function.update (fun j : Fin n => if j.val < t then y j else x j) ⟨t, ht⟩
              (y ⟨t, ht⟩) := by
          funext j
          by_cases hj : j = ⟨t, ht⟩
          · subst hj
            simp
          · have hjt : j.val ≠ t := fun h => hj (Fin.ext h)
            by_cases h : j.val < t
            · have h' : j.val < t + 1 := by omega
              simp [Function.update_apply, hj, h, h']
            · have h' : ¬ j.val < t + 1 := by omega
              simp [Function.update_apply, hj, h, h']
        rw [e, hup, ih]
      · have e : (fun j : Fin n => if j.val < t + 1 then y j else x j) =
            (fun j : Fin n => if j.val < t then y j else x j) := by
          funext j
          have := j.isLt
          have h1 : j.val < t + 1 := by omega
          have h2 : j.val < t := by omega
          simp [h1, h2]
        rw [e, ih]
  apply hxy
  rw [← key n]
  congr 1
  funext j
  simp [j.isLt]

theorem part1 (n p : Nat) (lev : Fin n ⊕ Fin p → Bool → Int)
    (R : Fin n ⊕ Fin p → Fin n ⊕ Fin p → Int → Int → Prop)
    (H : (Fin n → Bool) → Fin n ⊕ Fin p → Int)
    (hfit : ∀ x, (∀ i, H x (.inl i) = lev (.inl i) (x i)) ∧ (∀ v, ∃ b, H x v = lev v b) ∧
      ∀ v w, R v w (H x v) (H x w))
    (huniq : ∀ x h, ((∀ i, h (.inl i) = lev (.inl i) (x i)) ∧ (∀ v, ∃ b, h v = lev v b) ∧
      ∀ v w, R v w (h v) (h w)) → h = H x)
    (u v : Fin n ⊕ Fin p) (hd : ∀ x, |H x v - H x u| ≤ 1)
    (dec : ∀ x : Fin n → Bool, DecidablePred (fun i => x i = true)) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∃ k : Fin 2,
      ∀ x, (H x v = H x u ↔
        ((@Finset.filter _ (fun i => x i = true) (dec x) S).card % 2) = k.val) := by
  classical
  have hmaj : ∀ x1 x2 x3 : Fin n → Bool, H (fun i => bm (x1 i) (x2 i) (x3 i)) =
      fun w => imaj (H x1 w) (H x2 w) (H x3 w) := by
    intro x1 x2 x3
    symm
    apply huniq
    obtain ⟨a1, b1, c1⟩ := hfit x1
    obtain ⟨a2, b2, c2⟩ := hfit x2
    obtain ⟨a3, b3, c3⟩ := hfit x3
    refine ⟨fun i => ?_, fun w => ?_, fun w w' => ?_⟩
    · show imaj (H x1 (.inl i)) (H x2 (.inl i)) (H x3 (.inl i)) =
        lev (.inl i) (bm (x1 i) (x2 i) (x3 i))
      rw [a1, a2, a3, imaj_lev]
    · obtain ⟨d1, e1⟩ := b1 w
      obtain ⟨d2, e2⟩ := b2 w
      obtain ⟨d3, e3⟩ := b3 w
      refine ⟨bm d1 d2 d3, ?_⟩
      show imaj (H x1 w) (H x2 w) (H x3 w) = lev w (bm d1 d2 d3)
      rw [e1, e2, e3, imaj_lev]
    · obtain ⟨d1, e1⟩ := b1 w
      obtain ⟨d2, e2⟩ := b2 w
      obtain ⟨d3, e3⟩ := b3 w
      obtain ⟨g1, f1⟩ := b1 w'
      obtain ⟨g2, f2⟩ := b2 w'
      obtain ⟨g3, f3⟩ := b3 w'
      show R w w' (imaj (H x1 w) (H x2 w) (H x3 w)) (imaj (H x1 w') (H x2 w') (H x3 w'))
      have r1 := c1 w w'
      have r2 := c2 w w'
      have r3 := c3 w w'
      rw [e1, f1] at r1
      rw [e2, f2] at r2
      rw [e3, f3] at r3
      rw [e1, e2, e3, f1, f2, f3]
      exact pig (lev w) (lev w') (R w w') d1 d2 d3 g1 g2 g3 r1 r2 r3
  have dict : ∀ w, n ≠ 0 → ∃ i : Fin n, ∃ A : Bool → Int, ∀ x, H x w = A (x i) := by
    intro w hn
    by_cases hc : ∀ x y : Fin n → Bool, H x w = H y w
    · exact ⟨⟨0, by omega⟩, fun _ => H (fun _ => false) w, fun x => hc x _⟩
    · push_neg at hc
      obtain ⟨x, y, hxy⟩ := hc
      obtain ⟨z, i, hz⟩ := edge (fun x => H x w) x y hxy
      refine ⟨i, fun b => H (Function.update z i b) w, fun g => ?_⟩
      have hh := congrFun (hmaj z (Function.update z i (!z i)) g) w
      have hb : (fun j => bm (z j) (Function.update z i (!z i) j) (g j)) =
          Function.update z i (g i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Function.update_apply, bm_anc]
        · simp [Function.update_apply, hj, bm_aac]
      rw [hb] at hh
      show H g w = H (Function.update z i (g i)) w
      rw [hh]
      simp only [imaj]
      rw [if_neg hz]
  by_cases hn : n = 0
  · subst hn
    refine ⟨∅, by simp, if H (fun i => i.elim0) v = H (fun i => i.elim0) u then 0 else 1,
      fun x => ?_⟩
    have hx : x = fun i => i.elim0 := funext (fun i => i.elim0)
    subst hx
    split_ifs with h <;> simp [h]
  obtain ⟨i, Au, hAu⟩ := dict u hn
  obtain ⟨j, Av, hAv⟩ := dict v hn
  by_cases hij : i = j
  · subst hij
    by_cases eT : Av true = Au true <;> by_cases eF : Av false = Au false
    · refine ⟨∅, by simp, 0, fun x => ?_⟩
      rw [hAu, hAv]
      cases x i <;> simp [eT, eF]
    · refine ⟨{i}, by simp, 1, fun x => ?_⟩
      rw [hAu, hAv]
      cases hx : x i <;> simp [eT, eF, Finset.filter_singleton, hx]
    · refine ⟨{i}, by simp, 0, fun x => ?_⟩
      rw [hAu, hAv]
      cases hx : x i <;> simp [eT, eF, Finset.filter_singleton, hx]
    · refine ⟨∅, by simp, 1, fun x => ?_⟩
      rw [hAu, hAv]
      cases x i <;> simp [eT, eF]
  · have dd : ∀ a b : Bool, |Av b - Au a| ≤ 1 := by
      intro a b
      have := hd (fun l => if l = i then a else b)
      rw [hAu, hAv] at this
      simpa [hij, Ne.symm hij] using this
    have h11 := dd true true
    have h10 := dd true false
    have h01 := dd false true
    have h00 := dd false false
    rw [abs_le] at h11 h10 h01 h00
    have hcard2 : ∀ x : Fin n → Bool,
        (@Finset.filter _ (fun l => x l = true) (dec x) {i, j}).card =
          (x i).toNat + (x j).toNat := by
      intro x
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases hx : x i = true <;> by_cases hy : x j = true <;> simp [hx, hy, hij]
    have hcard1 : ∀ (l : Fin n) (x : Fin n → Bool),
        (@Finset.filter _ (fun l => x l = true) (dec x) {l}).card =
          (x l).toNat := by
      intro l x
      rw [Finset.filter_singleton]
      by_cases hx : x l = true <;> simp [hx]
    have hcard0 : ∀ x : Fin n → Bool,
        (@Finset.filter _ (fun l => x l = true) (dec x) ∅).card = 0 := by
      intro x
      simp
    have hc2 : ({i, j} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have red : ∀ (S : Finset (Fin n)) (k : Fin 2) (c : Bool → Bool → Nat), S.card ≤ 2 →
        (∀ x, (@Finset.filter _ (fun l => x l = true) (dec x) S).card = c (x i) (x j)) →
        (∀ a b, (Av b = Au a ↔ c a b % 2 = k.val)) →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∃ k : Fin 2,
          ∀ x, (H x v = H x u ↔
            ((@Finset.filter _ (fun i => x i = true) (dec x) S).card % 2) = k.val) := by
      intro S k c hS hc hab
      exact ⟨S, hS, k, fun x => by rw [hAu, hAv, hc]; exact hab _ _⟩
    by_cases eTT : Av true = Au true <;> by_cases eFT : Av false = Au true <;>
      by_cases eTF : Av true = Au false <;> by_cases eFF : Av false = Au false
    all_goals first
      | (exfalso; omega)
      | (refine red ∅ 0 (fun _ _ => 0) (by simp) hcard0 ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red ∅ 1 (fun _ _ => 0) (by simp) hcard0 ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red {i} 0 (fun a _ => a.toNat) (by simp) (hcard1 i) ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red {i} 1 (fun a _ => a.toNat) (by simp) (hcard1 i) ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red {j} 0 (fun _ b => b.toNat) (by simp) (hcard1 j) ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red {j} 1 (fun _ b => b.toNat) (by simp) (hcard1 j) ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red {i, j} 0 (fun a b => a.toNat + b.toNat) hc2 hcard2 ?_; intro a b; cases a <;> cases b <;> simp <;> omega)
      | (refine red {i, j} 1 (fun a b => a.toNat + b.toNat) hc2 hcard2 ?_; intro a b; cases a <;> cases b <;> simp <;> omega)


def loF (L : Finset (Fin 3)) : Fin 3 := if (0 : Fin 3) ∈ L then 0 else if (1 : Fin 3) ∈ L then 1 else 2

def hiF (L : Finset (Fin 3)) : Fin 3 := if (2 : Fin 3) ∈ L then 2 else if (1 : Fin 3) ∈ L then 1 else 0

lemma fin3_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

lemma lohi (L : Finset (Fin 3)) (hL : L.card ≤ 2) (c : Fin 3) (hc : c ∈ L) :
    c = loF L ∨ c = hiF L := by
  have h3 : ¬ ((0 : Fin 3) ∈ L ∧ (1 : Fin 3) ∈ L ∧ (2 : Fin 3) ∈ L) := by
    rintro ⟨a, b, d⟩
    have hs : ({0, 1, 2} : Finset (Fin 3)) ⊆ L := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h1 := Finset.card_le_card hs
    have h2 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    omega
  unfold loF hiF
  rcases fin3_cases c with rfl | rfl | rfl <;>
    by_cases a : (0 : Fin 3) ∈ L <;> by_cases b : (1 : Fin 3) ∈ L <;>
    by_cases d : (2 : Fin 3) ∈ L <;> simp_all

lemma lo_mem (L : Finset (Fin 3)) (c : Fin 3) (hc : c ∈ L) : loF L ∈ L := by
  unfold loF
  rcases fin3_cases c with rfl | rfl | rfl <;>
    by_cases a : (0 : Fin 3) ∈ L <;> by_cases b : (1 : Fin 3) ∈ L <;> simp_all

lemma hi_mem (L : Finset (Fin 3)) (c : Fin 3) (hc : c ∈ L) : hiF L ∈ L := by
  unfold hiF
  rcases fin3_cases c with rfl | rfl | rfl <;>
    by_cases a : (2 : Fin 3) ∈ L <;> by_cases b : (1 : Fin 3) ∈ L <;> simp_all

def levF {n p : Nat} (levels : Fin n ⊕ Fin p → Finset (Fin 3)) : Fin n ⊕ Fin p → Bool → Int
  | .inl _, b => (b.toNat : Int)
  | .inr w, b => ((if b then hiF (levels (.inr w)) else loF (levels (.inr w))).val : Int)

def RF {n p q : Nat} (u v : Fin q → Fin n ⊕ Fin p) (menu : Fin q → Finset Int)
    (s t : Fin n ⊕ Fin p) (w w' : Fin n ⊕ Fin p) (a b : Int) : Prop :=
  (∀ e, u e = w → v e = w' → b - a ∈ menu e) ∧ (w = s → w' = t → |b - a| ≤ 1)

lemma levF_fin {n p : Nat} (levels : Fin n ⊕ Fin p → Finset (Fin 3)) (w : Fin n ⊕ Fin p)
    (b : Bool) : ∃ c : Fin 3, levF levels w b = (c.val : Int) := by
  rcases w with i | w
  · cases b
    · exact ⟨0, by simp [levF]⟩
    · exact ⟨1, by simp [levF]⟩
  · exact ⟨_, rfl⟩

lemma andpar : ∀ (z0 z1 : Bool) (k : Fin 2),
    ¬ (∀ a b : Bool, ((a && b) = true ↔ ((a && z0).toNat + (b && z1).toNat) % 2 = k.val)) := by
  decide

def xab {N : Nat} (a b : Bool) : Fin (N + 2) → Bool :=
  fun i => (decide (i = 0) && a) || (decide (i = 1) && b)

theorem lower (n m p q : Nat) (hm : 2 ≤ m) (B : Nat) (hB : B ≤ m)
    (levels : Fin (n+2) ⊕ Fin p → Finset (Fin 3)) (u v : Fin q → Fin (n+2) ⊕ Fin p)
    (menu : Fin q → Finset Int) (s t : Fin (n+2) ⊕ Fin p)
    (hlev : ∀ j, (levels j).card ≤ 2)
    (Sol : Bool → (Fin (n+2) → Bool) → Finset (Fin (n+2) ⊕ Fin p → Fin 3))
    (hSol : ∀ r x h, h ∈ Sol r x ↔ ((∀ j, h j ∈ levels j) ∧
        (∀ i, (h (.inl i)).val = (x i).toNat) ∧
        (∀ e, ((h (v e)).val : Int) - (h (u e)).val ∈ menu e) ∧
        ((((h t).val : Int) - (h s).val).natAbs = 1 ∨ (r = true ∧ h t = h s))))
    (hc : ∀ r x, (Sol r x).card ≤ B ∧
        ((r = true ∨ x 0 = false ∨ x 1 = false) → (Sol r x).card % m = 1) ∧
        (¬ (r = true ∨ x 0 = false ∨ x 1 = false) → (Sol r x).card = 0)) : False := by
  classical
  have one : ∀ x, (Sol true x).card = 1 := by
    intro x
    obtain ⟨h1, h2, -⟩ := hc true x
    have h2 := h2 (Or.inl rfl)
    rcases Nat.lt_or_ge (Sol true x).card m with hlt | hge
    · rwa [Nat.mod_eq_of_lt hlt] at h2
    · have e : (Sol true x).card = m := by omega
      rw [e, Nat.mod_self] at h2
      omega
  have ex : ∀ x, ∃ a, Sol true x = {a} := fun x => Finset.card_eq_one.mp (one x)
  choose hs hhs using ex
  have hmem : ∀ x, hs x ∈ Sol true x := fun x => by
    rw [hhs x]
    exact Finset.mem_singleton_self _
  have huniqF : ∀ x h, h ∈ Sol true x → h = hs x := fun x h hh => by
    rw [hhs x] at hh
    exact Finset.mem_singleton.mp hh
  let H : (Fin (n+2) → Bool) → Fin (n+2) ⊕ Fin p → Int := fun x w => ((hs x w).val : Int)
  have hfit : ∀ x, (∀ i, H x (.inl i) = levF levels (.inl i) (x i)) ∧
      (∀ w, ∃ b, H x w = levF levels w b) ∧
      ∀ w w', RF u v menu s t w w' (H x w) (H x w') := by
    intro x
    obtain ⟨hl, hi, he, hst⟩ := (hSol true x (hs x)).mp (hmem x)
    refine ⟨fun i => ?_, fun w => ?_, fun w w' => ⟨fun e hu hv => ?_, fun hw hw' => ?_⟩⟩
    · show ((hs x (.inl i)).val : Int) = ((x i).toNat : Int)
      rw [hi i]
    · rcases w with i | w
      · exact ⟨x i, by show ((hs x (.inl i)).val : Int) = ((x i).toNat : Int); rw [hi i]⟩
      · rcases lohi _ (hlev _) _ (hl (.inr w)) with h | h
        · exact ⟨false, by show ((hs x (.inr w)).val : Int) = _; rw [h]; rfl⟩
        · exact ⟨true, by show ((hs x (.inr w)).val : Int) = _; rw [h]; rfl⟩
    · subst hu
      subst hv
      exact he e
    · rw [hw, hw']
      show |((hs x t).val : Int) - (hs x s).val| ≤ 1
      rw [abs_le]
      rcases hst with h | ⟨-, h⟩
      · constructor <;> omega
      · rw [h]
        constructor <;> omega
  have huniq : ∀ x (h : Fin (n+2) ⊕ Fin p → Int),
      ((∀ i, h (.inl i) = levF levels (.inl i) (x i)) ∧ (∀ w, ∃ b, h w = levF levels w b) ∧
        ∀ w w', RF u v menu s t w w' (h w) (h w')) → h = H x := by
    rintro x h ⟨hi', hb', hR'⟩
    let h' : Fin (n+2) ⊕ Fin p → Fin 3 := fun w => ⟨(h w).toNat % 3, Nat.mod_lt _ (by omega)⟩
    have hval : ∀ w, ((h' w).val : Int) = h w := by
      intro w
      obtain ⟨b, hb⟩ := hb' w
      obtain ⟨c, hc'⟩ := levF_fin levels w b
      show (((h w).toNat % 3 : Nat) : Int) = h w
      rw [hb, hc']
      simp [Nat.mod_eq_of_lt c.isLt]
    obtain ⟨hl, hi, -, -⟩ := (hSol true x (hs x)).mp (hmem x)
    have hin : h' ∈ Sol true x := by
      refine (hSol true x h').mpr ⟨fun j => ?_, fun i => ?_, fun e => ?_, ?_⟩
      · rcases j with i | w
        · have e1 : h' (.inl i) = hs x (.inl i) := by
            apply Fin.ext
            have a1 := hval (.inl i)
            have a2 := hi' i
            have a3 := hi i
            simp only [levF] at a2
            omega
          rw [e1]
          exact hl _
        · obtain ⟨b, hb⟩ := hb' (.inr w)
          have e1 : h' (.inr w) =
              (if b then hiF (levels (.inr w)) else loF (levels (.inr w))) := by
            apply Fin.ext
            have a1 := hval (.inr w)
            simp only [levF] at hb
            omega
          rw [e1]
          cases b
          · exact lo_mem _ _ (hl (.inr w))
          · exact hi_mem _ _ (hl (.inr w))
      · have a1 := hval (.inl i)
        have a2 := hi' i
        simp only [levF] at a2
        omega
      · have a1 := hval (v e)
        have a2 := hval (u e)
        rw [a1, a2]
        exact (hR' (u e) (v e)).1 e rfl rfl
      · have a1 := hval t
        have a2 := hval s
        have a3 := (hR' s t).2 rfl rfl
        rw [abs_le] at a3
        by_cases hq : h t = h s
        · right
          refine ⟨rfl, Fin.ext ?_⟩
          omega
        · left
          omega
    have e := huniqF x h' hin
    funext w
    show h w = ((hs x w).val : Int)
    rw [← e, hval]
  have hd : ∀ x, |H x t - H x s| ≤ 1 := fun x => ((hfit x).2.2 s t).2 rfl rfl
  obtain ⟨S, -, k, hk⟩ := part1 (n+2) p (levF levels) (RF u v menu s t) H hfit huniq s t hd
    (fun _ => inferInstance)
  have heq : ∀ x, H x t = H x s ↔ (x 0 = true ∧ x 1 = true) := by
    intro x
    constructor
    · intro hE
      by_contra hn
      have hc2 := (hc false x).2.1 (Or.inr (by
        cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all))
      have hpos : 0 < (Sol false x).card := by
        rcases Nat.eq_zero_or_pos (Sol false x).card with h | h
        · rw [h] at hc2
          simp at hc2
        · exact h
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      obtain ⟨hl, hi, he, hst'⟩ := (hSol false x h).mp hh
      have hin : h ∈ Sol true x := (hSol true x h).mpr ⟨hl, hi, he, by
        rcases hst' with h1 | ⟨h1, -⟩
        · exact Or.inl h1
        · exact absurd h1 (by simp)⟩
      have e := huniqF x h hin
      rcases hst' with h1 | ⟨h1, -⟩
      · rw [e] at h1
        have : ((hs x t).val : Int) = (hs x s).val := hE
        omega
      · exact absurd h1 (by simp)
    · rintro ⟨h0, h1⟩
      by_contra hE
      have hz := (hc false x).2.2 (by simp [h0, h1])
      have hin : hs x ∈ Sol false x := by
        obtain ⟨hl, hi, he, -⟩ := (hSol true x (hs x)).mp (hmem x)
        refine (hSol false x (hs x)).mpr ⟨hl, hi, he, Or.inl ?_⟩
        have a3 : |((hs x t).val : Int) - (hs x s).val| ≤ 1 := hd x
        rw [abs_le] at a3
        have : ((hs x t).val : Int) ≠ (hs x s).val := hE
        show (((hs x t).val : Int) - (hs x s).val).natAbs = 1
        omega
      have := Finset.card_pos.mpr ⟨_, hin⟩
      omega
  have h01 : (0 : Fin (n+2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hcnt : ∀ a b, (S.filter (fun i => xab a b i = true)).card =
      (a && decide ((0 : Fin (n+2)) ∈ S)).toNat + (b && decide ((1 : Fin (n+2)) ∈ S)).toNat := by
    intro a b
    have e : S.filter (fun i => xab a b i = true) =
        ({0, 1} : Finset (Fin (n+2))).filter (fun i => i ∈ S ∧ xab a b i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, xab]
      by_cases e0 : i = 0 <;> by_cases e1 : i = 1 <;> simp [e0, e1]
    rw [e, Finset.filter_insert, Finset.filter_singleton]
    cases a <;> cases b <;> by_cases s0 : (0 : Fin (n+2)) ∈ S <;>
      by_cases s1 : (1 : Fin (n+2)) ∈ S <;> simp [xab, s0, s1, h01, Ne.symm h01]
  apply andpar (decide ((0 : Fin (n+2)) ∈ S)) (decide ((1 : Fin (n+2)) ∈ S)) k
  intro a b
  rw [← hcnt a b, ← hk (xab a b), heq (xab a b)]
  cases a <;> cases b <;> simp [xab, h01, Ne.symm h01]


lemma inp_iff (c : Fin 3) (b : Bool) [Decidable (b = true)] :
    c = (if b then 1 else 0) ↔ c.val = b.toNat := by
  cases b
  · rw [if_neg (by simp)]
    exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  · rw [if_pos rfl]
    exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩


def bv3 (b : Bool) : Fin 3 := if b then 1 else 0

def code {N P L : Nat} : Fin N ⊕ Fin P → Nat × Nat
  | .inl i => if i.val = 0 then (0, 0) else if i.val = 1 then (1, 0) else (2, 0)
  | .inr j => if j.val = 0 then (3, 0) else if j.val = 1 then (4, 0) else if j.val = 2 then (5, 0)
      else if j.val < 3 + L then (6, j.val - 3) else (7, j.val - 3 - L)

def Mr (r r' : Nat × Nat) : Finset Int :=
  if r.1 = 1 ∧ r'.1 = 3 then {-1, 1}
  else if r.1 = 0 ∧ r'.1 = 4 then {-1, 1}
  else if r.1 = 0 ∧ r'.1 = 5 then {0, 1}
  else if r.1 = 3 ∧ r'.1 = 5 then {0, 1}
  else if r.1 = 6 ∧ r'.1 = 5 then {0, 1}
  else if r.1 = 6 ∧ r'.1 = 4 then {0, 1}
  else if r.1 = 6 ∧ r'.1 = 1 then {0, 1}
  else if r.1 = 6 ∧ r'.1 = 7 ∧ r.2 = r'.2 then {-1, 1}
  else if r.1 = 6 ∧ r'.1 = 7 then {0, 1}
  else {-1, 0, 1}

lemma Mr_small (r r' : Nat × Nat) (d : Int) (hd : d ∈ Mr r r') : d.natAbs ≤ 1 := by
  unfold Mr at hd
  split_ifs at hd <;> simp at hd <;> omega

def valc (x0 x1 tb : Bool) (o : Nat) (r : Nat × Nat) : Fin 3 :=
  if r.1 = 0 then bv3 x0 else if r.1 = 1 then bv3 x1
  else if r.1 = 3 then bv3 (!x1) else if r.1 = 4 then bv3 (!x0) else if r.1 = 5 then bv3 tb
  else if r.1 = 6 then bv3 (decide (r.2 = o)) else if r.1 = 7 then bv3 (decide (r.2 ≠ o)) else 0

def phi {N P L : Nat} (x : Fin (N + 2) → Bool) (tb : Bool) (o : Nat) : Fin (N + 2) ⊕ Fin P → Fin 3
  | .inl i => bv3 (x i)
  | .inr j => valc (x 0) (x 1) tb o (@code (N + 2) P L (.inr j))

lemma bv3_val (b : Bool) : (bv3 b).val = b.toNat := by cases b <;> rfl

lemma code_inl_ne {N P L : Nat} (i : Fin (N + 2)) :
    (@code (N + 2) P L (.inl i)).1 = 0 ∨ (@code (N + 2) P L (.inl i)).1 = 1 ∨
      (@code (N + 2) P L (.inl i)).1 = 2 := by
  simp only [code]
  split_ifs <;> simp

lemma code_inr {N P L : Nat} (j : Fin P) (hj : j.val < 3 + 2 * L) :
    (@code N P L (.inr j)).1 = 3 ∨ (@code N P L (.inr j)).1 = 4 ∨ (@code N P L (.inr j)).1 = 5 ∨
      ((@code N P L (.inr j)).1 = 6 ∧ (@code N P L (.inr j)).2 < L) ∨
      ((@code N P L (.inr j)).1 = 7 ∧ (@code N P L (.inr j)).2 < L) := by
  simp only [code]
  split_ifs <;> simp <;> omega

lemma phi_inl {N P L : Nat} (x : Fin (N + 2) → Bool) (tb : Bool) (o : Nat) (i : Fin (N + 2))
    (hi : (@code (N + 2) P L (.inl i)).1 ≠ 2) :
    @phi N P L x tb o (.inl i) = valc (x 0) (x 1) tb o (@code (N + 2) P L (.inl i)) := by
  show bv3 (x i) = _
  by_cases a : i.val = 0
  · have e : i = 0 := Fin.ext (by simp [a])
    subst e
    simp [code, valc]
  · by_cases b : i.val = 1
    · have e : i = 1 := Fin.ext (by simp [b])
      subst e
      simp [code, valc]
    · exfalso
      apply hi
      simp [code, a, b]

lemma valc_ok (x0 x1 tb r0 : Bool) (o L : Nat) (r r' : Nat × Nat)
    (hr : r.1 ≠ 2) (hr' : r'.1 ≠ 2)
    (h6 : r.1 = 6 → r.2 < L) (h6' : r'.1 = 7 → r'.2 < L)
    (v1 : x0 = true → tb = true) (v2 : x1 = false → tb = true)
    (v3 : o < L → tb = true ∧ x0 = false ∧ x1 = true)
    (hs : (valc x0 x1 tb o r).val ≤ 1) (hs' : (valc x0 x1 tb o r').val ≤ 1) :
    ((valc x0 x1 tb o r').val : Int) - (valc x0 x1 tb o r).val ∈ Mr r r' := by
  unfold Mr
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
  all_goals first
    | omega
    | (simp [valc, bv3, c1.1, c1.2, bv3_val]; cases x1 <;> simp)
    | (simp [valc, bv3, c2.1, c2.2, bv3_val]; cases x0 <;> simp)
    | (simp [valc, bv3, c3.1, c3.2, bv3_val]; cases x0 <;> cases tb <;> simp_all)
    | (simp [valc, bv3, c4.1, c4.2, bv3_val]; cases x1 <;> cases tb <;> simp_all)
    | (simp [valc, bv3, c5.1, c5.2, bv3_val];
        by_cases ho : r.2 = o <;> [(have hv := v3 (ho ▸ h6 c5.1); simp [ho, hv.1]); (simp [ho]; cases tb <;> simp)])
    | (simp [valc, bv3, c6.1, c6.2, bv3_val];
        by_cases ho : r.2 = o <;> [(have hv := v3 (ho ▸ h6 c6.1); simp [ho, hv.2.1]); (simp [ho]; cases x0 <;> simp)])
    | (simp [valc, bv3, c7.1, c7.2, bv3_val];
        by_cases ho : r.2 = o <;> [(have hv := v3 (ho ▸ h6 c7.1); simp [ho, hv.2.2]); (simp [ho]; cases x1 <;> simp)])
    | (simp [valc, bv3, c8.1, c8.2.1, c8.2.2, bv3_val]; by_cases ho : r'.2 = o <;> simp [ho])
    | (simp [valc, bv3, c9.1, c9.2, bv3_val];
        by_cases ho : r.2 = o <;> by_cases ho' : r'.2 = o <;> simp [ho, ho'] <;> omega)

lemma valc_le (x0 x1 tb : Bool) (o : Nat) (r : Nat × Nat) : (valc x0 x1 tb o r).val ≤ 1 := by
  unfold valc
  split_ifs <;> simp [bv3_val, Bool.toNat_le]

lemma phi_le {N P L : Nat} (x : Fin (N + 2) → Bool) (tb : Bool) (o : Nat)
    (w : Fin (N + 2) ⊕ Fin P) : (@phi N P L x tb o w).val ≤ 1 := by
  rcases w with i | j
  · show (bv3 (x i)).val ≤ 1
    rw [bv3_val]
    exact Bool.toNat_le _
  · exact valc_le _ _ _ _ _

lemma phi_code {N P L : Nat} (x : Fin (N + 2) → Bool) (tb : Bool) (o : Nat)
    (w : Fin (N + 2) ⊕ Fin P) (hw : (@code (N + 2) P L w).1 ≠ 2) :
    @phi N P L x tb o w = valc (x 0) (x 1) tb o (@code (N + 2) P L w) := by
  rcases w with i | j
  · exact phi_inl x tb o i hw
  · rfl

lemma Mr_two (r r' : Nat × Nat) (h : r.1 = 2 ∨ r'.1 = 2) : Mr r r' = {-1, 0, 1} := by
  unfold Mr
  rcases h with h | h <;> simp [h]

theorem phi_ok {N L : Nat} (x : Fin (N + 2) → Bool) (tb : Bool) (o : Nat)
    (v1 : x 0 = true → tb = true) (v2 : x 1 = false → tb = true)
    (v3 : o < L → tb = true ∧ x 0 = false ∧ x 1 = true)
    (a b : Fin (N + 2) ⊕ Fin (3 + 2 * L)) :
    (((@phi N (3 + 2 * L) L x tb o b).val : Int) - (@phi N (3 + 2 * L) L x tb o a).val) ∈
      Mr (@code (N + 2) (3 + 2 * L) L a) (@code (N + 2) (3 + 2 * L) L b) := by
  have la := @phi_le N (3 + 2 * L) L x tb o a
  have lb := @phi_le N (3 + 2 * L) L x tb o b
  by_cases h2 : (@code (N + 2) (3 + 2 * L) L a).1 = 2 ∨ (@code (N + 2) (3 + 2 * L) L b).1 = 2
  · rw [Mr_two _ _ h2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · push_neg at h2
    rw [phi_code x tb o a h2.1, phi_code x tb o b h2.2]
    have hc : ∀ w : Fin (N + 2) ⊕ Fin (3 + 2 * L),
        ((@code (N + 2) (3 + 2 * L) L w).1 = 6 → (@code (N + 2) (3 + 2 * L) L w).2 < L) ∧
        ((@code (N + 2) (3 + 2 * L) L w).1 = 7 → (@code (N + 2) (3 + 2 * L) L w).2 < L) := by
      intro w
      rcases w with i | j
      · rcases code_inl_ne (P := 3 + 2 * L) (L := L) i with h | h | h <;> omega
      · rcases code_inr (N := N + 2) j j.isLt with h | h | h | h | h <;> omega
    exact valc_ok (x 0) (x 1) tb true o L _ _ h2.1 h2.2 (hc a).1 (hc b).2 v1 v2 v3
      (valc_le _ _ _ _ _) (valc_le _ _ _ _ _)

lemma z0 (L : Nat) : 0 < 3 + 2 * L := by omega
lemma z1 (L : Nat) : 1 < 3 + 2 * L := by omega
lemma z2 (L : Nat) : 2 < 3 + 2 * L := by omega

lemma mA : Mr (1, 0) (3, 0) = {-1, 1} := by simp [Mr]
lemma mB : Mr (0, 0) (4, 0) = {-1, 1} := by simp [Mr]
lemma mC : Mr (0, 0) (5, 0) = {0, 1} := by simp [Mr]
lemma mD : Mr (3, 0) (5, 0) = {0, 1} := by simp [Mr]
lemma mE (l : Nat) : Mr (6, l) (5, 0) = {0, 1} := by simp [Mr]
lemma mF (l : Nat) : Mr (6, l) (4, 0) = {0, 1} := by simp [Mr]
lemma mG (l : Nat) : Mr (6, l) (1, 0) = {0, 1} := by simp [Mr]
lemma mH (l : Nat) : Mr (6, l) (7, l) = {-1, 1} := by simp [Mr]
lemma mI (l l' : Nat) (h : l ≠ l') : Mr (6, l) (7, l') = {0, 1} := by simp [Mr, h]

lemma cl_lt (L l : Nat) (hl : l < L) : 3 + l < 3 + 2 * L := by omega
lemma ncl_lt (L l : Nat) (hl : l < L) : 3 + L + l < 3 + 2 * L := by omega

theorem extract {N L : Nat} (x : Fin (N + 2) → Bool) (r : Bool)
    (h : Fin (N + 2) ⊕ Fin (3 + 2 * L) → Fin 3)
    (hlev : ∀ w, (h w).val ≤ 1)
    (hin : ∀ i, (h (.inl i)).val = (x i).toNat)
    (hE : ∀ a b, ((h b).val : Int) - (h a).val ∈
      Mr (@code (N + 2) (3 + 2 * L) L a) (@code (N + 2) (3 + 2 * L) L b))
    (hst : (((h (.inr ⟨2, z2 L⟩)).val : Int) - (h (.inl 1)).val).natAbs = 1 ∨
      (r = true ∧ h (.inr ⟨2, z2 L⟩) = h (.inl 1))) :
    ∃ tb o, o ≤ L ∧ (x 0 = true → tb = true) ∧ (x 1 = false → tb = true) ∧
      (o < L → tb = true ∧ x 0 = false ∧ x 1 = true) ∧ (tb ≠ x 1 ∨ r = true) ∧
      h = @phi N (3 + 2 * L) L x tb o := by
  have h01 : (1 : Fin (N + 2)).val = 1 := by simp
  have cX0 : @code (N + 2) (3 + 2 * L) L (.inl 0) = (0, 0) := by simp [code]
  have cX1 : @code (N + 2) (3 + 2 * L) L (.inl 1) = (1, 0) := by simp [code]
  have cNS : @code (N + 2) (3 + 2 * L) L (.inr ⟨0, z0 L⟩) = (3, 0) := by simp [code]
  have cNX : @code (N + 2) (3 + 2 * L) L (.inr ⟨1, z1 L⟩) = (4, 0) := by simp [code]
  have cTT : @code (N + 2) (3 + 2 * L) L (.inr ⟨2, z2 L⟩) = (5, 0) := by simp [code]
  have cC : ∀ l (hl : l < L), @code (N + 2) (3 + 2 * L) L (.inr ⟨3 + l, by omega⟩) = (6, l) := by
    intro l hl
    simp only [code]
    split_ifs <;> simp_all <;> omega
  have cNC : ∀ l (hl : l < L),
      @code (N + 2) (3 + 2 * L) L (.inr ⟨3 + L + l, by omega⟩) = (7, l) := by
    intro l hl
    simp only [code]
    split_ifs <;> simp_all <;> omega
  have in0 := hin 0
  have in1 := hin 1
  have fNS : (h (.inr ⟨0, z0 L⟩)).val + (h (.inl 1)).val = 1 := by
    have e := hE (.inl 1) (.inr ⟨0, z0 L⟩)
    rw [cX1, cNS, mA] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    have := hlev (.inl 1)
    have := hlev (.inr ⟨0, z0 L⟩)
    omega
  have fNX : (h (.inr ⟨1, z1 L⟩)).val + (h (.inl 0)).val = 1 := by
    have e := hE (.inl 0) (.inr ⟨1, z1 L⟩)
    rw [cX0, cNX, mB] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    have := hlev (.inl 0)
    have := hlev (.inr ⟨1, z1 L⟩)
    omega
  have fT0 : (h (.inl 0)).val ≤ (h (.inr ⟨2, z2 L⟩)).val := by
    have e := hE (.inl 0) (.inr ⟨2, z2 L⟩)
    rw [cX0, cTT, mC] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    omega
  have fT1 : (h (.inr ⟨0, z0 L⟩)).val ≤ (h (.inr ⟨2, z2 L⟩)).val := by
    have e := hE (.inr ⟨0, z0 L⟩) (.inr ⟨2, z2 L⟩)
    rw [cNS, cTT, mD] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    omega
  have fC : ∀ l (hl : l < L),
      (h (.inr ⟨3 + l, by omega⟩)).val ≤ (h (.inr ⟨2, z2 L⟩)).val ∧
      (h (.inr ⟨3 + l, by omega⟩)).val ≤ (h (.inr ⟨1, z1 L⟩)).val ∧
      (h (.inr ⟨3 + l, by omega⟩)).val ≤ (h (.inl 1)).val := by
    intro l hl
    have e1 := hE (.inr ⟨3 + l, by omega⟩) (.inr ⟨2, z2 L⟩)
    have e2 := hE (.inr ⟨3 + l, by omega⟩) (.inr ⟨1, z1 L⟩)
    have e3 := hE (.inr ⟨3 + l, by omega⟩) (.inl 1)
    rw [cC l hl, cTT, mE] at e1
    rw [cC l hl, cNX, mF] at e2
    rw [cC l hl, cX1, mG] at e3
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3
    omega
  have fNC : ∀ l (hl : l < L),
      (h (.inr ⟨3 + L + l, by omega⟩)).val + (h (.inr ⟨3 + l, by omega⟩)).val = 1 := by
    intro l hl
    have e := hE (.inr ⟨3 + l, by omega⟩) (.inr ⟨3 + L + l, by omega⟩)
    rw [cC l hl, cNC l hl, mH] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    have := hlev (.inr ⟨3 + l, by omega⟩)
    have := hlev (.inr ⟨3 + L + l, by omega⟩)
    omega
  have fCC : ∀ l l' (hl : l < L) (hl' : l' < L), l ≠ l' →
      (h (.inr ⟨3 + l, by omega⟩)).val ≤ (h (.inr ⟨3 + L + l', by omega⟩)).val := by
    intro l l' hl hl' hne
    have e := hE (.inr ⟨3 + l, by omega⟩) (.inr ⟨3 + L + l', by omega⟩)
    rw [cC l hl, cNC l' hl', mI l l' hne] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    omega
  have hT := hlev (.inr ⟨2, z2 L⟩)
  have hX0 := hlev (.inl 0)
  have hX1 := hlev (.inl 1)
  obtain ⟨o, hoL, ho⟩ : ∃ o, o ≤ L ∧ ∀ l (hl : l < L),
      (h (.inr ⟨3 + l, by omega⟩)).val = if l = o then 1 else 0 := by
    by_cases hex : ∃ l, ∃ hl : l < L, (h (.inr ⟨3 + l, by omega⟩)).val = 1
    · obtain ⟨l0, hl0, h1⟩ := hex
      refine ⟨l0, by omega, fun l hl => ?_⟩
      by_cases e : l = l0
      · subst e
        simp [h1]
      · have a := fCC l0 l hl0 hl (Ne.symm e)
        have b := fNC l hl
        have c := hlev (.inr ⟨3 + L + l, by omega⟩)
        simp only [e, if_false]
        omega
    · push_neg at hex
      refine ⟨L, le_refl _, fun l hl => ?_⟩
      have a := hex l hl
      have c := hlev (.inr ⟨3 + l, by omega⟩)
      simp only [show l ≠ L by omega, if_false]
      omega
  refine ⟨decide ((h (.inr ⟨2, z2 L⟩)).val = 1), o, hoL, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    rw [hx] at in0
    simp at in0
    simp
    omega
  · intro hx
    rw [hx] at in1
    simp at in1
    simp
    omega
  · intro hol
    have a := ho o hol
    simp only [if_true] at a
    have b := fC o hol
    rw [a] at b
    refine ⟨by simp; omega, ?_, ?_⟩
    · cases hx : x 0
      · rfl
      · rw [hx] at in0
        simp at in0
        omega
    · cases hx : x 1
      · rw [hx] at in1
        simp at in1
        omega
      · rfl
  · rcases hst with a | ⟨a, -⟩
    · left
      intro e
      cases hx : x 1 <;> rw [hx] at in1 e <;> simp at in1 e <;> omega
    · right
      exact a
  · funext w
    apply Fin.ext
    rcases w with i | j
    · show (h (.inl i)).val = (bv3 (x i)).val
      rw [bv3_val, hin i]
    · show (h (.inr j)).val = (valc (x 0) (x 1) _ o (@code (N + 2) (3 + 2 * L) L (.inr j))).val
      have hj := j.isLt
      by_cases j0 : j.val = 0
      · have e : j = ⟨0, z0 L⟩ := Fin.ext j0
        subst e
        rw [cNS]
        have vv : ∀ tb' : Bool, valc (x 0) (x 1) tb' o (3, 0) = bv3 (!x 1) := fun _ => by simp [valc]
        rw [vv, bv3_val]
        cases hx : x 1 <;> simp only [hx, Bool.not_true, Bool.not_false, Bool.toNat_true,
          Bool.toNat_false] at in1 ⊢ <;> omega
      by_cases j1 : j.val = 1
      · have e : j = ⟨1, z1 L⟩ := Fin.ext j1
        subst e
        rw [cNX]
        have vv : ∀ tb' : Bool, valc (x 0) (x 1) tb' o (4, 0) = bv3 (!x 0) := fun _ => by simp [valc]
        rw [vv, bv3_val]
        cases hx : x 0 <;> simp only [hx, Bool.not_true, Bool.not_false, Bool.toNat_true,
          Bool.toNat_false] at in0 ⊢ <;> omega
      by_cases j2 : j.val = 2
      · have e : j = ⟨2, z2 L⟩ := Fin.ext j2
        subst e
        rw [cTT]
        have vv : ∀ tb' : Bool, valc (x 0) (x 1) tb' o (5, 0) = bv3 tb' := fun _ => by simp [valc]
        rw [vv, bv3_val]
        by_cases t1 : (h (.inr ⟨2, z2 L⟩)).val = 1
        · rw [decide_eq_true t1]
          simp only [Bool.toNat_true]
          exact t1
        · rw [decide_eq_false t1]
          simp only [Bool.toNat_false]
          omega
      by_cases j3 : j.val < 3 + L
      · obtain ⟨l, hl, rfl⟩ : ∃ l, ∃ hl : l < L, j = ⟨3 + l, cl_lt L l hl⟩ :=
          ⟨j.val - 3, by omega, Fin.ext (by simp; omega)⟩
        rw [cC l hl, ho l hl]
        by_cases q : l = o <;> simp [valc, bv3_val, q]
      · obtain ⟨l, hl, rfl⟩ : ∃ l, ∃ hl : l < L, j = ⟨3 + L + l, ncl_lt L l hl⟩ :=
          ⟨j.val - 3 - L, by omega, Fin.ext (by simp; omega)⟩
        rw [cNC l hl]
        have a := fNC l hl
        rw [ho l hl] at a
        by_cases q : l = o <;> simp [valc, bv3_val, q] at a ⊢ <;> omega

def valid (L : Nat) (x0 x1 r tb : Bool) (o : Nat) : Prop :=
  o ≤ L ∧ (x0 = true → tb = true) ∧ (x1 = false → tb = true) ∧
    (o < L → tb = true ∧ x0 = false ∧ x1 = true) ∧ (tb ≠ x1 ∨ r = true)

lemma mem01 : ∀ c : Fin 3, c ∈ ({0, 1} : Finset (Fin 3)) ↔ c.val ≤ 1 := by decide

lemma phi_inj {N L : Nat} (x : Fin (N + 2) → Bool) (tb tb' : Bool) (o o' : Nat)
    (ho : o ≤ L) (ho' : o' ≤ L)
    (e : @phi N (3 + 2 * L) L x tb o = @phi N (3 + 2 * L) L x tb' o') : tb = tb' ∧ o = o' := by
  have cTT : @code (N + 2) (3 + 2 * L) L (.inr ⟨2, z2 L⟩) = (5, 0) := by simp [code]
  have cC : ∀ l (hl : l < L), @code (N + 2) (3 + 2 * L) L (.inr ⟨3 + l, cl_lt L l hl⟩) = (6, l) := by
    intro l hl
    simp only [code]
    split_ifs <;> simp_all <;> omega
  have et := congrFun e (.inr ⟨2, z2 L⟩)
  have vt : ∀ tb0 o0, @phi N (3 + 2 * L) L x tb0 o0 (.inr ⟨2, z2 L⟩) = bv3 tb0 := by
    intro tb0 o0
    show valc _ _ _ _ (@code (N + 2) (3 + 2 * L) L (.inr ⟨2, z2 L⟩)) = _
    rw [cTT]
    simp [valc]
  have vc : ∀ tb0 o0 l (hl : l < L),
      @phi N (3 + 2 * L) L x tb0 o0 (.inr ⟨3 + l, cl_lt L l hl⟩) = bv3 (decide (l = o0)) := by
    intro tb0 o0 l hl
    show valc _ _ _ _ (@code (N + 2) (3 + 2 * L) L (.inr ⟨3 + l, cl_lt L l hl⟩)) = _
    rw [cC l hl]
    simp [valc]
  rw [vt, vt] at et
  refine ⟨by cases tb <;> cases tb' <;> simp_all [bv3], ?_⟩
  by_contra hne
  rcases Nat.lt_or_ge o L with h1 | h1
  · have := congrFun e (.inr ⟨3 + o, cl_lt L o h1⟩)
    rw [vc tb o o h1, vc tb' o' o h1] at this
    simp [bv3, hne] at this
  · have h2 : o' < L := by omega
    have := congrFun e (.inr ⟨3 + o', cl_lt L o' h2⟩)
    rw [vc tb o o' h2, vc tb' o' o' h2] at this
    simp [bv3, Ne.symm hne] at this

theorem count_of {N L : Nat} (x : Fin (N + 2) → Bool) (r : Bool)
    (S : Finset (Fin (N + 2) ⊕ Fin (3 + 2 * L) → Fin 3))
    (key : ∀ h, h ∈ S ↔ ∃ tb o, valid L (x 0) (x 1) r tb o ∧ h = @phi N (3 + 2 * L) L x tb o)
    (I : Finset (Bool × Nat)) (hI : ∀ tb o, valid L (x 0) (x 1) r tb o ↔ (tb, o) ∈ I) :
    S.card = I.card := by
  have e : S = I.image (fun p => @phi N (3 + 2 * L) L x p.1 p.2) := by
    ext h
    rw [key, Finset.mem_image]
    constructor
    · rintro ⟨tb, o, hv, rfl⟩
      exact ⟨(tb, o), (hI tb o).mp hv, rfl⟩
    · rintro ⟨⟨tb, o⟩, hp, rfl⟩
      exact ⟨tb, o, (hI tb o).mpr hp, rfl⟩
  rw [e]
  apply Finset.card_image_of_injOn
  rintro ⟨tb, o⟩ hp ⟨tb', o'⟩ hp' hq
  have a := (hI tb o).mpr hp
  have b := (hI tb' o').mpr hp'
  obtain ⟨h1, h2⟩ := phi_inj x tb tb' o o' a.1 b.1 hq
  simp [h1, h2]

theorem upper (n m : Nat) (hm : 2 ≤ m) :
    ∃ (p q : Nat) (levels : Fin (n+2) ⊕ Fin p → Finset (Fin 3)) (u v : Fin q → Fin (n+2) ⊕ Fin p)
      (menu : Fin q → Finset Int) (s t : Fin (n+2) ⊕ Fin p),
      (∀ j, (levels j).card ≤ 2) ∧ (∀ e d, d ∈ menu e → d.natAbs ≤ 1) ∧
      ∀ (Sol : Bool → (Fin (n+2) → Bool) → Finset (Fin (n+2) ⊕ Fin p → Fin 3)),
        (∀ r x h, h ∈ Sol r x ↔ ((∀ j, h j ∈ levels j) ∧
          (∀ i, (h (.inl i)).val = (x i).toNat) ∧
          (∀ e, ((h (v e)).val : Int) - (h (u e)).val ∈ menu e) ∧
          ((((h t).val : Int) - (h s).val).natAbs = 1 ∨ (r = true ∧ h t = h s)))) →
        ∀ r x, (Sol r x).card ≤ m + 1 ∧
          ((r = true ∨ x 0 = false ∨ x 1 = false) → (Sol r x).card % m = 1) ∧
          (¬ (r = true ∨ x 0 = false ∨ x 1 = false) → (Sol r x).card = 0) := by
  classical
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩
  let V := Fin (n+2) ⊕ Fin (3 + 2 * L)
  let eqv := Fintype.equivFin (V × V)
  refine ⟨3 + 2 * L, Fintype.card (V × V), fun _ => {0, 1}, fun e => (eqv.symm e).1,
    fun e => (eqv.symm e).2,
    fun e => Mr (@code (n + 2) (3 + 2 * L) L (eqv.symm e).1) (@code (n + 2) (3 + 2 * L) L (eqv.symm e).2),
    .inl 1, .inr ⟨2, z2 L⟩, fun _ => (show ({0, 1} : Finset (Fin 3)).card ≤ 2 by decide), fun e d hd => Mr_small _ _ d hd, ?_⟩
  intro Sol hSol r x
  have key : ∀ h, h ∈ Sol r x ↔ ∃ tb o, valid L (x 0) (x 1) r tb o ∧
      h = @phi n (3 + 2 * L) L x tb o := by
    intro h
    rw [hSol]
    constructor
    · rintro ⟨hl, hi, he, hst⟩
      have hE : ∀ a b, ((h b).val : Int) - (h a).val ∈
          Mr (@code (n + 2) (3 + 2 * L) L a) (@code (n + 2) (3 + 2 * L) L b) := by
        intro a b
        have := he (eqv (a, b))
        simpa using this
      obtain ⟨tb, o, a1, a2, a3, a4, a5, a6⟩ :=
        extract x r h (fun w => (mem01 _).mp (hl w)) hi hE hst
      exact ⟨tb, o, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    · rintro ⟨tb, o, ⟨a1, a2, a3, a4, a5⟩, rfl⟩
      refine ⟨fun w => (mem01 _).mpr (phi_le x tb o w), fun i => ?_, fun e => ?_, ?_⟩
      · show (bv3 (x i)).val = _
        exact bv3_val _
      · exact phi_ok x tb o a2 a3 a4 _ _
      · have v1 : @phi n (3 + 2 * L) L x tb o (.inr ⟨2, z2 L⟩) = bv3 tb := by
          show valc _ _ _ _ (@code (n + 2) (3 + 2 * L) L (.inr ⟨2, z2 L⟩)) = _
          simp [code, valc]
        have v2 : @phi n (3 + 2 * L) L x tb o (.inl 1) = bv3 (x 1) := rfl
        rw [v1, v2]
        rcases a5 with a5 | a5
        · left
          cases tb <;> cases hx : x 1 <;> simp_all [bv3]
        · by_cases q : tb = x 1
          · right
            exact ⟨a5, by rw [q]⟩
          · left
            cases tb <;> cases hx : x 1 <;> simp_all [bv3]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases r
  · rw [count_of x false (Sol false x) key {(true, L)} (by
      intro tb o
      simp only [valid, h0, h1, Finset.mem_singleton, Prod.mk.injEq]
      cases tb <;> simp <;> omega)]
    simp <;> omega
  · rw [count_of x true (Sol true x) key {(true, L)} (by
      intro tb o
      simp only [valid, h0, h1, Finset.mem_singleton, Prod.mk.injEq]
      cases tb <;> simp <;> omega)]
    simp <;> omega
  · rw [count_of x false (Sol false x) key {(false, L)} (by
      intro tb o
      simp only [valid, h0, h1, Finset.mem_singleton, Prod.mk.injEq]
      cases tb <;> simp <;> omega)]
    simp <;> omega
  · rw [count_of x true (Sol true x) key
      (insert (false, L) (({true} : Finset Bool) ×ˢ Finset.range (L + 1)))
      (by
        intro tb o
        simp only [valid, h0, h1, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_range, Prod.mk.injEq]
        cases tb <;> simp <;> omega)]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_product, Finset.card_singleton,
      Finset.card_range]
    have hmod : (L + 1 + 1) % (L + 1) = 1 := by
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, fun _ => by rw [show 1 * (L + 1) + 1 = L + 1 + 1 by omega]; exact hmod,
      fun h => absurd (Or.inl rfl) h⟩
  · rw [count_of x false (Sol false x) key {(true, L)} (by
      intro tb o
      simp only [valid, h0, h1, Finset.mem_singleton, Prod.mk.injEq]
      cases tb <;> simp <;> omega)]
    simp <;> omega
  · rw [count_of x true (Sol true x) key {(true, L)} (by
      intro tb o
      simp only [valid, h0, h1, Finset.mem_singleton, Prod.mk.injEq]
      cases tb <;> simp <;> omega)]
    simp <;> omega
  · rw [count_of x false (Sol false x) key ∅ (by
      intro tb o
      simp only [valid, h0, h1]
      cases tb <;> simp)]
    simp
  · rw [count_of x true (Sol true x) key {(true, L)} (by
      intro tb o
      simp only [valid, h0, h1, Finset.mem_singleton, Prod.mk.injEq]
      cases tb <;> simp <;> omega)]
    simp <;> omega

end PEqualNP.Outside.L_lib_2897_aux

theorem PEqualNP.Outside.L_lib_2897 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(
  ∀ n p : Nat,
    let X := Fin n → Bool
    let V := Fin n ⊕ Fin p
    ∀ (lev : V → Bool → Int) (R : V → V → Int → Int → Prop)
      (H : X → V → Int),
      let fits := fun (x : X) (h : V → Int) =>
        (∀ i, h (.inl i) = lev (.inl i) (x i)) ∧
        (∀ v, ∃ b, h v = lev v b) ∧
        ∀ v w, R v w (h v) (h w)
      (∀ x, fits x (H x)) →
      (∀ x h, fits x h → h = H x) →
      ∀ u v : V, (∀ x, |H x v - H x u| ≤ 1) →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∃ k : Fin 2,
          ∀ x, (H x v = H x u ↔ ((S.filter (fun i => x i = true)).card % 2) = k.val)) ∧
(∀ n m : Nat, 2 ≤ m →
  let T := Fin (n+2)
  let feasible := fun (B : Nat) =>
    ∃ p q : Nat,
      let V := T ⊕ Fin p
      ∃ (levels : V → Finset (Fin 3)) (u v : Fin q → V) (menu : Fin q → Finset Int)
        (s t : V),
        (∀ j, (levels j).card ≤ 2) ∧ (∀ e d, d ∈ menu e → d.natAbs ≤ 1) ∧
        ∀ (release : Bool) (x : T → Bool),
          let count := (Finset.univ.filter (fun h : V → Fin 3 =>
            (∀ j, h j ∈ levels j) ∧ (∀ i, h (.inl i) = (if x i then 1 else 0)) ∧
            (∀ e, ((h (v e)).val : Int)-(h (u e)).val ∈ menu e) ∧
            ((((h t).val : Int)-(h s).val).natAbs = 1 ∨ (release = true ∧ h t = h s)))).card
          count ≤ B ∧ (if release = true ∨ x 0 = false ∨ x 1 = false
            then count % m = 1 else count = 0)
  IsLeast {B : Nat | feasible B} (m+1)) := by
  show _ ∧ _
  refine ⟨?_, ?_⟩
  · intro n p X V lev R H fits hfit huniq u v hd
    exact PEqualNP.Outside.L_lib_2897_aux.part1 n p lev R H hfit huniq u v hd _
  · intro n m hm T feasible
    refine ⟨?_, ?_⟩
    · obtain ⟨p, q, levels, u, v, menu, s, t, hlev, hmenu, hup⟩ :=
        PEqualNP.Outside.L_lib_2897_aux.upper n m hm
      show feasible (m + 1)
      refine ⟨p, q, levels, u, v, menu, s, t, hlev, hmenu, fun release x => ?_⟩
      letI inst : ∀ P : Prop, Decidable P := Classical.propDecidable
      let Sol : Bool → (Fin (n+2) → Bool) → Finset (Fin (n+2) ⊕ Fin p → Fin 3) := fun release x =>
        Finset.univ.filter (fun h : Fin (n+2) ⊕ Fin p → Fin 3 =>
            (∀ j, h j ∈ levels j) ∧ (∀ i, h (.inl i) = (if x i then 1 else 0)) ∧
            (∀ e, ((h (v e)).val : Int)-(h (u e)).val ∈ menu e) ∧
            ((((h t).val : Int)-(h s).val).natAbs = 1 ∨ (release = true ∧ h t = h s)))
      have hSol : ∀ r x h, h ∈ Sol r x ↔ ((∀ j, h j ∈ levels j) ∧
          (∀ i, (h (.inl i)).val = (x i).toNat) ∧
          (∀ e, ((h (v e)).val : Int) - (h (u e)).val ∈ menu e) ∧
          ((((h t).val : Int) - (h s).val).natAbs = 1 ∨ (r = true ∧ h t = h s))) := by
        intro r x h
        simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, b, c, d⟩
          exact ⟨a, fun i => (PEqualNP.Outside.L_lib_2897_aux.inp_iff _ _).mp (b i), c, d⟩
        · rintro ⟨a, b, c, d⟩
          exact ⟨a, fun i => (PEqualNP.Outside.L_lib_2897_aux.inp_iff _ _).mpr (b i), c, d⟩
      obtain ⟨k1, k2, k3⟩ := hup Sol hSol release x
      show (Sol release x).card ≤ m + 1 ∧ (if release = true ∨ x 0 = false ∨ x 1 = false
        then (Sol release x).card % m = 1 else (Sol release x).card = 0)
      refine ⟨k1, ?_⟩
      split_ifs with hc
      · exact k2 hc
      · exact k3 hc
    · intro B hB
      by_contra hlt
      have hBm : B ≤ m := by omega
      obtain ⟨p, q, levels, u, v, menu, s, t, hlev, hmenu, hc⟩ := hB
      letI inst : ∀ P : Prop, Decidable P := Classical.propDecidable
      let Sol : Bool → (Fin (n+2) → Bool) → Finset (Fin (n+2) ⊕ Fin p → Fin 3) := fun release x =>
        Finset.univ.filter (fun h : Fin (n+2) ⊕ Fin p → Fin 3 =>
            (∀ j, h j ∈ levels j) ∧ (∀ i, h (.inl i) = (if x i then 1 else 0)) ∧
            (∀ e, ((h (v e)).val : Int)-(h (u e)).val ∈ menu e) ∧
            ((((h t).val : Int)-(h s).val).natAbs = 1 ∨ (release = true ∧ h t = h s)))
      have key : ∀ (release : Bool) (x : Fin (n+2) → Bool), (Sol release x).card ≤ B ∧
          (if release = true ∨ x 0 = false ∨ x 1 = false
            then (Sol release x).card % m = 1 else (Sol release x).card = 0) := hc
      refine PEqualNP.Outside.L_lib_2897_aux.lower n m p q hm B hBm levels u v menu s t
        hlev Sol ?_ ?_
      · intro r x h
        simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, b, c, d⟩
          exact ⟨a, fun i => (PEqualNP.Outside.L_lib_2897_aux.inp_iff _ _).mp (b i), c, d⟩
        · rintro ⟨a, b, c, d⟩
          exact ⟨a, fun i => (PEqualNP.Outside.L_lib_2897_aux.inp_iff _ _).mpr (b i), c, d⟩
      · intro r x
        obtain ⟨k1, k2⟩ := key r x
        refine ⟨k1, fun hcond => ?_, fun hcond => ?_⟩
        · rwa [if_pos hcond] at k2
        · rwa [if_neg hcond] at k2
