import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2501

abbrev Moves (X : Type) := Equiv.Perm X × Equiv.Perm X

def Step {X : Type} (w : Moves X) (v z : X) : Prop :=
  w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v

def Connected {X : Type} (w : Moves X) : Prop :=
  ∀ x y, Relation.ReflTransGen (Step w) x y

def Sym {X : Type} (w : Moves X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x)}
  one_mem' := fun _ => ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh x
    change ∀ x, _ at hg hh
    change g (h (w.1 x)) = w.1 (g (h x)) ∧ g (h (w.2 x)) = w.2 (g (h x))
    exact ⟨by rw [(hh x).1, (hg (h x)).1], by rw [(hh x).2, (hg (h x)).2]⟩
  inv_mem' := by
    intro g hg x
    change ∀ x, _ at hg
    exact ⟨g.injective (by simpa using (hg (g.symm x)).1.symm),
      g.injective (by simpa using (hg (g.symm x)).2.symm)⟩

lemma sym_at {X : Type} {w : Moves X} (hw : Connected w) (x : X) :
    Function.Injective (fun g : Sym w => (g : Equiv.Perm X) x) := by
  intro g h he
  apply Subtype.ext
  ext y
  have hg := g.property
  have hh := h.property
  change ∀ x, _ at hg hh
  have path := hw x y
  induction path with
  | refl => exact he
  | @tail v z path edge ih =>
    rcases edge with e | e | e | e
    · rw [← e, (hg v).1, (hh v).1, ih]
    · apply w.1.injective
      rw [← (hg z).1, ← (hh z).1, e]
      exact ih
    · rw [← e, (hg v).2, (hh v).2, ih]
    · apply w.2.injective
      rw [← (hg z).2, ← (hh z).2, e]
      exact ih

instance symAction {X : Type} (w : Moves X) : MulAction (Sym w) X where
  smul g x := (g : Equiv.Perm X) x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem free_at {X : Type} {w : Moves X} (hw : Connected w) (x : X) :
    ∀ g : Sym w, g • x = x → g = 1 := by
  intro g h
  exact sym_at hw x (show g • x = (1 : Sym w) • x from h)

open MulAction in
noncomputable def orbitLabels {G X : Type} [Group G] [MulAction G X]
    (h : ∀ x : X, ∀ g : G, g • x = x → g = 1) :
    (Quotient (orbitRel G X) × G) ≃ X where
  toFun p := p.2 • p.1.out
  invFun x := ⟨Quotient.mk (orbitRel G X) x,
    Classical.choose (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x)).symm)⟩
  right_inv x :=
    Classical.choose_spec (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) x)).symm)
  left_inv := by
    intro ⟨q, g⟩
    have hq : Quotient.mk (orbitRel G X) (g • q.out) = q :=
      (Quotient.sound (show ∃ a : G, a • q.out = g • q.out from ⟨g, rfl⟩)).trans
        (Quotient.out_eq q)
    apply Prod.ext hq
    dsimp
    generalize_proofs hp
    have hs := Classical.choose_spec hp
    change Classical.choose hp • (Quotient.mk (orbitRel G X) (g • q.out)).out = g • q.out at hs
    have hs' : Classical.choose hp • q.out = g • q.out :=
      (congrArg (fun r : Quotient (orbitRel G X) => Classical.choose hp • r.out) hq).symm.trans hs
    have he : (g⁻¹ * Classical.choose hp) • q.out = q.out := by
      rw [mul_smul, hs', inv_smul_smul]
    exact inv_mul_eq_one.mp (h _ _ he) |>.symm

lemma card_sym_dvd {X : Type} [Finite X] {w : Moves X} (hw : Connected w) :
    Nat.card (Sym w) ∣ Nat.card X := by
  rw [← Nat.card_congr (orbitLabels (free_at hw)), Nat.card_prod]
  exact dvd_mul_left _ _

def Accept {X : Type} (w z : Moves X) : Prop :=
  ∃ f : Equiv.Perm X, ∀ b : Sym z, ∃ a : Sym w,
    ∀ x, (b : Equiv.Perm X) (f x) = f ((a : Equiv.Perm X) x)

lemma accept_refl {X : Type} (w : Moves X) : Accept w w :=
  ⟨Equiv.refl _, fun b => ⟨b, fun _ => rfl⟩⟩

lemma accept_iso {X : Type} [Finite X] {w z : Moves X}
    (h : Accept w z) (hc : Nat.card (Sym w) = Nat.card (Sym z)) :
    Nonempty (Sym z ≃* Sym w) := by
  rcases h with ⟨f, hf⟩
  let φ : Sym z →* Sym w :=
    { toFun := fun b => ⟨f.trans ((b : Equiv.Perm X).trans f.symm), by
        obtain ⟨a, ha⟩ := hf b
        have he : f.trans ((b : Equiv.Perm X).trans f.symm) = (a : Equiv.Perm X) := by
          ext x
          simpa using congrArg f.symm (ha x)
        exact he.symm ▸ a.property⟩
      map_one' := by apply Subtype.ext; ext x; simp
      map_mul' := by intro a b; apply Subtype.ext; ext x; simp }
  have hi : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    ext x
    have he := congrArg (fun g : Sym w => (g : Equiv.Perm X) (f.symm x)) hab
    exact f.symm.injective (by simpa [φ] using he)
  let e := Classical.choice (Finite.card_eq.mp hc)
  have hs := Finite.surjective_of_injective (f := e ∘ φ) (e.injective.comp hi)
  exact ⟨MulEquiv.ofBijective φ ⟨hi, fun y => by
    obtain ⟨x,hx⟩ := hs (e y)
    exact ⟨x,e.injective hx⟩⟩⟩

lemma sym_conj {X : Type} [Finite X] {w z : Moves X} (hw : Connected w) (hz : Connected z)
    (e : Sym w ≃* Sym z) :
    ∃ f : Equiv.Perm X, ∀ a : Sym w, ∀ x, (e a : Sym z) • f x = f (a • x) := by
  classical
  let ew := orbitLabels (free_at hw)
  let ez := orbitLabels (free_at hz)
  let Qw := Quotient (MulAction.orbitRel (Sym w) X)
  let Qz := Quotient (MulAction.orbitRel (Sym z) X)
  have hwc : Nat.card Qw * Nat.card (Sym w) = Nat.card X := by
    rw [← Nat.card_prod]; exact Nat.card_congr ew
  have hzc : Nat.card Qz * Nat.card (Sym z) = Nat.card X := by
    rw [← Nat.card_prod]; exact Nat.card_congr ez
  rw [← Nat.card_congr e.toEquiv] at hzc
  have heq : Nat.card Qw = Nat.card Qz := Nat.eq_of_mul_eq_mul_right
    Finite.card_pos (hwc.trans hzc.symm)
  let eqv : Qw ≃ Qz := Classical.choice (Finite.card_eq.mp heq)
  refine ⟨ew.symm.trans ((Equiv.prodCongr eqv e.toEquiv).trans ez), ?_⟩
  intro a x
  obtain ⟨⟨q, b⟩, rfl⟩ := ew.surjective x
  have hew (c : Sym w) : ew (q,c) = c • q.out := rfl
  have h : a • ew (q,b) = ew (q,a*b) := by rw [hew, hew, mul_smul]
  rw [h]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  change e a • (e b • (eqv q).out) = e (a*b) • (eqv q).out
  rw [map_mul, mul_smul]

lemma accept_congr {X : Type} [Finite X] {w z : Moves X}
    (hw : Connected w) (hz : Connected z) (e : Sym w ≃* Sym z) (v : Moves X) :
    Accept w v ↔ Accept z v := by
  have forward {w z : Moves X} (hw : Connected w) (hz : Connected z)
      (e : Sym w ≃* Sym z) : Accept w v → Accept z v := by
    obtain ⟨f,hf⟩ := sym_conj hw hz e
    rintro ⟨k,hk⟩
    refine ⟨f.symm.trans k, fun b => ?_⟩
    obtain ⟨a,ha⟩ := hk b
    refine ⟨e a, fun x => ?_⟩
    obtain ⟨y,rfl⟩ := f.surjective x
    have h : (e a : Equiv.Perm X) (f y) = f ((a : Equiv.Perm X) y) := hf a y
    simpa [h] using ha y
  exact ⟨forward hw hz e, forward hz hw e.symm⟩

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

instance bitsFinite (n : Nat) : Fintype (Bits n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool × Bits n))

lemma bits_card (n : Nat) : Fintype.card (Bits n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × Bits n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

def nilBits : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false, nilBits n)

def foldBits {A : Type} (op : A → A → A) (unit : A) :
    (n : Nat) → (Fin n → A) → Bits n → A
  | 0, _, _ => unit
  | n+1, a, u =>
    if u.1 then op (a 0) (foldBits op unit n (fun i => a i.succ) u.2)
    else foldBits op unit n (fun i => a i.succ) u.2

lemma fold_map {A B : Type} (m : A → A → A) (k : B → B → B)
    (a : A) (b : B) (f : A → B) (h₁ : f a = b)
    (h₂ : ∀ x y, f (m x y) = k (f x) (f y))
    (n : Nat) (v : Fin n → A) (u : Bits n) :
    f (foldBits m a n v u) = foldBits k b n (f ∘ v) u := by
  induction n with
  | zero => exact h₁
  | succ n ih =>
    rcases (show Bool × Bits n from u) with ⟨c,u⟩
    cases c <;> simp [foldBits, h₂, ih, Function.comp_def]

def Code : Nat → Type
  | 0 => Unit
  | n+1 => Code n × (Bits n × (Fin n → Bits n))

instance codeFinite (n : Nat) : Fintype (Code n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Code n × (Bits n × (Fin n → Bits n))))

lemma code_card (n : Nat) : Fintype.card (Code n) ≤ 2 ^ (n ^ 3) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change Fintype.card (Code n × (Bits n × (Fin n → Bits n))) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, bits_card, ← pow_mul, ← pow_add]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

def decode : (n : Nat) → Code n → Bits n → Bits n → Bits n
  | 0, _, _, _ => ()
  | n+1, c, x, y =>
    let m := decode n c.1
    let v := if y.1 then foldBits m (nilBits n) n c.2.2 x.2 else x.2
    let q := m v y.2
    (xor x.1 y.1, if x.1 && y.1 then m c.2.1 q else q)

lemma fold_nil {G : Type} [Group G] (n : Nat) (a : Fin n → G) :
    foldBits (· * ·) 1 n a (nilBits n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

noncomputable def twoLabels {G : Type} [Group G] (H : Subgroup G)
    (hi : H.index = 2) (a : G) (ha : a ∉ H) : (Bool × H) ≃ G := by
  classical
  let f : Bool × H → G := fun p => if p.1 then a * (p.2 : G) else p.2
  have hnot (x : H) : a * (x : G) ∉ H := by
    rw [H.mul_mem_iff_of_index_two hi]
    simpa [x.property] using ha
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨b,x⟩ ⟨d,y⟩ h
    change (if b then a * (x : G) else x) = (if d then a * (y : G) else y) at h
    cases b <;> cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at h
    · exact Prod.ext rfl (Subtype.ext h)
    · exact (hnot y (h ▸ x.property)).elim
    · exact (hnot x (h.symm ▸ y.property)).elim
    · exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro x
    by_cases hx : x ∈ H
    · exact ⟨(false, ⟨x,hx⟩), rfl⟩
    · have hn : a⁻¹ * x ∈ H := by
        rw [H.mul_mem_iff_of_index_two hi, H.inv_mem_iff]
        exact iff_of_false ha hx
      exact ⟨(true, ⟨a⁻¹ * x,hn⟩), by simp [f, ← mul_assoc]⟩

lemma encodable_group (n : Nat) (G : Type) [Group G] [Finite G]
    (hcard : Nat.card G = 2 ^ n) :
    ∃ (c : Code n) (a : Fin n → G) (e : Bits n ≃ G),
      (∀ u, e u = foldBits (· * ·) 1 n a u) ∧
      ∀ u v, e (decode n c u v) = e u * e v := by
  induction n generalizing G with
  | zero =>
    have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard.le)
    let e : Bits 0 ≃ G := ⟨fun _ => 1, fun _ => (), fun x => by cases (show Unit from x); rfl,
      fun x => Subsingleton.elim _ x⟩
    exact ⟨(), Fin.elim0, e, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := n)
      (by rw [hcard, pow_succ]; exact dvd_mul_right _ _)
    have hi : H.index = 2 := by
      have hh := H.card_mul_index
      rw [hcard, hH, pow_succ] at hh
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hh
    obtain ⟨a,ha,_⟩ := H.index_eq_two_iff_exists_notMem_and.mp hi
    obtain ⟨c,b,e,he,hm⟩ := ih H hH
    let e' : Bits (n+1) ≃ G := (Equiv.prodCongr (Equiv.refl Bool) e).trans (twoLabels H hi a ha)
    let b' : Fin (n+1) → G := Fin.cases a (fun i => (b i : G))
    let square : H := ⟨a*a, H.mul_self_mem_of_index_two hi a⟩
    let conj : H →* H :=
      { toFun := fun x => ⟨a⁻¹ * (x : G) * a,
          by simpa using (H.normal_of_index_eq_two hi).conj_mem _ x.property a⁻¹⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := by
          intro x y
          apply Subtype.ext
          change a⁻¹ * ((x : G) * y) * a = (a⁻¹ * x * a) * (a⁻¹ * y * a)
          group }
    have hn : e (nilBits n) = 1 := (he _).trans (fold_nil n b)
    have hcon (u : Bits n) :
        e (foldBits (decode n c) (nilBits n) n (e.symm ∘ conj ∘ b) u) = conj (e u) := by
      rw [fold_map _ _ _ _ e hn hm]
      rw [he u, fold_map _ _ _ _ conj (map_one _) (map_mul _)]
      congr 1
      funext i
      simp
    have happ (d : Bool) (u : Bits n) :
        e' (d,u) = if d then a * (e u : G) else e u := rfl
    refine ⟨(c, e.symm square, e.symm ∘ conj ∘ b), b', e', ?_, ?_⟩
    · intro u
      rcases (show Bool × Bits n from u) with ⟨d,u⟩
      have h := fold_map (· * ·) (· * ·) 1 1 H.subtype (map_one _) (map_mul _) n b u
      have hh : (e u : G) = foldBits (· * ·) 1 n (fun i => (b i : G)) u := by
        rw [he]; exact h
      cases d <;> simpa [happ, foldBits, b', hh]
    · intro u v
      rcases (show Bool × Bits n from u) with ⟨d,u⟩
      rcases (show Bool × Bits n from v) with ⟨f,v⟩
      have hval (x : H) : (conj x : G) = a⁻¹ * (x : G) * a := rfl
      cases d <;> cases f <;>
        simp [decode, happ, hm, hcon, square, hval] <;> group

def same_code {n : Nat} {G H : Type} [Group G] [Group H] (c : Code n)
    (e : Bits n ≃ G) (f : Bits n ≃ H)
    (he : ∀ u v, e (decode n c u v) = e u * e v)
    (hf : ∀ u v, f (decode n c u v) = f u * f v) : G ≃* H where
  toEquiv := e.symm.trans f
  map_mul' x y := by
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    change f (e.symm (e u * e v)) = f (e.symm (e u)) * f (e.symm (e v))
    simp only [Equiv.symm_apply_apply]
    rw [← he, Equiv.symm_apply_apply, hf]

def sheetMove (G : Type) (m : Nat) : Equiv.Perm (G × Fin m) :=
  Equiv.prodCongr (Equiv.refl _) (finRotate m)

def translate {G : Type} [Group G] {k m : Nat} (a : Fin k → G) (j : Fin m) : G :=
  if h : j.val < k then a ⟨j.val,h⟩ else 1

def groupMove {G : Type} [Group G] {k m : Nat} (a : Fin k → G) :
    Equiv.Perm (G × Fin m) where
  toFun x := (x.1 * translate a x.2, x.2)
  invFun x := (x.1 * (translate a x.2)⁻¹, x.2)
  left_inv x := by simp
  right_inv x := by simp

def sheetMoves {G : Type} [Group G] {k m : Nat} (a : Fin k → G) : Moves (G × Fin m) :=
  (sheetMove G m, groupMove a)

lemma step_symm {X : Type} {w : Moves X} {x y : X} : Step w x y → Step w y x := by
  unfold Step
  tauto

lemma path_symm {X : Type} {w : Moves X} {x y : X}
    (h : Relation.ReflTransGen (Step w) x y) :
    Relation.ReflTransGen (Step w) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (Relation.ReflTransGen.single (step_symm e)).trans ih

lemma sheet_reach {G : Type} [Group G] {k m : Nat} (a : Fin k → G)
    (x : G) (i j : Fin (m+1)) :
    Relation.ReflTransGen (Step (sheetMoves a)) (x,i) (x,j) := by
  have h (j : Fin (m+1)) :
      Relation.ReflTransGen (Step (sheetMoves a)) (x, (0 : Fin (m+1))) (x,j) := by
    obtain ⟨r,hr⟩ := j
    induction r with
    | zero => exact .refl
    | succ r ih =>
      have hb : r < m := by omega
      exact (ih (by omega)).tail (Or.inl (by
        change (x, finRotate (m+1) ⟨r,by omega⟩) = _
        rw [finRotate_of_lt hb]))
  exact (path_symm (h i)).trans (h j)

lemma sheet_connected {G : Type} [Group G] {k m : Nat} (a : Fin k → G)
    (hk : k ≤ m+1) (ha : Subgroup.closure (Set.range a) = ⊤) :
    Connected (sheetMoves (m := m+1) a) := by
  let H : Subgroup G :=
    { carrier := {g | ∀ x : G, ∀ j : Fin (m+1),
        Relation.ReflTransGen (Step (sheetMoves a)) (x,j) (x*g,j)}
      one_mem' := by intro x j; simp; exact .refl
      mul_mem' := by
        intro g h hg hh x j
        change ∀ x j, _ at hg hh
        simpa only [mul_assoc] using (hg x j).trans (hh (x*g) j)
      inv_mem' := by
        intro g hg x j
        change ∀ x j, _ at hg
        exact path_symm (by simpa using hg (x*g⁻¹) j) }
  have hle : Subgroup.closure (Set.range a) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro _ ⟨i,rfl⟩ x j
    let q : Fin (m+1) := ⟨i.val, i.isLt.trans_le hk⟩
    have edge : Step (sheetMoves a) (x,q) (x*a i,q) := by
      exact Or.inr (Or.inr (Or.inl (by
        change (x * translate a q,q) = _
        simp [q, translate, i.isLt])))
    exact (sheet_reach a x j q).trans ((Relation.ReflTransGen.single edge).trans
      (sheet_reach a (x*a i) q j))
  rw [ha] at hle
  rintro ⟨x,i⟩ ⟨y,j⟩
  have h : x⁻¹*y ∈ H := hle (Subgroup.mem_top _)
  change ∀ x j, _ at h
  have hxy : Relation.ReflTransGen (Step (sheetMoves a)) (x,i) (y,i) := by simpa using h x i
  exact hxy.trans (sheet_reach a y i j)

lemma translate_ne_one {G : Type} [Group G] {k m : Nat} {a : Fin k → G}
    (ha : ∀ i, a i ≠ 1) (j : Fin m) : translate a j ≠ 1 ↔ j.val < k := by
  by_cases h : j.val < k
  · simp [translate, h, ha]
  · simp [translate, h]

noncomputable def sheetSym {G : Type} [Group G] {k m : Nat} (a : Fin k → G)
    (hk : 0 < k) (hm : k < m+1) (ha : ∀ i, a i ≠ 1)
    (hc : Subgroup.closure (Set.range a) = ⊤) :
    G ≃* Sym (sheetMoves (m := m+1) a) := by
  let w := sheetMoves (m := m+1) a
  let b : G × Fin (m+1) := (1,Fin.last m)
  let f : G →* Sym w :=
    { toFun := fun g => ⟨
        ⟨fun x => (g*x.1,x.2), fun x => (g⁻¹*x.1,x.2),
          fun x => by simp, fun x => by simp⟩,
        fun x => ⟨rfl, by
          change (g * (x.1 * translate a x.2),x.2) =
            (g * x.1 * translate a x.2,x.2)
          rw [mul_assoc]⟩⟩
      map_one' := by apply Subtype.ext; ext x <;> simp
      map_mul' := by
        intro g h
        apply Subtype.ext
        apply Equiv.ext
        intro x
        change (g*h*x.1,x.2) = (g*(h*x.1),x.2)
        rw [mul_assoc] }
  have hf (g : G) : (f g : Equiv.Perm (G × Fin (m+1))) b = (g,Fin.last m) := by
    change (g*1,Fin.last m) = _; rw [mul_one]
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro g h he
    exact congrArg Prod.fst ((hf g).symm.trans ((congrArg
      (fun p : Sym w => (p : Equiv.Perm (G × Fin (m+1))) b) he).trans (hf h)))
  · intro g
    let p : Equiv.Perm (G × Fin (m+1)) := g
    have hg := g.property
    change ∀ x, p (w.1 x) = w.1 (p x) ∧ p (w.2 x) = w.2 (p x) at hg
    have fixed (x : G × Fin (m+1)) : w.2 x = x ↔ ¬ x.2.val < k := by
      change (x.1 * translate a x.2,x.2) = x ↔ _
      have he : (x.1 * translate a x.2,x.2) = x ↔ translate a x.2 = 1 := by
        constructor
        · intro h
          apply mul_left_cancel (a := x.1)
          simpa using congrArg Prod.fst h
        · intro h
          simp [h]
      rw [he, ← translate_ne_one ha x.2]
      simp
    have preserve (x : G × Fin (m+1)) : w.2 (p x) = p x ↔ w.2 x = x := by
      rw [← (hg x).2, p.injective.eq_iff]
    have hboundary : ((p b).2).val = m := by
      have h0 : ¬ (p b).2.val < k := by
        apply (fixed _).mp ((preserve b).mpr ((fixed b).mpr ?_))
        change ¬ m < k
        omega
      have h1 : (finRotate (m+1) (p b).2).val < k := by
        have hx : ¬ w.2 (w.1 b) = w.1 b := by
          rw [fixed]
          change ¬ ¬ (finRotate (m+1) (Fin.last m)).val < k
          simpa only [finRotate_last, Fin.val_zero, not_not] using hk
        have hy : ¬ w.2 (w.1 (p b)) = w.1 (p b) := by
          rw [← (hg b).1, preserve]
          exact hx
        rw [fixed] at hy
        exact not_not.mp hy
      have hj := (p b).2.isLt
      by_contra hn
      have ht : (p b).2.val < m := by omega
      rw [show (p b).2 = ⟨(p b).2.val,hj⟩ from rfl, finRotate_of_lt ht] at h1
      change (p b).2.val + 1 < k at h1
      omega
    refine ⟨(p b).1, sym_at (sheet_connected a hm.le hc) b ?_⟩
    change (f (p b).1 : Equiv.Perm (G × Fin (m+1))) b = p b
    rw [hf]
    exact Prod.ext rfl (Fin.ext hboundary.symm)

def transportMoves {X Y : Type} (e : X ≃ Y) (w : Moves X) : Moves Y :=
  (e.permCongr w.1, e.permCongr w.2)

lemma transport_connected {X Y : Type} (e : X ≃ Y) {w : Moves X}
    (h : Connected w) : Connected (transportMoves e w) := by
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  induction h x y with
  | refl => exact .refl
  | tail _ h ih =>
    apply ih.tail
    simpa [Step, transportMoves, Equiv.permCongr_def] using h

def transportSym {X Y : Type} (e : X ≃ Y) (w : Moves X) :
    Sym w ≃* Sym (transportMoves e w) where
  toFun g := ⟨e.permCongr g, by
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    simpa [transportMoves, Equiv.permCongr_def] using
      And.intro (congrArg e (g.property x).1) (congrArg e (g.property x).2)⟩
  invFun g := ⟨e.symm.permCongr g, by
    intro x
    have h := g.property (e x)
    exact ⟨by simpa [transportMoves, Equiv.permCongr_def] using congrArg e.symm h.1,
      by simpa [transportMoves, Equiv.permCongr_def] using congrArg e.symm h.2⟩⟩
  left_inv g := by apply Subtype.ext; ext x; simp [Equiv.permCongr_def]
  right_inv g := by apply Subtype.ext; ext x; simp [Equiv.permCongr_def]
  map_mul' g h := by apply Subtype.ext; ext x; simp [Equiv.permCongr_def]

abbrev OrderedPair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

def orient (n : Nat) :
    (Bool × OrderedPair n) ≃ ((Finset.univ : Finset (Fin n)).offDiag : Finset _) where
  toFun p := ⟨if p.1 then (p.2.val.2,p.2.val.1) else p.2.val,
    by rcases p with ⟨b,p⟩; cases b <;>
      simp [Finset.mem_offDiag, p.property.ne, p.property.ne.symm]⟩
  invFun p := if h : p.val.1 < p.val.2 then (false, ⟨p.val,h⟩)
    else (true, ⟨(p.val.2,p.val.1), lt_of_le_of_ne (le_of_not_gt h)
      ((Finset.mem_offDiag.mp p.property).2.2).symm⟩)
  left_inv := by
    rintro ⟨b,p⟩
    cases b <;> simp [p.property, not_lt_of_ge p.property.le]
  right_inv := by
    intro p
    apply Subtype.ext
    dsimp
    split <;> simp

lemma ordered_card (s : Nat) :
    Fintype.card (OrderedPair (2*s)) + s = 2*s*s := by
  have h := Fintype.card_congr (orient (2*s))
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
  have hh : 2*s ≤ 2*s*(2*s) := by
    by_cases hs : s = 0
    · simp [hs]
    · nlinarith
  have h' := Nat.sub_add_cancel hh
  rw [← h] at h'
  nlinarith

abbrev Vector (n : Nat) := Fin n → ZMod 2
abbrev Param (s : Nat) := OrderedPair (2*s) → Vector s

def basis {n : Nat} (i : Fin n) : Vector n := Pi.single i 1

lemma basis_ne {n : Nat} (i : Fin n) : basis i ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [basis] at he

def form {s : Nat} (c : Param s) (x y : Vector (2*s)) : Vector s :=
  fun k => ∑ p : OrderedPair (2*s), c p k * x p.val.1 * y p.val.2

lemma form_zero_left {s : Nat} (c : Param s) (y : Vector (2*s)) :
    form c 0 y = 0 := by ext k; simp [form]

lemma form_zero_right {s : Nat} (c : Param s) (x : Vector (2*s)) :
    form c x 0 = 0 := by ext k; simp [form]

lemma form_add_left {s : Nat} (c : Param s) (x y z : Vector (2*s)) :
    form c (x+y) z = form c x z + form c y z := by
  ext k
  simp [form, mul_add, add_mul, Finset.sum_add_distrib]

lemma form_add_right {s : Nat} (c : Param s) (x y z : Vector (2*s)) :
    form c x (y+z) = form c x y + form c x z := by
  ext k
  simp [form, mul_add, Finset.sum_add_distrib]

lemma form_on {s : Nat} (c : Param s) (p : OrderedPair (2*s)) :
    form c (basis p.val.1) (basis p.val.2) = c p := by
  ext k
  unfold form
  rw [Finset.sum_eq_single p]
  · simp [basis]
  · intro q _ h
    by_cases h₁ : q.val.1 = p.val.1
    · have h₂ : q.val.2 ≠ p.val.2 := fun he => h (Subtype.ext (Prod.ext h₁ he))
      simp [basis, Pi.single_eq_of_ne h₂]
    · simp [basis, Pi.single_eq_of_ne h₁]
  · simp

lemma form_off {s : Nat} (c : Param s) {i j : Fin (2*s)} (h : ¬ i < j) :
    form c (basis i) (basis j) = 0 := by
  ext k
  apply Finset.sum_eq_zero
  intro q _
  by_cases h₁ : q.val.1 = i
  · have h₂ : q.val.2 ≠ j := fun he => h (h₁ ▸ he ▸ q.property)
    simp [basis, Pi.single_eq_of_ne h₂]
  · simp [basis, Pi.single_eq_of_ne h₁]

structure Twisted {s : Nat} (c : Param s) where
  vec : Vector (2*s)
  cen : Vector s

def twistedPair {s : Nat} (c : Param s) : Twisted c ≃ (Vector (2*s) × Vector s) where
  toFun x := (x.vec,x.cen)
  invFun x := ⟨x.1,x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

instance {s : Nat} (c : Param s) : Fintype (Twisted c) :=
  Fintype.ofEquiv _ (twistedPair c).symm

lemma twisted_card {s : Nat} (c : Param s) : Fintype.card (Twisted c) = 2 ^ (3*s) := by
  rw [Fintype.card_congr (twistedPair c)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add]
  congr 1
  omega

set_option maxHeartbeats 800000 in
instance {s : Nat} (c : Param s) : Group (Twisted c) := by
  letI : Mul (Twisted c) := ⟨fun x y => ⟨x.vec+y.vec, x.cen+y.cen+form c x.vec y.vec⟩⟩
  letI : One (Twisted c) := ⟨⟨0,0⟩⟩
  letI : Inv (Twisted c) := ⟨fun x => ⟨-x.vec,-x.cen-form c (-x.vec) x.vec⟩⟩
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · intro x y z
    apply twistedPair c |>.injective
    change ((x.vec+y.vec)+z.vec, (x.cen+y.cen+form c x.vec y.vec)+z.cen+
      form c (x.vec+y.vec) z.vec) =
      (x.vec+(y.vec+z.vec), x.cen+(y.cen+z.cen+form c y.vec z.vec)+
      form c x.vec (y.vec+z.vec))
    simp only [form_add_left, form_add_right]
    apply Prod.ext
    · exact add_assoc _ _ _
    · funext k
      simp only [Pi.add_apply]
      abel
  · intro x
    change (⟨0+x.vec,0+x.cen+form c 0 x.vec⟩ : Twisted c) = x
    cases x
    simp [form_zero_left]
  · intro x
    change (⟨-x.vec+x.vec, -x.cen-form c (-x.vec) x.vec+x.cen+
      form c (-x.vec) x.vec⟩ : Twisted c) = ⟨0,0⟩
    apply (twistedPair c).injective
    apply Prod.ext
    · exact neg_add_cancel _
    · change -x.cen-form c (-x.vec) x.vec+x.cen+form c (-x.vec) x.vec = 0
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
      abel

def centerHom {s : Nat} (c : Param s) : Multiplicative (Vector s) →* Twisted c where
  toFun x := ⟨0,Multiplicative.toAdd x⟩
  map_one' := rfl
  map_mul' x y := by
    change (⟨0, Multiplicative.toAdd x + Multiplicative.toAdd y⟩ : Twisted c) =
      ⟨0+0, Multiplicative.toAdd x + Multiplicative.toAdd y + form c 0 0⟩
    simp [form_zero_left]

def projectHom {s : Nat} (c : Param s) : Twisted c →* Multiplicative (Vector (2*s)) where
  toFun x := Multiplicative.ofAdd x.vec
  map_one' := rfl
  map_mul' _ _ := rfl

def markings {s : Nat} (c : Param s) : Fin (2*s) ⊕ Fin s → Twisted c
  | .inl i => ⟨basis i, 0⟩
  | .inr j => centerHom c (Multiplicative.ofAdd (basis j))

lemma markings_ne {s : Nat} (c : Param s) (i : Fin (2*s) ⊕ Fin s) :
    markings c i ≠ 1 := by
  intro h
  cases i with
  | inl i => exact basis_ne i (congrArg Twisted.vec h)
  | inr i => exact basis_ne i (congrArg Twisted.cen h)

lemma basis_mem {n : Nat} (H : Subgroup (Multiplicative (Vector n)))
    (h : ∀ i, Multiplicative.ofAdd (basis i) ∈ H) (x : Vector n) :
    Multiplicative.ofAdd x ∈ H := by
  change x ∈ H.toAddSubgroup'
  have he : (∑ i : Fin n, Pi.single i (x i)) = x := Finset.univ_sum_single x
  rw [← he]
  apply AddSubgroup.sum_mem
  intro i _
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bit (x i) with hz | ho
  · simp [hz]
  · rw [ho]
    exact h i

lemma markings_span {s : Nat} (c : Param s) :
    Subgroup.closure (Set.range (markings c)) = ⊤ := by
  let H := Subgroup.closure (Set.range (markings c))
  have hmem (i) : markings c i ∈ H := Subgroup.subset_closure ⟨i,rfl⟩
  have hcenter (z : Vector s) : centerHom c (Multiplicative.ofAdd z) ∈ H :=
    basis_mem (H.comap (centerHom c)) (fun i => hmem (.inr i)) z
  apply top_unique
  intro x _
  have hproj : projectHom c x ∈ H.map (projectHom c) :=
    basis_mem (H.map (projectHom c)) (fun i => ⟨markings c (.inl i),hmem _,rfl⟩) x.vec
  obtain ⟨y,hy,he⟩ := hproj
  have he' : y.vec = x.vec := he
  have h : y * centerHom c (Multiplicative.ofAdd (x.cen-y.cen)) = x := by
    apply (twistedPair c).injective
    change (y.vec+0,y.cen+(x.cen-y.cen)+form c y.vec 0) = (x.vec,x.cen)
    simp only [form_zero_right, add_zero, he']
    apply Prod.ext
    · rfl
    · funext j
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
  rw [← h]
  exact H.mul_mem hy (hcenter _)

lemma swap_markings {s : Nat} (c : Param s) (p : OrderedPair (2*s)) :
    markings c (.inl p.val.1) * markings c (.inl p.val.2) =
    markings c (.inl p.val.2) * markings c (.inl p.val.1) *
      centerHom c (Multiplicative.ofAdd (c p)) := by
  apply (twistedPair c).injective
  change (basis p.val.1 + basis p.val.2, 0+0+form c (basis p.val.1) (basis p.val.2)) =
    ((basis p.val.2 + basis p.val.1)+0,
      (0+0+form c (basis p.val.2) (basis p.val.1)) + c p +
      form c (basis p.val.2 + basis p.val.1) 0)
  simp [form_on c p, form_off c (not_lt_of_ge p.property.le), form_zero_right, add_comm]

lemma marked_unique {s : Nat} {c d : Param s} (f : Twisted c ≃* Twisted d)
    (hf : ∀ i, f (markings c i) = markings d i) : c = d := by
  have hc : f.toMonoidHom.comp (centerHom c) = centerHom d := by
    ext x
    let H := (f.toMonoidHom.comp (centerHom c)).eqLocus (centerHom d)
    exact basis_mem H (fun i => hf (.inr i)) (Multiplicative.toAdd x)
  funext p
  have hm := congrArg f (swap_markings c p)
  have hz : f (centerHom c (Multiplicative.ofAdd (c p))) =
      centerHom d (Multiplicative.ofAdd (c p)) :=
    DFunLike.congr_fun hc _
  simp only [map_mul, hf, hz] at hm
  rw [swap_markings d p] at hm
  exact congrArg Twisted.cen (mul_left_cancel hm).symm

noncomputable def pieces (X : Type) [Fintype X] : Finset (Moves X) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter Connected

noncomputable def answers {X : Type} [Fintype X] (w : Moves X) : Finset (Moves X) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (pieces X).filter (Accept w)

noncomputable def rows (X : Type) [Fintype X] : Finset (Finset (Moves X)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (pieces X).image answers

lemma mem_pieces {X : Type} [Fintype X] {w : Moves X} :
    w ∈ pieces X ↔ Connected w := by
  simp [pieces]

lemma mem_answers {X : Type} [Fintype X] {w z : Moves X} :
    z ∈ answers w ↔ Connected z ∧ Accept w z := by
  simp [answers, mem_pieces]

lemma matching_answers {X : Type} [Fintype X] {w z : Moves X}
    (hw : Connected w) (hz : Connected z) (e : Sym w ≃* Sym z) :
    answers w = answers z := by
  ext v
  simp only [mem_answers, accept_congr hw hz e v]

lemma self_test {X : Type} [Fintype X] {w z : Moves X} (hz : Connected z)
    (h : answers w = answers z) (hc : Nat.card (Sym w) = Nat.card (Sym z)) :
    Nonempty (Sym w ≃* Sym z) := by
  have hm : z ∈ answers w := h.symm ▸ (mem_answers.mpr ⟨hz, accept_refl z⟩)
  obtain ⟨e⟩ := accept_iso (mem_answers.mp hm).2 hc
  exact ⟨e.symm⟩

lemma succ_le_exp (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

lemma upper_bound (t : Nat) : (rows (Fin (2^t))).card ≤ 2^((t+1)^3) := by
  classical
  let X := Fin (2^t)
  letI : DecidableEq (Finset (Moves X)) := fun a b => Classical.propDecidable (a = b)
  let C := Σ n : Fin (t+1), Code n.val
  have hex (r : rows X) : ∃ w ∈ pieces X, answers w = r.val := Finset.mem_image.mp r.property
  let w (r : rows X) : Moves X := Classical.choose (hex r)
  have hw (r : rows X) : Connected (w r) :=
    mem_pieces.mp (Classical.choose_spec (hex r)).1
  have hr (r : rows X) : answers (w r) = r.val := (Classical.choose_spec (hex r)).2
  have hc (r : rows X) : ∃ n : Fin (t+1), Nat.card (Sym (w r)) = 2^n.val := by
    have hd := card_sym_dvd (hw r)
    change Nat.card (Sym (w r)) ∣ Nat.card (Fin (2^t)) at hd
    rw [Nat.card_fin] at hd
    obtain ⟨n,hn,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨⟨n,by omega⟩,he⟩
  let n (r : rows X) : Fin (t+1) := Classical.choose (hc r)
  have ht (r : rows X) : ∃ (c : Code (n r).val) (e : Bits (n r).val ≃ Sym (w r)),
      ∀ u v, e (decode (n r).val c u v) = e u * e v := by
    obtain ⟨c,_,e,_,he⟩ := encodable_group _ _ (Classical.choose_spec (hc r))
    exact ⟨c,e,he⟩
  let f (r : rows X) : C := ⟨n r,Classical.choose (ht r)⟩
  have hdata (r : rows X) :
      ∃ e : Bits (f r).1.val ≃ Sym (w r),
        ∀ u v, e (decode (f r).1.val (f r).2 u v) = e u * e v :=
    Classical.choose_spec (ht r)
  have hi : Function.Injective f := by
    intro r q h
    obtain ⟨e,he⟩ := hdata r
    obtain ⟨g,hg⟩ := hdata q
    have hq : ∃ g : Bits (f r).1.val ≃ Sym (w q),
        ∀ u v, g (decode (f r).1.val (f r).2 u v) = g u * g v :=
      h.symm ▸ ⟨g,hg⟩
    obtain ⟨g,hg⟩ := hq
    apply Subtype.ext
    rw [← hr r, ← hr q]
    exact matching_answers (hw r) (hw q) (same_code (f r).2 e g he hg)
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at h
  refine h.trans ?_
  change Fintype.card C ≤ _
  rw [Fintype.card_sigma]
  calc
    (∑ i : Fin (t+1), Fintype.card (Code i.val)) ≤
        ∑ _i : Fin (t+1), 2 ^ (t^3) := by
      apply Finset.sum_le_sum
      intro i _
      exact (code_card i.val).trans (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_left (by omega) _))
    _ = (t+1) * 2^(t^3) := by simp
    _ ≤ 2^t * 2^(t^3) := Nat.mul_le_mul_right _ (succ_le_exp t)
    _ ≤ 2^((t+1)^3) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma sheets_enough (s : Nat) (h : 4 ≤ s) : 3*s < 2^s := by
  induction s, h using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; omega

lemma realize {s t : Nat} (hs : 10 ≤ s) (ht : 4*s ≤ t) (c : Param s) :
    ∃ w : Moves (Fin (2^t)), Connected w ∧ Nonempty (Twisted c ≃* Sym w) := by
  let k := 3*s
  let m := 2^(t-3*s)-1
  have hm : m+1 = 2^(t-3*s) := by
    have hp : 0 < 2^(t-3*s) := pow_pos (by decide) _
    omega
  have hk : k < m+1 := by
    rw [hm]
    exact (sheets_enough s (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let lab : (Fin (2*s) ⊕ Fin s) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [k]; omega)
  let a : Fin k → Twisted c := markings c ∘ lab.symm
  have ha : Subgroup.closure (Set.range a) = ⊤ := by
    have he : Set.range a = Set.range (markings c) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨lab.symm i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨lab i,by simp [a]⟩
    rw [he, markings_span]
  let w := sheetMoves (m := m+1) a
  let e : (Twisted c × Fin (m+1)) ≃ Fin (2^t) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, twisted_card, Fintype.card_fin, hm, ← pow_add]
      congr 1
      omega)
  refine ⟨transportMoves e w, transport_connected e (sheet_connected a hk.le ha), ⟨?_⟩⟩
  exact (sheetSym a (by dsimp [k]; omega) hk (fun i => markings_ne c (lab.symm i)) ha).trans
    (transportSym e w)

lemma lower_bound (t : Nat) (ht : 40 ≤ t) : 2 ^ ((t/4)^3) ≤ (rows (Fin (2^t))).card := by
  classical
  letI : DecidableEq (Finset (Moves (Fin (2^t)))) := fun a b => Classical.propDecidable (a = b)
  let s := t/4
  have hs : 10 ≤ s := by dsimp [s]; omega
  have hs' : 4*s ≤ t := by dsimp [s]; omega
  let w (c : Param s) := Classical.choose (realize hs hs' c)
  have hw (c : Param s) : Connected (w c) := (Classical.choose_spec (realize hs hs' c)).1
  let e (c : Param s) : Twisted c ≃* Sym (w c) :=
    Classical.choice (Classical.choose_spec (realize hs hs' c)).2
  let f (c : Param s) := answers (w c)
  let A := (Finset.univ : Finset (Param s)).image f
  have hsub : A ⊆ rows (Fin (2^t)) := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨w c,mem_pieces.mpr (hw c),rfl⟩
  have hiso {c d : Param s} (h : f c = f d) : Nonempty (Twisted c ≃* Twisted d) := by
    have hc : Nat.card (Sym (w c)) = Nat.card (Sym (w d)) := by
      rw [← Nat.card_congr (e c).toEquiv, ← Nat.card_congr (e d).toEquiv]
      simp only [Nat.card_eq_fintype_card, twisted_card]
    obtain ⟨b⟩ := self_test (hw d) h hc
    exact ⟨(e c).trans (b.trans (e d).symm)⟩
  have fiber (r : Finset (Moves (Fin (2^t)))) (hr : r ∈ A) :
      ((Finset.univ : Finset (Param s)).filter (fun c => f c = r)).card ≤ 2^(9*s^2) := by
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hr
    let B := (Finset.univ : Finset (Param s)).filter (fun c => f c = r)
    let g (c : B) : Twisted c.val ≃* Twisted d :=
      Classical.choice (hiso ((Finset.mem_filter.mp c.property).2.trans hd.symm))
    let mark (c : B) (i : Fin (2*s) ⊕ Fin s) : Twisted d := g c (markings c.val i)
    have hi : Function.Injective mark := by
      intro c b he
      apply Subtype.ext
      apply marked_unique ((g c).trans (g b).symm)
      intro i
      change (g b).symm (g c (markings c.val i)) = markings b.val i
      rw [show g c (markings c.val i) = g b (markings b.val i) from congrFun he i]
      exact (g b).symm_apply_apply _
    have h := Fintype.card_le_of_injective mark hi
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, twisted_card, ← pow_mul] at h
    have he : 3*s*(2*s+s) = 9*s^2 := by ring
    simpa only [he] using h
  have hcount := Finset.card_eq_sum_card_image f (Finset.univ : Finset (Param s))
  have hbound : Fintype.card (Param s) ≤ A.card * 2^(9*s^2) := by
    rw [← Finset.card_univ, hcount]
    calc
      _ ≤ ∑ _r ∈ A, 2^(9*s^2) := Finset.sum_le_sum fiber
      _ = _ := by simp
  have hp : Fintype.card (Param s) = 2 ^ (Fintype.card (OrderedPair (2*s))*s) := by
    simp [Fintype.card_fun, ZMod.card, ← pow_mul, Nat.mul_comm]
  have he : s^3+9*s^2 ≤ Fintype.card (OrderedPair (2*s))*s := by
    have hmul := Nat.mul_le_mul_right (s*s) hs
    have hmul' : 10*s^2 ≤ s^3 := by convert hmul using 1 <;> ring
    have hh : Fintype.card (OrderedPair (2*s))*s + s^2 = 2*s^3 := by
      calc
        _ = (Fintype.card (OrderedPair (2*s))+s)*s := by ring
        _ = (2*s*s)*s := congrArg (fun n : Nat => n*s) (ordered_card s)
        _ = _ := by ring
    have hh' : s^3+9*s^2+s^2 ≤ Fintype.card (OrderedPair (2*s))*s+s^2 := by
      calc
        _ = s^3+10*s^2 := by ring
        _ ≤ s^3+s^3 := Nat.add_le_add_left hmul' _
        _ = _ := by rw [hh]; ring
    exact Nat.le_of_add_le_add_right hh'
  have hfinal : 2^(s^3)*2^(9*s^2) ≤ (rows (Fin (2^t))).card * 2^(9*s^2) := by
    rw [← pow_add]
    rw [hp] at hbound
    exact (Nat.pow_le_pow_right (by decide) he).trans (hbound.trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)))
  exact Nat.le_of_mul_le_mul_right hfinal (pow_pos (by decide) _)

end PEqualNP.Outside.L_lib_2501

open PEqualNP.Outside.L_lib_2501 in

theorem PEqualNP.Outside.L_lib_2501 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t : Nat, 40 ≤ t →
  let S := Fin (2 ^ t)
  let P := Equiv.Perm S × Equiv.Perm S
  let pieces := Finset.univ.filter (fun w : P => ∀ x y, Relation.ReflTransGen
    (fun v z => w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v) x y)
  let sym := fun w : P => Finset.univ.filter (fun g : Equiv.Perm S =>
    ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x))
  let answers := fun w : P => pieces.filter (fun z =>
    ∃ f : Equiv.Perm S, ∀ b ∈ sym z, ∃ leftPerm ∈ sym w, ∀ x, b (f x) = f (leftPerm x))
  let R := (pieces.image answers).card
  2 ^ ((t / 4) ^ 3) ≤ R ∧ R ≤ 2 ^ ((t + 1) ^ 3) := by
  intro t ht
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let X := Fin (2^t)
  have he (w : Moves X) : (Finset.univ.filter (fun z : Moves X =>
      ∀ x y, Relation.ReflTransGen (fun v q => z.1 v = q ∨ z.1 q = v ∨
        z.2 v = q ∨ z.2 q = v) x y)).filter (fun z =>
      ∃ f : Equiv.Perm X, ∀ b ∈ Finset.univ.filter (fun g : Equiv.Perm X =>
        ∀ x, g (z.1 x) = z.1 (g x) ∧ g (z.2 x) = z.2 (g x)),
      ∃ a ∈ Finset.univ.filter (fun g : Equiv.Perm X =>
        ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x)),
      ∀ x, b (f x) = f (a x)) = answers w := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_answers]
    change Connected z ∧ _ ↔ Connected z ∧ Accept w z
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨f,h⟩
      refine ⟨f,fun b => ?_⟩
      obtain ⟨a,ha,he⟩ := h b b.property
      exact ⟨⟨a,ha⟩,he⟩
    · rintro ⟨f,h⟩
      refine ⟨f,fun b hb => ?_⟩
      obtain ⟨a,ha⟩ := h ⟨b,hb⟩
      exact ⟨a,a.property,ha⟩
  have hf := funext he
  dsimp only
  rw [hf]
  exact ⟨lower_bound t ht, upper_bound t⟩
