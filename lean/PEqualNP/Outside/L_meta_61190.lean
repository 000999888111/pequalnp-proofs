import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61190

theorem med_clamp {α : Type*} [LinearOrder α] (p q r : α) (h1 : p ≤ r) (h2 : r ≤ q) :
    max (min p q) (min (max p q) r) = r := by
  rw [min_eq_left (le_trans h1 h2), max_eq_right (le_trans h1 h2), min_eq_right h2,
    max_eq_right h1]

theorem med_left {α : Type*} [LinearOrder α] (p q : α) :
    max (min p q) (min (max p q) p) = p := by
  rw [min_eq_right (le_max_left p q), max_eq_right (min_le_left p q)]

theorem med_mid {α : Type*} [LinearOrder α] (p q : α) :
    max (min q p) (min (max q p) p) = p := by
  rw [min_eq_right (le_max_right q p), max_eq_right (min_le_right q p)]

section Main

variable {n c k : Nat} {d : Fin c → Nat}
  (s : Fin n → ((j : Fin c) → Fin (d j))) (g : Fin n → Fin k → Bool)

def SM (a b e : (j : Fin c) → Fin (d j)) : (j : Fin c) → Fin (d j) :=
  fun j => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))

def WM (x y z : Fin k → Bool) : Fin k → Bool :=
  fun i => (x i && y i) || (x i && z i) || (y i && z i)

def Stable (R : ((j : Fin c) → Fin (d j)) → (Fin k → Bool) → Prop) : Prop :=
  ∀ a b e x y z, R a x → R b y → R e z → R (SM a b e) (WM x y z)

def Box (i : Fin k) (v : Bool) (t : (j : Fin c) → Fin (d j)) : Prop :=
  (∃ a, g a i = v) ∧ ∀ j, ∃ a b, g a i = v ∧ g b i = v ∧ s a j ≤ t j ∧ t j ≤ s b j

def Can (t : (j : Fin c) → Fin (d j)) (y : Fin k → Bool) : Prop := ∀ i, Box s g i (y i) t

theorem box_pair (i : Fin k) (v : Bool) (t1 t2 m : (j : Fin c) → Fin (d j))
    (hlo : ∀ j w, w ≤ t1 j → w ≤ t2 j → w ≤ m j)
    (hhi : ∀ j w, t1 j ≤ w → t2 j ≤ w → m j ≤ w)
    (h1 : Box s g i v t1) (h2 : Box s g i v t2) : Box s g i v m := by
  refine ⟨h1.1, fun j => ?_⟩
  obtain ⟨l1, u1, hl1, hu1, hl1j, hu1j⟩ := h1.2 j
  obtain ⟨l2, u2, hl2, hu2, hl2j, hu2j⟩ := h2.2 j
  rcases le_total (s l1 j) (s l2 j) with hl | hl <;>
    rcases le_total (s u1 j) (s u2 j) with hu | hu
  · exact ⟨l1, u2, hl1, hu2, hlo j _ hl1j (le_trans hl hl2j), hhi j _ (le_trans hu1j hu) hu2j⟩
  · exact ⟨l1, u1, hl1, hu1, hlo j _ hl1j (le_trans hl hl2j), hhi j _ hu1j (le_trans hu2j hu)⟩
  · exact ⟨l2, u2, hl2, hu2, hlo j _ (le_trans hl hl1j) hl2j, hhi j _ (le_trans hu1j hu) hu2j⟩
  · exact ⟨l2, u1, hl2, hu1, hlo j _ (le_trans hl hl1j) hl2j, hhi j _ hu1j (le_trans hu2j hu)⟩

theorem can_stable : Stable (d := d) (Can s g) := by
  intro a b e x y z ha hb he i
  have hx := ha i
  have hy := hb i
  have hz := he i
  show Box s g i (WM x y z i) (SM a b e)
  have pab : ∀ v, Box s g i v a → Box s g i v b → Box s g i v (SM a b e) :=
    fun v => box_pair s g i v a b _
      (fun j w h1 h2 => le_max_of_le_left (le_min h1 h2))
      (fun j w h1 h2 => max_le (min_le_of_left_le h1) (min_le_of_left_le (max_le h1 h2)))
  have pae : ∀ v, Box s g i v a → Box s g i v e → Box s g i v (SM a b e) :=
    fun v => box_pair s g i v a e _
      (fun j w h1 h2 => le_max_of_le_right (le_min (le_max_of_le_left h1) h2))
      (fun j w h1 h2 => max_le (min_le_of_left_le h1) (min_le_of_right_le h2))
  have pbe : ∀ v, Box s g i v b → Box s g i v e → Box s g i v (SM a b e) :=
    fun v => box_pair s g i v b e _
      (fun j w h1 h2 => le_max_of_le_right (le_min (le_max_of_le_right h1) h2))
      (fun j w h1 h2 => max_le (min_le_of_right_le h1) (min_le_of_right_le h2))
  unfold WM
  revert hx hy hz
  generalize x i = p
  generalize y i = q
  generalize z i = r
  cases p <;> cases q <;> cases r <;> intro hx hy hz
  all_goals first
    | exact pab _ hx hy
    | exact pae _ hx hz
    | exact pbe _ hy hz

theorem can_self (a : Fin n) : Can s g (s a) (g a) :=
  fun i => ⟨⟨a, rfl⟩, fun j => ⟨a, a, rfl, rfl, le_refl _, le_refl _⟩⟩

theorem force (R : ((j : Fin c) → Fin (d j)) → (Fin k → Bool) → Prop) (hR : Stable R)
    (hall : ∀ u, R (s u) (g u)) (a : Fin n) (i : Fin k) (v : Bool)
    (hb : Box s g i v (s a)) : ∃ y, R (s a) y ∧ y i = v := by
  obtain ⟨⟨a0, ha0⟩, hj⟩ := hb
  have claim : ∀ J : Finset (Fin c), ∃ t y, R t y ∧ y i = v ∧ ∀ j ∈ J, t j = s a j := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨s a0, g a0, hall a0, ha0, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j0 J _ ih =>
      obtain ⟨t1, y1, h1, hy1, hJ⟩ := ih
      obtain ⟨p, q, hp, hq, hpj, hqj⟩ := hj j0
      have h2 := hR _ _ _ _ _ _ (hall p) (hall q) (hall a)
      have h3 := hR _ _ _ _ _ _ h1 h2 (hall a)
      refine ⟨_, _, h3, ?_, ?_⟩
      · show WM y1 (WM (g p) (g q) (g a)) (g a) i = v
        simp only [WM]
        rw [hy1, hp, hq]
        cases v <;> cases g a i <;> rfl
      · intro j hj
        show max (min (t1 j) (SM (s p) (s q) (s a) j))
          (min (max (t1 j) (SM (s p) (s q) (s a) j)) (s a j)) = s a j
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · have e : SM (s p) (s q) (s a) j = s a j := med_clamp _ _ _ hpj hqj
          rw [e]
          exact med_mid _ _
        · rw [hJ j hj]
          exact med_left _ _
  obtain ⟨t, y, h, hy, ht⟩ := claim Finset.univ
  have e : t = s a := funext fun j => ht j (Finset.mem_univ j)
  subst e
  exact ⟨y, h, hy⟩

theorem part3 (a : Fin n) (i : Fin k) (v : Bool) :
    Box s g i v (s a) ↔ ∀ R : ((j : Fin c) → Fin (d j)) → (Fin k → Bool) → Prop,
      Stable R → (∀ u, R (s u) (g u)) → ∃ y, R (s a) y ∧ y i = v := by
  constructor
  · intro hb R hR hall
    exact force s g R hR hall a i v hb
  · intro h
    obtain ⟨y, hy, hyi⟩ := h _ (can_stable s g) (can_self s g)
    rw [← hyi]
    exact hy i

theorem part4 :
    (∃ R : ((j : Fin c) → Fin (d j)) → (Fin k → Bool) → Prop,
      Stable R ∧ ∀ a y, R (s a) y ↔ y = g a) ↔
      ∀ a i, ¬ Box s g i (!(g a i)) (s a) := by
  constructor
  · rintro ⟨R, hR, hiff⟩ a i hb
    obtain ⟨y, hy, hyi⟩ := force s g R hR (fun u => (hiff u (g u)).2 rfl) a i _ hb
    have e := (hiff a y).1 hy
    subst e
    revert hyi
    generalize g a i = b
    cases b <;> intro h <;> exact Bool.noConfusion h
  · intro h
    refine ⟨Can s g, can_stable s g, fun a y => ⟨fun hy => funext fun i => ?_, fun hy => ?_⟩⟩
    · have hb := hy i
      have hn := h a i
      revert hb hn
      generalize y i = p
      generalize g a i = q
      cases p <;> cases q <;> intro hb hn <;> first | rfl | exact absurd hb hn
    · subst hy
      exact can_self s g a

end Main

end PEqualNP.Outside.L_meta_61190

theorem PEqualNP.Outside.L_meta_61190 : (∀ n c k : Nat, let N := Fin n
  let C := Fin c
  let I := Fin k
  ∀ d : C → Nat, let S := (j : C) → Fin (d j)
  let W := I → Bool
  let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
  let wm := fun (x y z : W) i => (x i && y i) || (x i && z i) || (y i && z i)
  let stable := fun (R : S → W → Prop) => ∀ a b e x y z,
    R a x → R b y → R e z → R (sm a b e) (wm x y z)
  ∀ (s : N → S) (g : N → W),
    let box := fun (i : I) (v : Bool) (t : S) =>
      (∃ a, g a i = v) ∧ ∀ j, ∃ a b, g a i = v ∧ g b i = v ∧ s a j ≤ t j ∧ t j ≤ s b j
    let canonical := fun (t : S) (y : W) => ∀ i, box i (y i) t
    stable canonical ∧ (∀ a, canonical (s a) (g a)) ∧
    (∀ a i v, box i v (s a) ↔ ∀ R, stable R → (∀ u, R (s u) (g u)) →
      ∃ y, R (s a) y ∧ y i = v) ∧
    ((∃ R, stable R ∧ ∀ a y, R (s a) y ↔ y = g a) ↔
      ∀ a i, ¬ box i (!(g a i)) (s a))) := by
  intro n c k N C I d S W sm wm stable s g box canonical
  exact ⟨PEqualNP.Outside.L_meta_61190.can_stable s g, PEqualNP.Outside.L_meta_61190.can_self s g,
    PEqualNP.Outside.L_meta_61190.part3 s g, PEqualNP.Outside.L_meta_61190.part4 s g⟩
