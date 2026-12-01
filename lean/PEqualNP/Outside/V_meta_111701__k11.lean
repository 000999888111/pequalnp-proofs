import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111701__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xffffffffff00ff00f000f00000000000ffffffffff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xffffffffffff0000f0f0000000000000ffffffffffff0000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x8888880088000000888888008800000088888800880000008888880088000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffff00ffffff008800000088000000ffffff00ffffff008800000088000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffffff00f0f0f00000000000ffffffffffffff00f0f0f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffff00ff008800880000000000ffffffffff00ff008800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffffff00008888000000000000ffffffffffff00008888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf8f8f80088000000f8f8f80088000000f8f8f80088000000f8f8f80088000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffff00ff00f800f80000000000ffffffffff00ff00f800f80000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffff008888880088000000ffffffffffffff008888880088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffff0000f8f8000000000000ffffffffffff0000f8f8000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffff00f8f8f80088000000ffffffffffffff00f8f8f80088000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 72), (64, 96), (68, 76), (68, 100)]
def r1sG : List Nat := [8, 12, 12, 32, 36, 36, 40, 40, 64, 64, 68, 68]
def r2sG : List Nat := [72, 44, 76, 96, 44, 100, 44, 104, 72, 96, 76, 100]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818937184328, 74921613740128]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

def isoMv_116 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_116 : Lower dom_116 roots_116 goal_116 5 :=
  lower_iso isoMv_116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

namespace S_59
def pairsG : List (Nat × Nat) := [(11, 27), (11, 43), (19, 27), (19, 51), (25, 27), (26, 27), (35, 43), (35, 51), (41, 43), (42, 43), (49, 51), (50, 51), (57, 59), (58, 59)]
def r1sG : List Nat := [11, 11, 19, 19, 25, 26, 35, 35, 41, 42, 49, 50, 57, 58]
def r2sG : List Nat := [27, 43, 27, 51, 27, 27, 43, 51, 43, 43, 51, 51, 59, 59]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [20938556123931]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeddca6c6
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0ca0a0a0a0a0a0a0af0f0f0f00000000f0f00000f0f0000f000f000f000f00808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xabbd5dfff03c3ccccc0cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff2bcbdcddffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 75), (16, 80), (17, 81), (18, 82), (19, 27), (19, 83), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 16, 17, 18, 19, 19, 24, 25, 25, 26, 26, 64, 64, 65, 65, 66, 66, 67, 67]
def r2sG : List Nat := [72, 73, 74, 27, 75, 80, 81, 82, 27, 83, 88, 27, 89, 27, 90, 72, 80, 73, 81, 74, 82, 75, 83]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73714844258376, 73749069776976]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9658948
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0000000000000f0f0000f000f00000000000f000f0080808080000000008080808f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 36, 44)] (by decide +kernel) (by decide +kernel) low_116

def isoMv_107 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_iso isoMv_107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91

def isoMv_115 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 27), (11, 43), (12, 44), (13, 45), (14, 46), (15, 31), (15, 47), (19, 27), (19, 51), (20, 52), (21, 53), (22, 54), (23, 31), (23, 55), (25, 27), (26, 27), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (41, 43), (41, 45), (42, 43), (42, 46), (48, 52), (49, 51), (49, 53), (50, 51), (50, 54), (56, 60), (57, 59), (57, 61), (58, 59), (58, 62)]
def r1sG : List Nat := [11, 11, 12, 13, 14, 15, 15, 19, 19, 20, 21, 22, 23, 23, 25, 26, 28, 29, 29, 30, 30, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 48, 49, 49, 50, 50, 56, 57, 57, 58, 58]
def r2sG : List Nat := [27, 43, 44, 45, 46, 31, 47, 27, 51, 52, 53, 54, 31, 55, 27, 27, 60, 31, 61, 31, 62, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 43, 45, 43, 46, 52, 51, 53, 51, 54, 60, 59, 61, 59, 62]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [42945765913644, 62737075612715, 42979991170100, 25353849678875, 62771435353139, 41910680099628]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4199c332
  | 5, 0 => 0xaa1cad714297db553329e4a604c03267
  | 6, 0 => 0xee12c54dbe1564d1b03b1c5f69742fbe3e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf8f8f8f8f8f8f8f8ffffffff00000000f0f0f0f0f0f0f0f00000ffff0000ffffffff0000ffff0000ff00ff00ff00ff00f8f8f8f8000000008888888888888888
  | 0, 1 => 0xaaaaaaaaaaaaaaaacccccccccccccccc5555555555555555777777777777777700000000ffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x632595325085632705625045
  | 6, 0, 0 => 0x325bc860632505625bc466325b066325ba6
  | 7, 0, 0 => 0x6325bc6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffcfffffffffe000000001fe7cf9f000fffe0007fffc0007ffe03e0f801fc07f0001ff800000000606031e3
  | 0, 1 => 0xc63666675ebc631e1e2e7cf39c99998a14fffe7e7f3870000001fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffff52f5ead6bfe7cf9f000faaa0005effc1557ffe87e0faabfd0ffffffffd4bd794a5606af1e3
  | 0, 1 => 0x1ce7666ef5ebd6b5e1ebe7ce31899910a14ad6a7e543870000000ad0a1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xea4e6a7228bf9ca7
  | 6, 0 => 0xd43a869f95c9546a69904ec9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 42, 43), (0xcccc0000cccc0000cccc0000cccc, 41, 43)] (by decide +kernel) (by decide +kernel) low_108

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 43), (11, 75), (16, 80), (17, 81), (18, 82), (19, 27), (19, 51), (19, 83), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (32, 96), (33, 97), (34, 98), (35, 43), (35, 51), (35, 99), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 11, 16, 17, 18, 19, 19, 19, 24, 25, 25, 26, 26, 32, 33, 34, 35, 35, 35, 40, 41, 41, 42, 42, 48, 49, 49, 50, 50, 56, 57, 57, 58, 58, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67]
def r2sG : List Nat := [72, 73, 74, 27, 43, 75, 80, 81, 82, 27, 51, 83, 88, 27, 89, 27, 90, 96, 97, 98, 43, 51, 99, 104, 43, 105, 43, 106, 112, 51, 113, 51, 114, 120, 59, 121, 59, 122, 72, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [73817790302304, 20938556123931, 73916573501520, 73912414326880, 73714844258376, 73912279582817, 38530473728811, 38564698725171, 73749069776976]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 18
  | 6 => 40
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7a77b9431717dddb
  | 5, 0 => 0xef4ebb2dd7c05a15a92f6a3067a16c4f62fa5b6a5bf089b75bcb38c25af7bed459c770665632fc914e030321440537be3f966e9f3cfea45837d7573f24b537190d6f140b031ef3d7
  | 6, 0 => 0xfb5c8ea6eeb2e12bd7c05a15b8803b1eb37edee2a49ebce09662dc618519e59a84574ada78b7af8e6fdde88f6629a672634c0895530637b9435caf9d4045ac4d3ef06d8d3cf7e42b37abcd053623bdfa33d004ec31d1d4e531b494ef2f304ed22c25f2972a34c50b2a272995297a107f21b5bff22117cd65203167f8202033551bab1f501af4975a16f854161287896911341ce706d6224f04b8983a012ff42d
  | 7, 0 => 0xd717d1f48dcd670d8519e59a60d528e860128e28530637b94b992bdd41e4e9c03f074be3202033550d8d18330d6fd83d05e26ce304401c8f
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f000f0f0f000f0f0f000f0f0f008080808080808080808080808080808f0f00000f0f00000f0f00000f0f0000f0f0f0f000000000808080800000000f000f000f000f000800080008000800f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f00000f0f00000808000008080000f0f0f0f0f0f0f0f0707070707070707c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000a0a0a0a00000000f0f00000f0f00000a0a00000a0a0000f0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f008080800080808000808080008080800
  | 0, 2 => 0xc0c0c0c0c0c0c0c0808080808080808f0f0f0f0f0f0f0f0808080808080808a0a0a0a0a0a0a0a080808080808080800f000f000f000f000f000f000f000fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000f0f0f0f0f0f0f0f70707070707070707070707070707070000f0f00000f0f00000f0f00000f0f
  | 0, 3 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf000f000f000f000c000c000c000c00a0a0a0a0a0a00000a0a0a0a0a0a000030303030303030303030303030303030000000000000000707070707070707303030303030303070707070707070700000000f0f0f0f000000000f0f0f0ff000f000f000f000a000a000a000a00
  | 0, 4 => 0x505050505050505f0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a40404040404040404040404040404045050505050505050505050505050505a0a0a0a080808080a0a0a0a08080808d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d
  | 0, 5 => 0xf0f0f0f0f0f0f0f0505050505050505f080f080f080f080f080f080f080f08e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c614401400c20404
  | 5, 0, 0 => 0xa2563c05012289110500a0c96805003114640500a0d85c0500a256400500a0d550051c614d4c06012283251500a251400500a2443c0500a24b100500a0c9380500934c2c051c60c9100600a0c92005
  | 5, 0, 1 => 0xa0c96c0500a0c94405
  | 6, 0, 0 => 0xa24d110018028324d5c0600a0e4244018028324d580600a0c9363018028325f88061ca14935301c0283253700600a0c9584018028324d840600a0c9813018028324d440600a0df793018028324d740600a0c911101802834dc5006
  | 6, 0, 1 => 0xa0c9a04018000a0c9540500a0c9122018000a0c4500500a0c97c401802832531006012289353418028324d9c0600a24d95001802832627006003353519018048a0c9344600a0c982201802850c9100600a0e624401802832655c06
  | 6, 0, 2 => 0x48a0c9114000a0c95805000283251014028324da80600a0c93550180283a491006012283253718000a0c91005
  | 7, 0, 0 => 0x1228324d4d8a0c93531007000283244014028324d4c0628326835301c0283253100628324d4e201c0283353500628325f35301c028325370062850c935301ca0e624d4c0728390935301c028325f4c06
  | 8, 0, 0 => 0x28324d4c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00003ffffff03f000fffe07ffff800000700e38000ffc007ff0000000070000000000000000e3ffc000000000
  | 0, 1 => 0x3803ffffff8ff1c7fc0c631e63cf0000c63740000000318001ba00003ffffe0000000f83e07c0fc000000000e38
  | 0, 2 => 0xfc00001c038e3ffc000700e38e380001c038e3ffc1f07e0fc0e38318dd1bae8003fffffffff1fffffe3fc71fffc00ffe003f
  | 0, 3 => 0xfffc631e63cf000300c01803c000318dd1ba000fce738670c3000fffe3fc71c0fffff8ff1c7fff000007fffc000c0300603a
  | 0, 4 => 0xce722e4517fffe0f81f03ffff318dd1baeb8e3e6ff5febf1c0c63026041071f39c8b9145e00318dd038e3f1f39cfb9f7d
  | 0, 5 => 0x3fff39c8b9145e00f83fc7f8fffe3def7defbe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb6ffffffff62db7ffffff63f6dbfffec7ffff8014a570ae38492ffc087ff22493ffffe0410249f83e47c8ffffeb5acf59e7
  | 0, 1 => 0x492ffc087ff23ffeb5acf59e7fc0d6b5e6bcf2493ffffe0410492ffc087ff22493ffffe0410249f83e47c8fd8014a530ae38
  | 0, 2 => 0xfc0d6b5e6bcf3ffffffffffffe38739dd3baeb6d81f06e0dc0e38739dd3bae80014a530a6181ffad6a3d471edb400fde0037
  | 0, 3 => 0xffffffffffffc927e0f91f23fc30739dd3ba600fca528650c300000000000000fca528650c36db000007efbc927e0f91f23f
  | 0, 4 => 0x3ffff5fdffbfffffffffffffff9e7eeff5febf1c0842024041071e3188b1145e20739dd2b8e3f1f7bdfbbf7d
  | 0, 5 => 0x3ffeb5acf59e7e49fabfc7f8fffe3def7defbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 13
  | 6 => 20
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb5c8ea6eeb2e12b8519e59a7bc5fc9478b7af8e6629a67265b03ec364f58a3758708e15443c178f328c7a5907ed7cb3018d5258
  | 6, 0 => 0xd717d1f48e2dc6117df718777616838b60d528e85891e3b85618ea9d4c0ce79648ee38f04819b5bd41e4e9c03b465c8e361dd12f2628d3da25f99cd31ff75add18b9e7a61812509a07cdb0cd04401c8f
  | 7, 0 => 0x344d270631d42deb2748436a17019fdc11d9147d01e41728
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80003000041040800004010180200104020081c0102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3343342330210
  | 6, 0 => 0x59559343559412877465
  | 7, 0 => 0x599985
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 3 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 43), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 27), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 104), (41, 43), (41, 45), (41, 105), (42, 43), (42, 46), (42, 106), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (50, 51), (50, 54), (50, 114), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (58, 59), (58, 62), (58, 122), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 25, 25, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 48, 48, 49, 49, 49, 50, 50, 50, 56, 56, 57, 57, 57, 58, 58, 58, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71]
def r2sG : List Nat := [72, 73, 74, 27, 43, 75, 44, 76, 45, 77, 46, 78, 31, 47, 79, 80, 81, 82, 27, 51, 83, 52, 84, 53, 85, 54, 86, 31, 55, 87, 88, 27, 89, 27, 90, 60, 92, 31, 61, 93, 31, 62, 94, 96, 97, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 104, 43, 45, 105, 43, 46, 106, 52, 112, 51, 53, 113, 51, 54, 114, 60, 120, 59, 61, 121, 59, 62, 122, 72, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [78164767563856, 62737075612715, 78130137747785, 25353849613083, 42946575748140, 63870963756083, 73912753073224, 78233083791456, 77094916409680, 43005761236020, 74887441095496, 78233319262304, 78310796451920, 25354388391963, 76111369947744, 78130406187081, 42946575484971, 40806873767724, 42979992214323, 78310527946848, 73912348847201, 62771435351091, 43049415285600, 73714911630408, 41910678795564, 62839919953972, 62840054173740]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 36
  | 6 => 200
  | 7 => 387
  | 8 => 209
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc3a4adc7
  | 5, 0 => 0xedd45700e672bd6ed3724b7cd321598dcacb234ec426c35cbc95eab7b56bb665a4fa9450932e40418c9895708b9d679c87d3bead78d5f8f976f19c07697f113b6849906367119124654be5e164c0ce0f64569112535ca18851d86f734ffe0e394edd6ddc49310d7d3ee6bddf37eacd8e29a4252024b15a541675c4fe0e5659f50b22a92a04615e2800bcadf700582fbe
  | 6, 0 => 0x300cafa22fbc74ad2f58c8882ddaec752dae22212daa08d62b5b05132b19cd922aeb2c7b2ae4b44e2ae4568f2a7b8db1283e328726f58308269ff97e24fe15e923a2beb622f884d122eab50c21ccba8920646ae11fa4dacc1f3dbc761f1c8b131bf8e1431ba1e3591b09b9961abfaebe19f6d99319568a28192e1c88189c37bf17f6bf5a178bb26e151f193415027e5214183f9b13a863f511d3f5e111bfa479108faf450e14174c0d3c4dc50d3a9a2a0caab7c10c071f6f0ab597450a639c2b0a500ab109ad753f09936b780907286108f1243408442f11083bd6000657eb8405b9302805a3d0b80565a44304301b030315cec502d69ca5028f085c01e771a3
  | 6, 1 => 0x7dbce5307b8c41ed7a6e70ed7a388461799ac74b73e9da51723b50c270995ebf6f81a6776c5901ac6bfe3de96bf8ddb86a935cfe68f864b2684990636523052a641c8ffb62ccc5a26299f85b61d74c1c5f4295f45e823cdd5e26d7a25e0cd01e5ccaab7b5c8bb756597504fa594e3cdf5833980a579fa43156748bf455a0ca3c53ed54a453ada7555366987a534781ce5285f1e55260234b524601ad4d4789c14c8e87384b74d9024b1b235348864aa446514d874444eed543af69e04371e8ae42efe5f1426aa992412c8540408cb29b3dcddf0a3d0509df3cac042c3ac3b1033971f66a3952b466363d06653630667d35e1a97a3379f27031a98b9d308549d8
  | 6, 2 => 0xf1421054f0187fb4eeaa431bee8af9ceea171639e8e06b3ae7463a1fe704dad0e5cc0cf3e50ad873e23f0318e048b3d8dc5a2bd6dbdc6d50dbc81fa2d92b00e0d9169020d8ee546ed786e0a1d72bcba8d6752535d43746fdd185b77bd055aad5c660cf43bf97ebedbce36795bbb49b56bb63361ab9f75663b75bcdbab70907a9b645ee5fb56c1477b3974c70b20367e6b0df5c9eb0c88d0dacc14592a94ad610a5306ceda4bad2b4a4152067a1d168fb9f3235079e5348bc9e4b23749bbd59d69b04d8e299b7a00e97a15c62933d77f9933ce46f90eb8a8f8e87e1958e65b79a8d9ce26f8c977c6883e8149a8283f0ce825f4ea98171d6a180b90bb17eeef201
  | 6, 3 => 0xff753f80fd704c4cfc0e5ac7fab87507f98346b1f9770817f6de7da7f442aa44
  | 7, 0 => 0x180bc52117ac0ee3174d791116e7374415fc2c4415722cbe1562840b15617a8614f5d95e148ced4a1479277d133976fa132087721251779b12365c3b122fbca711dcad8f11cf74ed117344df1116a9fd109319551066cc860fb3c6fe0f01e3c30e623ed40e5da48e0df55ab60cefce3c0c85d2160c48c5de0c2a4b380a8a9ccb0a305a71098f4acd0988679109784a4809768e8d09380fd40909518d0908571508a01360085e96e207eecbc507c28202078f1ee8074e8b36074491e0072a9d4406d02214069ee05906931115067ddc8705d95f5205d6871105a1098904e02bd404ce16a2047c1259029c587201c0909e019d96ab014ad04800e7463600d83764
  | 7, 1 => 0x36bd191836806cdb367e9fd2366f70bd35fecd08351cec44350e015d34eb0cba34c9ae9d348371cc338cd1a73375686b32c021e8328181fc325712c73253bb39323649fd31d426d331d1db6931b629973170528131400f672fca65242ed162632e2df73b2ddaec752dadb0962d8598e42cbc209e2c01baa42acc7b582a994cca29ffda8d29f043fa29521610284ba0e12763609f2579621824e5ae9b245a37a024000e5323dea531233af72222ba3ec2226d89732239875a20bac83c2071e4951f989a2d1f39f1401edc11f81eb6a00e1e65ae7a1db78e311cd19f961c1b4f211be0f1111bceb5171b030baf1abab82519d0ecac1902c9631861f38c182d10ee
  | 7, 2 => 0x5386e24f52f40680524f5a0b52132faf50e5c09e4ec45ac74e7a79d24e5586164de2262c4dc50b7b4d7404a34bdf2ff94b915ac2496638ed49485ef248e1b98148d1af4748471d16474ad45246fa7c954596d49d4546a41044557dd644376a1543f2c6d143beafb743b590c3434123f7430ab4544278d60d41ded95a41cca0b2418dcb0d40ee195740da66de409c5c4a4062af31405ec533401e8c1340106cb4400ed1ea3fa5fa433f2abd0b3e61e7e03da1925e3d72821f3d6d90453cdabede3ca9083e3c24b81e3b989cbb3b5e4d6e3b4132bd3b1f020e3ac9e26e3aa8be943a6dfa2b3a382cfe39ae6201395d73d238a299ca37fee34e37a11a9636ed0eab
  | 7, 3 => 0x7b2ffd0679e9eea07994591678e37971788f0fd9783066ec77fa99bf77e99dbd7759e18376d1e14e763e52c075b75f87748879d9744efcae74198ff6733aa8857100ae0270f056787063380a7043eebd703e554a6fce7b9a6fcb7fac6f9c2aad6e9d2a606e6c0d696c959c486bb7b24f6ba070b36abc5bd469ddd47969b666e969b55df0695f7dd36937a9b768fd5beb67c2474e66ab5bb863f7f80763a7c1466338a24c632f27106204a61d60fa26c45ecfe00a5e0501665daa32935d92546e5c6a0cde5bf9ce315bd8e70f5a9d9cf05a25d2055a17fa7659df87b45915e22057060b905675fb8a564a253055ef7daf54a9a4055462dc1653be990553b5266e
  | 7, 4 => 0xaba5f90caa9bbfeca92a37cda88a8f0ba77495a1a5b70c88a3a68bf8a385af78a34e327ba2d4b0bba2ccd645a1995f28a148fe50a0ab460e9f65e3899f1b55269e9ddda49cac65689b6c9f549b464ee49a552cae9986726197f5022497d10d7796bb73419618ba3a95faf2c595bc6fc994c42b2494a76d719200bdaa91ed170d90f2d9f0904a57058f338dec8ef542b48e5159518e1e958b8dc0145e8d33527f8c977c688c1c911a8aaa1923894d1442893bd15c8810e073877d3a36875cc5a7854dbdd5851d46a484c8a2318339669a81e6b1c680cdf85880b9fb457f29413b7e840efb7de201937dd13eab7dbb39d07d7330017d4034927ced29cc7c61ad37
  | 7, 5 => 0xf5bdfdcdf5a84b9df2ba635bf2a94b67f0187fb4ef7cb44ceed712c4edf7eeb4ebd2a9d9e9ece863e667160fe560b635e520ea3ce4e71ac0e485ba91e3eb047be0dfee4bdf8a884bdeed2a2cde02e387dba9b9bfd9ec8cf9d94f15a6d8bf6087d74b9fccd44b26c6d3fef69cd39f22dad2c617f7cf007eb0cd2dcdf1cd0f64cfca3f3f93ca2c5f04c728c492c67ed741c65fef67c52add9dc40e01fdc1df61dcc19019f2c1882f08c15850b5c0fd2d41c057b4e0bf70ee5cbda6d551b9a56399b8b0326bb8a61ab1b871bb2ab8703543b7411473b379cc48b362808cb3121ee2b2de4f3db25f9167b1276b6cb111bd77af125e0ead78508facd2c281ac9d4b7e
  | 7, 6 => 0xfb694212fa292f47f686d2f8
  | 8, 0 => 0x2a4383fa2a134ad929a94a6628e43b1e28cac30b27b71d74279654aa277001772629e4ba254a64ef23d4433c233af72222643afd224ab55921fceae32161c551211ed87820d44a15207588741d2594431cad04911c4f9d401c4f950819adf71319056fde18f6971718d249fc175364fb16bebe4f168f19c11634e8be1526407d149d58781416aabb13bb23dd13b9b299139e092c127e084312034bf410cf47f7100673930fe2df3e0fd78a7a0fc3b1df0ea2ab780dadfa5a0c96cc030c773f860b0609310aefa66c0ab35a530a6e173a0a1fa6d60a165c0408355008072f7f9a0706b2c40637c2e404281831039fa6b502dfb563029f3d030286ed47011ae94c
  | 8, 1 => 0x5d2578a05d2251fb5a7855765a718fc258afec95555817c954c439e753945c0352bb119b50da059f50af687a4ef8d9b44ec859be4ddd2f934dc8e0544b846afa4b7de2204b4f885c4a09aeb2491ea3b2488128734875c71447e2139747af64b84747e7a8466ebc0143b590c3438943f443193243431145a4423aaae84210a9cf41621376413f3aa64129e34b3ee651823caadeff3c5a87423b6409d33b5e58883a292a3239b58883394fb8b43665029135becfe03532c137351f28e73517af45346d47b632ebe77730f8a7683029ed1b2ecb0af82d9095e52d894d6e2d5eedfb2d3e919c2d0125432cfa0dc62c54b4db2adb030f2a709c152a6571862a4b1767
  | 8, 2 => 0xc15eef32bd930d4db63c66bbb5092934af056e46abb18747ab623f55a990779ba8d9d6f5a707e295a693bdeea22ad984a01ea3699f7083209a1ae87b971b78fa971a6f7593ef512a91f2577890ccaa018e01bacd8af104c3896c9c9e878f7c0084554d61834f78637fd0a08c7f07cb617e29b6107cc55b347c0430ef7be224367a7d515177cf2def7761408c77180559762e030574a1af3c73f2d5747331495872f0848b724d34797135a93b709f29e0709007b36fbcfbd86def1a866d9071996d5aa46c69df908669a020e96921447667c3833566a00faf6660b8af65a3f96a649c97a1630cd1b062e4a82461437d3a6035215e5fbbd8765e46c38d5e10b92b
  | 8, 3 => 0xfd4ed672fa4b3c00f7705476f5d284e5f0c94cbfecc7db07e7b46f4be267e2dcdf632782dc3c4b8bdbed03a1da970d0fd58cc4afcf7e006ac8b37184c42f1e97c2935bcd
  | 9, 0 => 0xf7e6f7f4e227e5b4cd3d5fe9be137c31b2f317faaa83b7faa11191f49983301d7b9511f56e80cff6586cdc5d4328eb013dd5d1c13d421e4436c21e2330be63352efa42272a92cbe415d59321158a5a4a12859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000f8f80000f8f800008888888888888888888888888888888800ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff0088008800ffffffff00000000f8f8f8f800000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000ffffffffffffffff8888888888888888ffffffffffffffff0707070707070707ffff00000000ffffffff00000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff88888888ffffffff88888888f8f8f8f800000000f8f8f8f800000000
  | 0, 2 => 0xffffffff88008800ffffffff8800880088880000888800008888000088880000f8f8f8f888008800f8f8f8f888008800fffffffffffffffff8f8f8f8000000008800880088008800880088008800880000000000000000007777777777777777ffffffff88888888f8f8f8f8888888880000ffff0000ffff0000ffff0000ffff
  | 0, 3 => 0xffffffffffffffffff000000ff000000ff0000ffff0000ffff0000ffff0000ffffffffffffff0000ffffffffffff0000ffffffffffffffffffff000000000000ffffffffccccccccffffffff88888888fcfcfcfc00000000f8f8f8f800000000ffffffffffffffff8888000088880000fffffffffffffffff8f8f8f888888888
  | 0, 4 => 0xff00ff00ff00ff008800880088008800000000007777777700000000777777778888888877777777888888887777777700000000ffffffff07070707fffffffffffffffffffffffff8f8f8f8f8f8f8f8fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff88888888ffffff00ffffff00ffffff00ffffff00
  | 0, 5 => 0x888888880000000088888888ffff000000000000ffff000000000000ff00ff00ff00ff00fc00fc00fc00fc00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff00000000007777777777777777777777777777777700000000777777770707070777777777ff00ff00ff00ff00f800f800f800f800
  | 0, 6 => 0xffffffffffffffff8800880088008800ffffff00ffffff008888880088888800ffffffff00000000f0f0f0f000000000f0f0f0f0f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffff00ff0000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f800000000ffffffff00000000ffffffff
  | 0, 7 => 0x8888888888ff88ff8888888888ff88fff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffff00000000ff00ff0000000000f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaa8888888888888888f0f0f0f0fffff0f0f0f0f0f0fffff0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
  | 0, 8 => 0xcccccccccccccccc888888888888888800000000000000000f0f0f0f00000000f8f8f8f8f8f80000f8f8f8f8f8f80000ff00ff0000ff00ffff00ff0000ff00ffccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa07070707070707070707070707070707ffffff00ff00ff00ffffff00ff00ff00
  | 0, 9 => 0x77777777777777777070707070707070ff000000ff000000ff000000ff000000000000ff000000ff000000ff000000ff0707070700000000070707070000000088888888000000008888888800000000fffffffff0f0f0f0f8f8f8f8f0f0f0f088888888888800008888888888880000888888ff888888ff888888ff888888ff
  | 0, 10 => 0x77777777770077007777777777007700ff88ff88ff88ff88ff88ff88ff88ff8888888800888888008888880088888800ffffffffffffffff8888880088888800f0f0f0f0fafafafaf0f0f0f0fafafafafcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f805050505050505050707070707070707ffffffffff00ff008888888888008800
  | 0, 11 => 0xffffffffffffff000000000000000000ffffff0000000000ffffff0000000000fffffffff8f8f8f8fffffffff8f8f8f8f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffff8f0f8f0f8f0f8f0ffffffff00000000fafafafa00000000ffffff00ffffff00ffffff0000000000ffff8888ffff8888ffff8888ffff8888
  | 0, 12 => 0xffffffffffffffff7777777777777777ffffffffffffffff8888888888880000f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0ffffffffffff0000f0f0f0f0f0f00000aaaaaaaa55555555aaaaaaaa5555555500000000000000000f0f0f0f0f0f0f0fffffff00ffffff00f0f0f000f0f0f000ffffffffffff0000ffffff00ffff0000
  | 0, 13 => 0xffffffff00000000ffffff000000000033333333333333337777777777777777000000ff0000ffff000000ff0000ffffffffffffffffffffff88ff88ff88ff88f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f577777700777777007777770077777700bbbbbbbbbbbbbbbb88888888888888880000000000ff00ff0000000000ff00ff
  | 0, 14 => 0xf8f8f800f8f8f800f8f8f800f8f8f800f8f8f8f8f8f8f8f8f8f8f8f800000000ffffffff88888888f0f0f0f080808080ffffffff00000000888888880000000000000000000000000707070707070707ffffffffccccccccf0f0f0f0c0c0c0c0fffff0f0fffff0f0f8f8f0f0f8f8f0f0fafafafa00000000f8f8f8f800000000
  | 0, 15 => 0xaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffff00ff00ff00ff00bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555555555555555555555555555555ffffffffffffffffccccccccccccccccffffffffff000000ffffffffff000000f0f0f0f0f7f7f7f7f0f0f0f0f7f7f7f7fffffffffffffffff8f8f8f8f0f0f0f0
  | 1, 0 => 0xcccccccccccccccccc88cc88cc88cc88ffffffffffffffffaaaaaaaaaaaaaaaa44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffcc00cc00ffffffffcc00cc0033333333333333332222222222222222ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 1, 1 => 0xffffffffffffffffaaaaaaaaaaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccccccccccc8888888833333333333333333333333333333333ffff0000ffff0000ffff0000cccc0000ffffffffffffffffcccccc00cccccc00aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8fffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 2 => 0x3333333333333333ffffffffffffffffcc88cc88cc88cc88ffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffffffaaffaaffaaffaa00000000000000005555555555555555ffffff00ffff0000ffffff00ffff000033333333333300003333333333330000
  | 1, 3 => 0xaaaa0000aaaa0000aaaa0000aaaa000055555555555555554444444444444444ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffff00ffffffffffffff00cccccc00cccccc00cccccc00cccccc00ffffffffaaaaaaaacccccccc88888888cccc8888cccc8888cccc8888cccc8888ffffffffccccccccffffffffcccccccc
  | 1, 4 => 0xffffffff00000000ffff000000000000ffccffccffccffccffccffccffccffccccccccccddddddddccccccccdddddddd000000000000000000ff00ff00ff00ffffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00aaaaaaaa88888888aaaaaaaa88888888cc00cc00cc00cc00cc00cc00cc00cc00
  | 1, 5 => 0xcccccccccccc0000cccccccccccc000077777777000000007777777700000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc000022222222222222222222222222222222cccccccc00000000cccccccc00000000ffffffffffffffffffffffffccccccccffffffff00000000cccccccc00000000
  | 1, 6 => 0xffffffffffffffffcccccccc88888888cc88cc88cc88cc88cc88cc88cc88cc88ffffffffffffffffffff0000ffff0000aa88aa88aa88aa88aa88aa88aa88aa88cccccccc88888888cccccccc88888888ffffffffffffffff222222222222222255555555000000005555555500000000ffffffffffffffffffffffff00000000
  | 1, 7 => 0xccccccccccffccffccccccccccffccffffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fffffffffffffffffffff0f0fffff0f000ff000000ff000000ff000000ff0000dddddddddddddddddddddddddddddddd
  | 1, 8 => 0xcccccccccc00cc00cccccccccc00cc00f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcffff0000ffff0000fcfc0000fcfc0000ffffffffffffffff55555555555555553333330033333300333333003333330000000000cccccccc00000000ccccccccffffffffff00ff00cccccccccc00cc0088888888880088008888888888008800
  | 1, 9 => 0xffffffffffffffffffffff00ffffff00ffffffffff88ff88ffffffffff88ff88ccccccffccccccffccccccffccccccffccccccccccccccccddddddddddddddddf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffff00ffffff00cccccc00cccccc00ffffff88ffffff88ffffff88ffffff88ffffffff00000000aaaaaaaa00000000
  | 1, 10 => 0x555555550000000055555555ffffffffffffffff8888888800000000ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffffff8888ffff88880000ffff000000000000ffff0000000000ff00ff0000000000ff00ff00000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 1, 11 => 0x55555555444444445555555544444444ffffffffffccffccffffffffffccffcc000000000000000000000000ffffffffddddddddccccccccddddddddccccccccffffffffffffffffeeeeeeeeeeeeeeeefafafafafafafafaf8f8f8f8f8f8f8f8aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfff8fff8fff8fff8fff8fff8fff8fff8
  | 1, 12 => 0xffffffffaa00aa00ffffffffaa00aa0000000000ffff000000000000ffff0000ffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaff00ff00ff00ff00cc00cc00cc00cc0000000000000000000000ffff0000ffffffffffffffffffffcccccccc00000000fffffffffffffffffffffffff0f0f0f0
  | 1, 13 => 0xffffffffffffffffcccc0000cccc0000333333330000000033333333000000000000ff000000ff000000ff000000ff00fffffffffffffffffafafafafafafafaffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0x1b03071a0050007010e100050f03070819006000f030718005001703070800500090708100050003070116005000f0307150050f030714130060003070112005000f071110005000f03070e0d5000c070b05005000a09030708500070106050050003010504005
  | 5, 0, 1 => 0x1d20070805006000f062805005000f06280e0050003070127005000307082600500030705240050003070b250050003070e24005000f0302230050009030701005001d1c07220550021030701005000f030711005000f201f0b0e5000f1e0b05005001d1c070b0e5
  | 5, 0, 2 => 0x307012a005000f030729005000301280e0050003071101005
  | 6, 0, 0 => 0x307380530006000f03073137006000f03070b36006000f03071f0b0e6000f031c0722056000f070b1210006000307312a300060f2003073505007000307340530006000f03073305006000f0307320b0e600030731302f006000f03072316006001d2e0b0504006000f032d2205006002c032b0b0e006
  | 6, 0, 1 => 0x3440b4342006000f07230e10006000f03054104006000a0f40030b056002c032b2205006000f03070b3f006000a0f073105106000f03071405006000f03073e050062c0f20033105007000322050430006002c033d0b05006000a0f03073c056000f033b0504006000f03073b3a006000307390530006
  | 6, 0, 2 => 0x90307224b0060003070b4b26006000f03074a0e006000a0f03073b0560003070b4930006000f03071142006002c03322243426000f07230510006000f03070b4800600030b470430006000f0328220500600033105043000600090f033104006000f03070546006000f03074505006000a1d2e070b056
  | 6, 0, 3 => 0x307524730006000a090f0307316001d1c070b05006000f0307222a00600210f030723006000f03073a51006000f03070b500061d2c0f200b05007000f0307054f006000a0f030705416000f4e0b054d006000f03074a05006000f030708160060003070b1230006000f0307054c006000f0b2a0410006
  | 6, 0, 4 => 0xa0f58070b166000f03070b570060003560b1330006000f03020b0e00600030723053000600090f0307230060003070b5530006000a0f070b2a106000f03070b54006000307530530006000307230e30006000f0b3a0410006000f0307380e00600073b051030006000f201f0b05006000a03073105306
  | 6, 0, 5 => 0xf03076105006000f03071641006000903073108006000f60070b05006000f03070b055f60009030708420060f205e4e0b05007000a0f0b0504106005d03070805006000f03075c05006000f03075b050060003075a2205006000f03310e04006000f0708051000600030b2a04300060f5903070b05007
  | 6, 0, 6 => 0x30701420500600032b0b05680060003070b6730006000f03070b66006000a0f030765056000f03076405006000f030722490060003070b43630060f200307080500700030701420e006000a03070b2a306000307311630006000a0f204e0b056000307012205006000f03072a6200600070b0e1030006
  | 6, 0, 7 => 0x3073b0e30006000a0f030731136000f0307225500600170f030731006000f03072327006000f03070105006000f03073112006000f03076b05006000f03070b6a006000f0307010e006000f03072a4f006000a030b0504306000f03070b69006000f0305620400600000f030711005000307310105006
  | 6, 0, 8 => 0x9030708005000f03070b67126000f0323280e006000903073130006000f033505040060003070b6e30006000f0307080e00600030705413000600090f030741006000a0f03070b2a6000f070b056d006000f036c0b27006000a0903070b4b6000f03222a04006000f0307352a006000f03562213006
  | 6, 0, 9 => 0xf40032205006000f0307710e006001d5e070b05006000f0307232a006000f03073b0e006000b05041030006000003070105005000f0307703a00600000307010e005000a0f0307312a6000f40030b0e006002c03070805006000f032328050060003073b4730006006f03070b05006000f03073c0e006
  | 6, 0, 10 => 0xf03070573006000f0307050d006000f03077505006000f0307082a006002103070b7400600030723010e006000f03070e73006000f030731260060003073b2a30006000307310e30006000a0f03070b49600204e0b0530006000f03077205006000f03070e41006000f0307110500600210f030731006
  | 6, 0, 11 => 0xf030778050060003070b2a30006000a03073b05306000f22050410006000903070805006000f03072312006000f204e0b0e006000f1e0b4342006000903070b74006001b0f030752006000307056230006000f03077705006000f0b0e0410006000f03077605006000307230105006000a0f03070b556
  | 6, 0, 12 => 0xa0f030708056007a0f200b05006000f31050410006000307222a30006000f03073b2a006000f204e2205006000f03077905006000307010e05006
  | 7, 0, 0 => 0xf03070b87860070003070b4385300070003070b43843000700830f03070b05007000f03070b428200700810f03070b05007000f070b43426d007000f8003070b05007001d0f03072205007000f0307227f050070000030b050430006000f7e070b0510007000f03070b7b7d007000003070b3a30006000f070b7b7c10007000f030b7b0504007
  | 7, 0, 1 => 0xf91070b7b42007000f03070b42900070003070b432a3000700002c032b0b05006000f03070b438f0070003070b8e0530007000f03070b8d86007000a0f03070b7d8c7002c0f030b0504007000f8b070b7b4200700090f03072205007000f03070b8a42007000f0307224389007002c0f03070b3a007000f03070b0526007000f0307882205007
  | 7, 0, 2 => 0xf03070b9986007000f0322428c04007000f03070b4212007000f030735428c007009803070b05300070003070b42973000700950f030b0504007000f03070b964200700950f03070b3a007000f03070b0568007000f03930b4394007000f0393070b47007000f03070b0e4b0070f205e03070b05008000f030731430e007000f070b439210007
  | 7, 0, 3 => 0xf070b864710007000f03070b7b9e007000f0b7b420410007009d03070b05300070003070b05133000700090f03073105007009c0f03070b0500700000f03070562006000f033543420400700070b42051030007000f03070b9b86007000f03070b9a42007000a0f070b4305107001d0f03073105007000a0f2003070b05700000f03073113006
  | 7, 0, 4 => 0x3070b7b7c30007000f03070b7ba100700810f03070b47007000f030722054b007000a2c0f03070b0570003070b8605300070003070b437d3000700070b437c1030007000a0f03070ba0057000f0307232205007000a0f030731420570003070b433a30007000f03070b9f0e00700000903070b4b00600000a03070b053060003070b058c30007
  | 7, 0, 5 => 0x3070b9b4230007000f03070b05a4007000f0307233105007000f03072342050070003070b994230007000a950f03070b057000a0f03070b05047000f070b051030007000f03070ba305007000f03070ba20500700000f03070b2a006000f5803070b0e007000f9d070b7b9f007000f204e0b7b42007000f030723420e00700037e070b0530007
  | 7, 0, 6 => 0xf03072242ab007009803070baa86007000a03070b4305307000f072b0b0510007000f4003070b0500700a903070ba842007000f03a7070b05007000f030743056200700000f030b0e0400600000f0307222a006000f0307317b42007000f03070b3a97007000a0f03070b05167000f0307229f05007000a0f03a6070b057000f03070ba542007
  | 7, 0, 7 => 0x3070b864730007000f2003070b55007000a0f03070b43b47000a0f03070bb342700030b7b420430007000f03070b42b2007000f03070b05b1007000f5803072205007000f03070b8e0e007002cb003070b05007000f03070baf86007000f03070b05ae007000f03070b866e007000b4342041030007000fad0722ac42007000f03070b0e27007
  | 7, 0, 8 => 0x3073b42053000700980f03070b0e007001d2e0722434200700000f0307312a006001d0f03070b2a0070003070b05302f007000f030722b842007000f030b0504b90070003070b43a1300070003070bb87c30007000f032e070b0e007002c2b0b434210007000f03070bb742007000f4003224342007000f030722b642007000fb5070b0510007
  | 7, 0, 9 => 0xf03070b0e1300700b00f03073105007000fba03072205007000f03070b0537007000a9503070b437f700000f03220504006000f070b420e10007000a0f03070b057c70003070b05103000700000f030735050060003070b052a3000700090f03070b2a007009d070b439f3000700000f0307380500600204e0b434230007002c032b0b7b42007
  | 7, 0, 10 => 0xa0f03be0b43bd7000a070b434210307000f030722432a007000f0307228e05007000f5e03070b05007000f0743426210007000f03072243840070003073b437c30007000a0f03070b422a7000f03070b0e8c00700980f03070b05007000f030743424100700bc0f03070b05007000f9d03070b0e0070003070b0530bb007000f0307310e05007
  | 7, 0, 11 => 0xf03070b49006000f03070bc142007000f0722420510007002c0f03070bc000700090f030b050400700000f030b4704006000f030731080500700980f0307220500700000f03310504006001d0f030b0504007000f0307084205007000f032e072205007000a0f0356070b057000f03070bbf42007000f03070ba83a00700030731434230007
  | 7, 0, 12 => 0xf03070bc805007000a0f03070bc742700980f0307310500700033b43420430007000a0f03070b7c8c700000f03070b12006000307c6434230007000f0307354305007000f20070b0510007000f07c52243420070003070b43c430007000f030722058c007000f9d03072205007000f03070b42c3007000f03072205130070003070b0530c2007
  | 7, 0, 13 => 0xf070b05041000700000f0307230e006000f0307cb4342007000f0307318605007000f0307229b42007000a090f03070b0570003074342623000700000a0f030731056000a0f03070b7f05700000f03075247006000f03070bca420070003070bbd05300070003070b420e30007000a0f030b437c0470003074e0b0530007000fc903070b05007
  | 7, 0, 14 => 0x3072242053000700000f03072305006000a03073b4342307000f2243420410007000f03070baa0e00700000f03070b55006000f03073b4205007000fa6070b0510007000f03070b0e30007000f03070bcd42007000f20b5070b05007000f037e073105007000f03070b0e10007000f03070b0e2a00700b00f03070b2a007000f03070bcc86007
  | 7, 0, 15 => 0xf204e224342007000f0307310541007000f0307d04342007000f030742054100700030722437c30007000f03072243a1007000f030722b87c007005d0f03073105007000f03073b437c00700000f030b2a04006000f03070b43c4927002003070b0530007000f03070b2aae00700000f03560b13006000fcf03070b0500700ce0f03070b05007
  | 7, 1, 0 => 0x3073b05300060098030722aa4200700980f03070b2a007000f0307524386007002c03070b0530007000f0307220530007000f03070b7c97007007a0f200b434200700030731420530007000f58030b0504007000f030722051000700090f03073142007000a0f03070b054b7000f030b0e0504007000f030722052a00700b00f030b0504007
  | 7, 1, 1 => 0xa0f03070b42ab7000fd503070b05007000f03070b473000700032243420430007000f030731053000700d40f03070b05007000f033b434204007000fd303070b0e00700000a0f03070b2a600030739434230007000f031c072243427000f070b0510d2007000f03074e0b0e0070f200307354342008000f03070b05d1007000f0307334342007
  | 7, 1, 2 => 0x950f03073143007000f03d8073105007000f03074e2205007000f0b42050410007000a1d2e070b43427000a0f03070bb8427000f03070b05d7007000f03070b05d6007000a0f40030b4342700000f0307080500600980f03070b3a00700000f03070b67006000fd303070b05007000f037e070b2a007000f03070b0592007000f03070b862a007
  | 7, 1, 3 => 0xf40030b05006000a0f032e070b057000f03070b0512007000f03070bdb05007000003070b0e30006000a0f03070b8e057000f0307da7b3a007000a0f03073b4342700000f03073c05006000f0b437c0410007000f03070bd997007000f03070b0e12007000f2003070b0e007002c0f037e0b05007007a0f03070b0500700000a0f030b05046
  | 7, 1, 4 => 0x3073b7b42300070003070b423a30007000f0307230e0500700000f03073b05006000f03070b2a30007000f2003072205007000f201f0b4342007000f03070bdc7c0070003070b437fd7007000f03070bcc4200700170f03070b05007001d1c070b4342007000356070b0530007002c0f03070b0e0071d2c0f200b4342008000f4e0b43424d007
  | 7, 1, 5 => 0x3075a224342007000903070b053000700000307310530006000a0f03070b9b4270000090f0307310060f5903070b434200800000f03070b6e006000f2003070b47007000f03070bdb4700700000f03070541006000f031c070b05007000f200307310500700de0f03070b05007000f03070b05dd0070003070b7c8c3000700000307220530006
  | 7, 1, 6 => 0xf03070b0574007000a0f03070b05307000f03070b86ab007001d0f20070b05007000a0f03070b052a7000a0f204e0b43427000f03070b0e7400700e00f03072205007000a03070b437c307000f0307437c620070f205e4e0b4342008000f03071f0b05007000f03070b43df007000a0f0b434204107000f03075c43420071d2c0f03070b05008
  | 7, 1, 7 => 0x90f03070b0e00700b003070b053000700000f0307310e006000f0307234342007000003070b2a30006b00f2003070b0500800000f204e0b0500600210f03070b05007000f03073b7b42007000f2003070b2a00700210f03070b0e007000a0f03073143427001b0f03070b47007000f03070b054d00700032b0b43426800700000f0b050410006
  | 7, 1, 8 => 0xf0307227c8c007000a0f03074e0b0570003070b0e0530007
  | 8, 0, 0 => 0xf070b434210d2008000f037e070b4205008009503070b43423000800000a0f03070b437c70003070b43420430008000f03070b7b427c008000f03070b86420500800000f030b428c04007000003073b43423000700000f0307224305007000f03072243aa42008002c03070b43423000800000a0f03070b4205700980f03070b437c008000f0307224342300080003070b43a04230008
  | 8, 0, 1 => 0xf03070b434700700000f03070b054b00700000f0307314305007000f03070b434292008001d0f03070b4305008000f037e070b437c008000fd503070b4342008000f03070b4342e20080003a6070b434230008000f03072b22434200800d40f03070b4342008000f03070b43867c008000f03070b7b4297008000f03070b43e142008002c0f03070b4384008000a0f03070b43429f8
  | 8, 0, 2 => 0x7a0f03070b434200800000a0f030b4342047000f0307224342bd008000f03074e22434200800000f0722434210007000a0f03070b4342058000f03be070b7b42008000f03070b4342d700800980f030b434204008000f03070b7b433a008000fbe070b434210008000f03070b7be34200800090f03070b4305008000f032e0b434204008000f20037e0b434200800980f03070b428c008
  | 8, 0, 3 => 0xf03070bdb4342008001d0f070b43421000800000f03070b0e05007000f037e0b4342040080000b00f03070b0500700000fad070bac4200700000f03070b42ab007000a0f03070b8e43428000f030b438642040080003070b43427c30008000f2003070b9b420080000000f03070b2a006002c0f037e0b4342008000f03070b86428c008000f03be070b438600800000f03070b9f05007
  | 8, 0, 4 => 0xf03070b3a006000f03070b43867f00800001d2e070b434200700000f03070bb842007000a980f03070b43428001d0f03070b7b42008000f03070b42053000800000f40030b4342007000f03070b7b427f00800000f03070bb642007000f0393070b4386008000a0f032e070b43428000fe503070b43420080003070b434230e4008000f03070b7ba84200800000f5803070b05007
  | 8, 0, 5 => 0x2c0f030722434200800000f032e070b05007000f03070b4342dd00800810f03070b438600800000f03070b432a00700000f03070b8e05007000f9103070b4342008000003072243423000700000f03073b434200700000f03070b43840070003070b434230e6008000a0f03070b43428c80000000f030b0504006000f200307224342008000a0f9d03070b43428000f03070b437c30008
  | 8, 0, 6 => 0xf030b4342043000800000f03070b058c00700000f9d03070b0500700000f03070b0513007000f030b4342041000800950f0307224342008000f03072243420400800000f070b420510007000f03070b4342e800800e70f03070b43420080000980f03070b0500700000f03070b4297007000f03070b430e05008000f031c070b434200800b00f03070b430500800de0f03070b4342008
  | 8, 0, 7 => 0x980f03070b430500800000f03070b9b4200700e00f0307224342008000f03070b43869f00800b00f070b434210008000f03071f0b4342008000f03070b7b429f00800000f037e070b0500700000f03070b7b7c00700000f03070b8605007000f0307ea22434200800e90f03070b43420081d2c0f03070b434200900000f03070b433a007000f03a6072243420080000000a0f03070b056
  | 8, 0, 8 => 0xf03070bb87c00700000f03070b8647007000f070b434210eb00800000f030b7b4204007000f2003070b437c008000f03070b43424d008000003070b42053000700000f0b43420410007000f03070b7b4205008000f03072243427c008000a0f03070b43aa428000a0f03070b4342308000f2003070b4205008001d0f20070b4342008000a0f03070b4342108000fb5030b434204008
  | 8, 0, 9 => 0x9803070baa4200700000f03070baa0500700b003070b43423000800980f03070b7b4200800000f03070b0530007000f032e070b7b42008002c0f03070b437c00800000f03070b0510007000f03070b43ed4200800000f03070b052a007b00f2003070b4342009000f03070b428cec00800000f204e0b4342007000f03070b8e7b42008000003070b437c3000700000f03070b43a1007
  | 8, 0, 10 => 0xf0307434262007000a0f2003070b4342800000f03070b420e00700000f03074e0b050070f205e03070b43420090003070b8e43423000800000f03070b43c400700810f03070b43420080000030b43420430007000f03070b4386470080003070b4342053000800090f03070b4342008000f20030b43420400800980f03070b438600800000f0307314342007000a0f03074e0b43428
  | 8, 0, 11 => 0xf0307354342007000f030722434205008002cb003070b434200800002c0f03070b0500700000003070b053000600000f030722437c007000f03070b43420e008000f03070b7b423000800000f2003070b0500700950f03070bb342008000f03070b7b421000800037e070b434230008000a2c0f03070b434280003070b4386423000800000a03070b4342307009c0f03070b4342008
  | 8, 0, 12 => 0xf03073105006002003070b434230008000fcf03070b434200800000f03070b7c8c0070000000f0307220500600b00f03070b437c008000003070b7b42300070003074e0b434230008000f2003070b7b42008000f03070bdb7b420080000000f03070b0e00600950f03070b4305008001d0f030b434204008000f0307228e4342008000f03074e0b7b42008000fba0307224342008
  | 8, 0, 13 => 0x90f03070b05007
  | 9, 0, 0 => 0xf03070b43427f008000f03072243420070f03070b43427c0080f03a6070b4342008950f03070b43420080f03070b4342040082c0f03070b43420080003070b4342300070f03070b7b43420080f2003070b43420080f03070b4342bd008000f03070b7b420070f03074e0b4342008000f070b4342100070fb503070b43420080f03072b0b4342008
  | 9, 0, 1 => 0xf03070b43423000800000f03070b05006000a0f03070b434270f03070b8e43420080f03070b434205008b00f03070b4342008000f03070b437c007000f03070b4205007
  | 10, 0, 0 => 0xf03070b4342007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00003ffe0003fff80000000000000001fe0fff0000380380000000380380007038e071fffffe01fe01ffff8003fff8000000000ffff0000003ffffffc0000000007f807f800000000001c0e0000000000003fff800000000001fffffe000000000000000000000
  | 0, 1 => 0xffffffffffc00000000007fffff80000070070000e071c0e3fffffffffffc000700f8007000ffffffffffe00000000000007ffffff000000000fff03fc1ff03fe00000007fffffffffffffffffffff803803ffffffffff0007038e070000000000001fffc00000000000
  | 0, 2 => 0xffffffffffc000000381c00000000000000000000e0700000000000000003fff80000000e071fffffe000001fffc0000000000000000000000000000000000381c0000007fffff8ff8ffff1f8e3f1f803800000003fff80007038e071fffffe0001ffffff80000007fff
  | 0, 3 => 0xffffffff000000003ffe00000007fffffff80007fffffff00000000000003fffffffffffffffff0001fffffffffe00000000000000000fc0fc0ffffffffffc001c0e381c0000000000007fff000000000003fffffc000000000000070380001fffffe000001fffc000381c7038
  | 0, 4 => 0x381c0ff8ff80000000001fff1f8e3f1c7fc7fc0000038038fff8fc71f8ffffffffffffe0003fffffffffffffffff000000fffe3fc1ffe3ffc7fffff8000007ff81fe0ff81ff03ffffffffffffffff0007038e070000001fffffe00007ffffffffff
  | 0, 5 => 0xe00e0000000000000001c0e381c0000007fff8000000000000000000000038003800000ffc0000fff8000001fffffffffffffc0007fff000000ff00ff0000000000000000ff8ffffffff8ff8ffff1f8e3f1c7fc7fffffffc0007fff8fc71f8e00000000000000007f800007ff8
  | 0, 6 => 0xffffff00000000000000000381c00000000000000000000e071c0e0000000000003ffc000000000001fffc00000001ffe07f83ffc7ff8ffffff000000ffffffc1ff03fe07fffffff807f8000000000000003fff800000003fff8ff07ff8fff1fffffe00000000007ffffffffff
  | 0, 7 => 0xffffff000000e00e0001ffff81c7fffff8000007ff81fe0ff81fffc000003fc03fc000000000000001ffe000000001fffc7f83fe07fc0ffffff000000fff03fffffffffff1c71c00000070070000e071c0e3ffc000000003ffc0fffffffff81ffe000000001ffe07f83ffc7fc0
  | 0, 8 => 0xfc0fc0000000e00e0001c0e381c0000007fffff8007e00000000000000000000003fff8ff07ff80001fffffffe01fe00000003fff8000fc0fc0e0e0e0fc0f3831f0f3e1e71c71c0e0e0e71c74386e675cce80007fffffffc000700f8007000e000001fffffe00007ffc0007fff
  | 0, 9 => 0x1ff1ff0000001ff03fc03f007e00000007f800000001fff00000003fffffc000003ffff00000000000000001fffffe000380000000000000000000000e00e000000000007ff8000000007fff1fe0ff81ff00000000000003803800070380001fffffe000001ffff800381c7038
  | 0, 10 => 0xffffff1ff1fffe00007e3f007007f807ff0071fffe071fffc00000000000000000007038e071fffffe0000000000000381c7038fffe38000000fff03fcdffebffd7fffe00000007fff1fe0fff1ffe000071ffffffc000700f8007000e000000000001c01c00000007038
  | 0, 11 => 0x7fffff8000000000000003fff803ffffffffffff07ff8fff1ffe000000001ffe07ffffffffffffffff000000fff03fc1ff03ffc0000000e0e0e7fff400000000000000003fffffc000000000000001c01c01fffe01c01c7fffffff038
  | 0, 12 => 0xffffffffffff1ff1fffe3f1c7e3ffffff80000070070000e0700003ffc000000003ffc0ff07fc0fff0000000000001ffe07f83fe000001c71c71c1c1ce38eb8f233146628000007fffff8007e01f007e00fc0000000000000000ff07fc0ff80000001fffffe00007ffffff8000
  | 0, 13 => 0xffffff00000000000000001f81fffffff8ff8ffff1f8e3f1ffffffc000003ffff0000000fffffffffffe01ffc01c7fff81c7ffffff1c7000000fff03ff3ff17fe28000007fffff80001fff1f8e3f1f8ff8fc00000380380007038e071fffffe00000000000003fff8000
  | 0, 14 => 0x3fc1ffe3ffc7fff000000007fff000000000003803800000003ffc00007000e000000000000001c01c00000000000000000ffffff0001c03e001c003fe07e00000007ff81c00f801f003ffc000000003ffc0ff07ff8ff80000000000001fffc00000000000
  | 0, 15 => 0x1c1c1ce38e800000000007fffffff807f80001fff0001ffff8ff8fc7c7c7f8ffb1f3f3fbe7f638e38fc7c7c638e2f1e46628cc5ffffffe0e0e0fc0f3831f0f3e1e0000007fffffffffffff00000003ffc7fc000003ffc0fffffc7ff8ffffffe000001fffc7f83fe07fc0
  | 1, 0 => 0xfc0fc0e000e0e00e3831c0e3e1e7fffff8e0e0e71c74386e675cce87007038383807004e0c0c041808000000383839c71d0e18000733a000000fffffffffff8300003e1e01f81f8e0e0e01c0438606040c0bffffffffffffffff1c3733ae675ffffffffffc1f81e7fffffffc3c
  | 1, 1 => 0xffffff1c1c1ce38e870dcce80007fc7fc7e7e7e7fc7df9efe7dfcfbf03f03838383f03c0007038e07007e07e3e3e3e07e18f9c1e183c3000000ffff0000003831f0f00007ffffff0707000001c18f879f0f38e38e00000038e381c07338e671ffffffc1c1c1fffe7fe3ffe7ffc
  | 1, 2 => 0x1f1f1f03f0c7ce0f0c1e1fffffff0007070071c18e071f0f38e38e3ffffffffff1c3733ae67400000038003800000e18000733affffffff1cffe38ebfffccebfff80000071f1f18e38bc79198a3314000003fffffc0000fffffff00000000003e3e3e07e18f9c1e18000
  | 1, 3 => 0x1c1c000000070dcce80000e38e3f070700e009c18180830138e38e3fffc738e3afffffffe674000001fffffffffffffffffffff000000e0e0e000003831f0f3e1e71c71c7070707e078000e071c0e38038038380038038e0c7c3ce071f81f81fffffffffff063e1e7c3c
  | 1, 4 => 0xffff000000000000000007e07e07ff07ffe079ffff879fffff1ff1f838383f03ce3cfcfdf9fa00000001fe01ffff8003fff8000ffffff1c1c1ce38e800000000007ffffff0007000001c180001f0f38038007070738e3a0007038e070000001c001c0000070600007c3c
  | 1, 5 => 0xe0e0e0fc0f3831f0f00000000007fffff8ff8e00000000003f03f03ffff83f03cffffffff878000001c1c00000007063e1e00000380381c1c1c0380870c0c081810000007070707e07800000000003ffffffffffffffffe0c7c3cf878000001c1c1c1f81e00000000000
  | 1, 6 => 0xffffffe0e0e0fc0f0001c0e381c70070070007070071c18e071f0f3fffffffffc000000fffffff0001c01c00380039c01c0e1b81c733ae00e00e0e0e0fc0f0001c0e381c7fffff8e0e0e01c0438606040c080000038f8f8c71c500000000001ffffffffffffffff80000000000
  | 1, 7 => 0xffffffe0e0e0fc0f3831ffffe1e71c71c7f8e7ff1c75fffe675fffc00000070007000001c30000e675fffffffffffffffffffffff800000000000000000003ffe0003fffffffffffff807ff81fffffffff0000000003fc0000000007fff0001f8ff8fc7c7c7f8fef1e7e7efcfd
  | 1, 8 => 0xe0e0e0fc0f38300003e1e7fffe00000007ff81ff8fff9fff00000038380000000ffc7ffc0001ffffffc7c7c638e2f1e46628cc50000001f1f1f000007ce0f0c1e1fe07e000000000001c18f879f0f0000003838383f03ce0c0000f878000000000001c01c00000007038
  | 1, 9 => 0xffffffffffff00003fffffffffff007007fffffffffffffe071ffffffffff838383ffffe0c7c3cf879f81f81c7c7c7f8fef1e7e7efcfdfff03f000000fff03fcfff0ffe180000070707000001c18f879f0f3803803ffffff8038ffffffffffe000000383839c71d00000000000
  | 1, 10 => 0x1c71c7000000000038f23314662ffffff8000007007000000000003f03f03fffffff03cfffffffffffff1ff1fffffffffffe7bf9f7f3effffffffff00e00e3fffffff81c00000000007fffffe0000000000000000003fc03ffff00000000001fffffe000001ffe07f83fffffc0
  | 1, 11 => 0x1c01c0e3e3e31c71783030106027e07e07ffffffffffffff879fffc0000000000000000ffffffffffff81f81c7c7c7f8fef063e1e7c3cfffffffcfcfcff8fbf3dfcfbf9f7fff1c0000007fff1fe0fff1ffe38e38e07c7c7f8ffb1f3f3fbe7f7fffc01fe01fffffc7fffffc7fff
  | 1, 12 => 0xffffffffffc70c000399d00000000000000001ffffffe0003fffffffffc738e3afffffffe675c71c7000000000000e1b99d733a000000e000e0000038300003e1e00000000007fffffe0000001ffffffffff838383f03c00000000001ffffffffffffffffff83fe07fc0
  | 1, 13 => 0x3ffffff8380000000e0c7c3c00000000003e3e3e07e1800000000000000000000ff000000000003fffffffff8e0e0e7fff5fe6fff5ffebfffffffffffffffffff8000fffffffffe000000000000000007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249249ff00ff24923ffe4023fffa492497fff8024921ffffffe402380380090909380382457038e071b6db6c01fe01b6db80037fb8000492492ffff0049243ffffffc804124924ff807f92491fff2011fffe492493ffffffffff49025504aa1ffffff2525252493c956553caa7
  | 0, 1 => 0x924924ffffffffffd24095412a87fffffdb5b5b7927f6dff57feafffffffe4a4a4a492792acaa7954e492493fffe00924824812a84aa7fff000494949fff03fc1ff03fe000000036b6b6b6db0daa6ab0d563c93c93ffffffffff6d57578eaf1249000dadadbfffc24812a82550
  | 0, 2 => 0xb24b24ffffffffffdb54d563abc2002001212002002048ae0704022c92801b5b5b7fff86d53558eaf1ffffffffffffffffedd77fbeff720020024002420020914402381c00000024a4a486d809200a801503c93c93ffffffffff6d57578eaf16db6da0001ff6db780000006ff7
  | 0, 3 => 0xffffffff92929249ffff6abed57c924927f80004924ffff201040236db6dbfffffffffffffffff6ab1ffffffffff25b6dbedd77fbcaa7fe4fe4fffffffffffb75f5f3ebe49248076f6f6ffff89204aa09543fffffedada4b4937b6ffabfb55ffffffffffffffffffffffffffff
  | 0, 4 => 0x249249b600b620022dbe4023d5f86d86d80000000001255150e2a1e36e36c909093803892aaa97552edb6db600000000005b7ed57daaffffffffffffffffffffffffffffffffffedededfffcfff5ffcfff9fffffffffffffffffffffffffffedb6db7fffffedb6c7ffffffffff
  | 0, 5 => 0x6006000000000000091540a28140000007fff80249209204aa00000924927fc03fc9248fff9008ffff6db6dbfffffffffffffdaac7fff000000ff00ff2492124000012a80ff8ffededed8ff8fb751f8e3f1c36c36c000000000092a8a87150e492493fe01fe49247ffc8047fff
  | 0, 6 => 0xffffffb692b6b24bedbf6abfd5fb6db6ddb5b5b300316dff57feafe4924936f6f6fffe749025404a81ffec00929293ffe07fabff47fe8fff924494949fff9ffc1ff03fe07fffffffc97fdb6dfb75954fbfdffff801b5b5b7fff8ff57ff8fff0db6db600000000005b7ed57daaf
  | 0, 7 => 0xe92e92242424e00e0915eaff81c7ff924a4a4a4fff81fe0ff81ff9e492493fe4bfedb6f49000004aa1fff000dadadbfffc7f83fe87fd0fff6db494949fff03fffffbfff7f1c71c1a1a1a7107468ee475c8ebffd249252527ffc0fffffefff91ffe800dada93ffe87fabffc7fc8
  | 0, 8 => 0xfc0fc0a4a4a4f00f2935e0f3c1e00000012121200030000002000436db001b5b5b7fff8ff57ff86ab0924925fe01fe49242482553a550fc0fc0e4e4e4fc0f3935f0f3e1e71c71c1e1e1e71c7478ee675cce80007fe4a4a48000700a8007000e492493fffffedb6c7ffdaac7fff
  | 0, 9 => 0x1ff1ffdbdbdb1ff1f6ea3f1c7e38000007f800000001fff20104022492490000002492700000000000000249252524000380000000000800800242424e00e000080410087ffc927fffffffffffe0ffa1ff43003000909093803824570386031e49e48484849e49f922b81c7038
  | 0, 10 => 0x16d16ddbdbdb1ff1f6ea15007e3f24f24ff927ff24f1fffe071fffd80180090909180182457038e071ffffff6d6d6de49fdb7fd5ffabffff618494949fff03fddffabff57fffe076f6f6ffff9ffafff9fff000071e0a0a0800050088005000b6db6db6d6d6de49fdb7d80c7abf
  | 0, 11 => 0xffffff9292929249e4ab2a9e5538000007fffffb6db09204aa09543fffc93ffffffffffff57ff8fff1ffe000929293ffe07fabfe47fc8ffffffffdbfffffbffffffbffffc924927fffffffffe9204aa09541b6db6ffffffdb6d8dbaeff7dfefd25d25fffe49d25c7fffffff038
  | 0, 12 => 0xffffffdbdbdb9ff9f6eb3f9e7f3ffffffdb5b5b7927f6dff57feaffffc801b525b7ffc8ff57fc8fff1b6db6db7b7b7fff3ffd7ff3b5408e38e33c3c3ce38ea2a2a6554ca8000001212120003000a00300061b6db6f6f6f6db6c0ffaffe7ffcfb6db6dfffffffffffffffffb558
  | 0, 13 => 0x924924ffffffffffd24095412a801f81fadadad87f86b650f861f0edb6db400000249270000000954fffffffff6dffedbfffffd5ffffffff0c3494949fff03fe3ff17fe286d86dededed86d81b751f8e3f1f8ff8fcd8d8db893b367f2bbe576924924000000000000025538000
  | 0, 14 => 0x6db6006d6d6d6db63fd5ffe3ffc7fff0036b6b6ffff1b60dfe1bfc3c93c936f6f6fffe76d07560eac12492496d6d6de49f800100820100000000000000000000000000007f27f26dededfffcfdb0fac9f593ffd24bfffd27ffd0fffffffff91249040fafafbfffd24812a82550
  | 0, 15 => 0x8208203c3c3ce38e820084410887fffffffc97fdb6dffffb55fffff8ff8fcfcfcff8ffb3f7f3fbe7f638e38f87878638e2e1c46628cc5fffffff6f6f6fe4ffdbffafff5fc924927fffffffffffff6ab0d563ffc36d252527ffc0ffaffc7ff8fffffffffffffffffffd7ffbfff7
  | 1, 0 => 0xfc0fc0e4a4e4f40f3935e0f3e1e7fffffdf5f5f79e7f7dff77feefc7007030303007004c080c041809451450787879c71d1e3988c733ab64b64fffffffffffb74d563ebe01f81f8d0d0d01e0634507060e0ffffffffffffffffffffffffffffffffffffffedfedfffffffffebf
  | 1, 1 => 0xffffffbebebef3cfefbfeeffddfffc7fc7e7e7e7fc7df9efe7dfcfbf03f03939393f03ce4d7c3cf87807e07e36363607e18d941e183c3492492ffff0049243ffffffc8047ffffffb7b7b7f27fedffd7ffaff8e38e0f0f0f38e3a3c7733ae675fffffffffffffffffffffffffff
  | 1, 2 => 0x9090901b0024005000a07ffffffb5b7b7b27fedff57ffaffcf3cf3ffffffffff7d7777aeef44924937c017c41045f7c8047bbfffffffffbefff7dfffffeefffff80000020a0a0861808200880110124924bfffffdb6d8fffffff6ab006c06c36363607e18d941e18140
  | 1, 3 => 0x4104103c3c0041040f1dcce88040e38e3e161610e20b851190a3217aebaebfffcf3aebafffffffe675fffffffffffffffffffffffffff6c06c0e4e4e46c063935f0f3e1e79e79e7b7b7b7f27ee8eec75d8eba03a03939093a038e4d7c3ce071fc9fc9fffffffffff6ebebe7d7c
  | 1, 4 => 0x924924ffff92db6dd24095400007e4fe4fff27ffe4f9ffff879fffff0ff0f939393f03ce6dfcbdf97a00000000da00924800012a80000ffffffbebebef3cfe6abaedf5dbfffffffb497b5b25fedfb55ffaff883880f0f0f38e3a2c57138e270480481c801c8480472688047c3c
  | 1, 5 => 0xd80d80e4e4e4fc0f3935f0f1a0c0920926deded8ff8e9200a801503f4bf4bffff93f4bcffffffff878900901c9c8009008726be1e1008038038181818038086080c081814804807272727e07880048209043fffffffffffffffffffffffffff249249edededfc9fa0012082410
  | 1, 6 => 0xfffffff6f6f6fe4ffdbffafff5ff2072072127272071c9ae071f0f3fffffffffe4b6db7fffffffb55fc11c10784879c11c1e3b81c733af00f00e4e4e4fc0f1915d0e3a1c7fffffcd4d4d49e4f355974f2e9c4104130f0f0c71c541004400881ffffffffffffffffedd77fbeff7
  | 1, 7 => 0xfd2fd2e4e4e4fc0f3935faffe1e73cf3cff9e7ff3cf5fffe675fffc820820f000f082083c71008e675fffffffffffffffffffffffffff24924900000000002dbe4022d57ffffffffffedfffeffffffffffbd24924803fc0124900006ff70001f8ff8fcfcfcff8fef3efe7efcfd
  | 1, 8 => 0xb40b40e4e4e4fc0f3934d063e1e7ffb6024a4a4fff81ffaffd9ffb124924bfffc012490fffffff2011ffffffa7a7a73cf3e9d6773cee701b01b1b1b1b01b006ca0f0c1e1b603600000000000149ab05960b2db6db7dbdbdbf93ff6fb418fd7f401400484849c01c122980c7038
  | 1, 9 => 0xffffffffffffffffffffffffffffb6fb6ffffffffffffffeaf1fffff93f93939393f93fe4d7c3cf879f81f81cbcbcbf87e72ebe3e7c7cfff01b494949fff03fcbff0ffe1b6db6dfb7b7b36031edffd7ffaffb6fb6fffffffb6f8fffffffffff2492497d7d7de79f84010882110
  | 1, 10 => 0xc30c3000000000020a22214442ffffffdb5b5b7927f255d56faadff6ff6ffffffff6fcfffffffffffff9ff9fffffffffffefbfbf7f7effffffffffb6fb6fffffffffd5fc9249200007fdb6de0000000954249249003fc036db700025500001ffe924929293ffe07f83ff3ffc0
  | 1, 11 => 0x1c41c4c3c3c31c71706031106227f6ff6fffffffffffffffaf9fffc000000000000000024510082011f89f89cfcfcff8fef2ebe3e7c7cfffffffefefeffcfffbffefffdfffff1c3ebebeffff5feefff5ffeb8e38e0f4f4f78efa3d7737ae6f5fffc93fedbfffffc7fffffc7fff
  | 1, 12 => 0xb2cb2cffffffffffdf5cd563bbd249249000000000016dfb55e4023fffffffffefbefbfffffffff77ec30c3000000000001a3a915522a249249f600f624023dbe4023f5f8000000000369249000000009543ffffffdbdbdbf93fd2aeeb7dd6fffffffffffffffffffd7ffbfff7
  | 1, 13 => 0x3ffffffdbda4b6937f6ffebfb55e04804836363607e184800a001402492490000ff2492000000037fbffffffffffffffffffffffffffffffffffffffffffffffffffffffe492492000000000000000004aa7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 238 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 238 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 238 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 238 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 23
  | 6 => 362
  | 7 => 805
  | 8 => 385
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd30fc0abd1a615a9c5c6d079bad5d763b596e816b2e2dd0aacc14592a72fb0cca5306ced9fd14cfc91bdae438c1d9fec79862f8671e416e458ba920a3d884ac836c843df352718f531c0ef5f1917eb62161dcad8112ea4350e8cf233
  | 6, 0 => 0x1ffcdefe1f42f7941e4349791dfab0351da913511d38c0521cd1d8a41cc012f41c06cef51bc94fdb1b8ddc0c1b7bc6c31b03a3331ac95f001abb38911a7905a31a36b2a71a0c5dd419bfbbd01914a95f189a5d63183f91e017e0f74917a4ec2916eb91fa151b2a3a14a5a3b61350c6e712cbaa3e12b62a7c1231ee14116b3293115b5bab11550a9f113491f910d11ae70e24adbf0dd0a1e10cba8d700c8382d50c3225bc0beac59b0bafb5980b4971260b2684ba0af2e8d50968de120934671f07dc9dab074c79f60716356e06fa691005a2b927049c2268045094e80395ad3902f5acd302d4c24902bf9df5029b4076028910bc01b316ea0185147b014ad048
  | 6, 1 => 0x38cdec8e38b4a6963815219e37c5fd56376473f1375ba487375b7e3f3752927136f9221c36b9864435becfe0358cf3ae3573aac835574244350892ae34ddfd16346d47b634258c2e340dfc6034056fc93356f7ad32158abd319fb39331677e73313457f031261faf30754828300955902fea24322e7a3a812e2df73b2ddaf75a2d6a87432d5e20ca2ca67cb02c0fb8722b9b33c32b0421482af9f7812aa2ddd82a64d007291347dd28e8a5bb288d1a8f27a302752741844e27297c7425d7f44a25665dad24fdaf6d24c29e14240fea0123e4cfe6233af722231c9a682301e8df22d3698622c915b5227b314922448ab1219ba09421604e0221415b80209eaf14
  | 6, 2 => 0x641ace3e63a7c146637b09cb632f271062f642cc622d6da161295b395db18dde5cf5d1855c16e8a15ba06b855b5f0418599ed12b5964501a57b0c8bf56db630255ecbf29557d84965564f8e0555702c65526d9645475e2dc54170f525386e24f531754735258c428517a6716504cb0d24fe5abe74ec45ac74e3f9e944d7133774c3a62d04c0c53c34b846afa4b71c52f4b1cdd5e4ae902a04a8b5bb6497cfada492548094916d9f7481d8b4047a0cbae478c6b6c46ef103e46a53bcc465afdc9460e47dd45dad06b4503e71c43e8a4644298c3844263e65e41e9a9ba41052d753e2d860f3d0a24ad3cef178e3c5fb3673bca9f273ab10e5a3a9ce8e839f5535b
  | 6, 3 => 0x91096c4b8efee7dc8ef5379a8e61c8a08cb6adc68c5c1ac18bff713e8bfc140e8b65a77a8ad4ecfe89f5e15f892847cb87f1d1e687bce2e386d8defd854dbdd584e8825d829cfeb981b2c8408007adf87ebdffcc7c7da8aa7c1b60af7a90628e79cdfffa78bdc5d17883819e78265e8a76f112ac76d1e14e769e6ed075ecc3a575e8ab9275c74b617318e02a72b86053716c6f3470f05678707c0f737035669c702bbb0d6f62e5e26e10b1d66d4504996cb6bfa66c9f88616c9e3d336c99b38f6c7f18436baa389b6b0be2706ae874c4697be18e695f7dd367aab2226761538e66f1615566796f1b66060e3e6514ecda64b7efc964afce326474eb04646d39ee
  | 6, 4 => 0xca040d4ac979098cc728c492c6777a88c55e422cc4b02ea4c40e01fdc3c94f58c3747fbcc190ab0bc1882f08c173dfa9c0d309d2c05bf142bf85a9d8bf2042dbbec97182b8703543b79952e0b7485bb4b73898ddb30cf393b2148af4b1f5c070b100be66af056e46ae9de0aaadf6be62addfc615acae9058ac2d36aeaba5f90caa6c2a8ba96e05a9a9205b1ea9027f89a7afa618a7acff78a77495a1a76384d3a44abfaea0bc88afa069a0a2a05c651c9e30a0099d56726f9b4ca027988995fa983da3999796fbc1978a7c8197783c509748290a973771bb96c55a48969a40e39618ba3a95bc6fc995a67ac89401d6f79331e89c9324e59792c7fbc091e0f0c0
  | 6, 5 => 0xff18f50ffd2684b8fc5a6f71fb3f2475fab02947fa4b3c00f6b2ebe8f67a7facf33af416f050e98bf037b112ef908d68ed8f7ed4ecc7db07eb3994abeabbca4eeab30d9ae97c0502e64a82fee618bbcce5e59d31e46143e9e227e5b4e1c05818e0f15088e0e6ffdddd1ea28ada970d0fda4cdbbeda2f7f73da29162ad9a7965ad8fae7c2d537dd35d4c481c9d444fa0ad2bc0319d105e954cfd5f461ceadf750cc0a99e2cbac0d68
  | 7, 0 => 0xa35e04f0a26a48d0a1ce84e09d2ed6a099f6d8a099de71f0975d7d208d919dc08b20ca80891d3ec0878cb860846faa107a21f26076496840706b2c40703f3cf06fab42906f506de06c6ce2806b7d867069e1351061fa530061b55f705cd65ee05936841054720d7053d70950536878904f27c6e04cf7e7604c9cdcd04bc783904ae6e0b048598db0472acc6046c56c703e62a9203e2c62303a899880399da28036d905c035079860320e63702f837d302f6ee5302d6e57702ca493f02c47006029867730285c8da028307800257115e01f2ab5901c1d4af01c0a2e701701e9d011076be00f7f11000df4cef00ddacaa008d077d0076f4bb00605906002bd691
  | 7, 1 => 0x149d5878143d22131416aabb1413c7f61405b54713ecef1313bb23dd1399e5af137d159a13608136132f3bae12e1a7ed12b5d2ba129c4b0a1250a6cc12344f22122a5076120d0f3e11ff735211f60a9d11ea91c511a581a211925abc118fba891164664f112ebfc410fe772e10967d65106c298710609285105163700facef040f6354fd0ed1cef50e8b8cce0e6fa2b50e5f34850e2613790e1cc3380e150fb00e07e7d70dce8b570dc590c80d9a56f70d7faab60d65691d0d5877940ce5a85b0cd582ae0ca87f650c61e4780c3f7a660beeb3c30bc436910bb3ce1c0b4e86960b26de100ae9daa00ae22cb80abd4dfe0a91bd830a452a260a43a2c80a40b730
  | 7, 2 => 0x214eb2f62139ea662123624f20cc771a20796914207819f820404435200418631f83d1e61f6981191f3d4dcb1f14fd061eaa37c31e9f194b1e2708db1e17f8ef1dd585081dd4b9841dad68741d3650a61cd9d5571caf01861c9e7c701c541c0b1be5404a1bc4decf1bbca6341bbbfe191ba9698d1ba25f9e1b86d9071ad022891abe4abf1a8a717919f6988819f25f67193bb125193520121931313f192b822119011df918ad8971185335d21838238b17ef94fc17ea28fb17d1af2917c6f8dc17bf34b4179d473a179a8b2e16f68584169dd27e169622a1166030cc16368bbc161492b9160187df15cbbab2158a5a4a1585e0cc1522ccae15209faf150e0c8d
  | 7, 3 => 0x2d13142b2d0d19992ccc94c92cc663a72caf1d992c3a01072c25ca3b2c09cb8b2bfb2b622bfb0b422b9fa4842b743f682abb74782a6230c02a4ad19a2a30658a29ee3a5929ecfe6d29e3487529d5635629a94a66296f7d6829689b07291c79c228f9497028ecd37628d669cb28a985ec28a59e022891e9e22823bbeb279654aa279117b5275d7f38274327e32729c60326bde4b626aee31a269b937e267f7473267858ab25fb628a25e1be8e25a65ad5258c272125734d752564635c2514b8ac24a7126b23f4142323daaaca23981680235a28802347e6ea23468ca1233bb58922ee679722e8322522b3a1fa227764612243bf2d22290fc921d7624f21c524e8
  | 7, 4 => 0x3b70ac343b3282743b3278ee3b161c453aef2e743a636dbe3a486f223a333ad63a292a3239e493de39baf75f39b58883399419c339851b9d39573dc0393dc047390150a338c5309537e6f4193798d139375c31ee37456ce53720725736c340c736abe185363a718b36365267360e644d35dbc0e435cbbfa83550415f352f1c3335179ab5347febe2346d47b634493fb93407c4b833a2557d3395ed03336ab85e335a973e3272b14031ee417431ddb2e431a1089d3131f05630f6cd0c30c1874830be633530b7f1f0305892423056d5993029ed1b3000c3ad2fce003c2f2ce4cc2f070a182f014c3f2e2d424b2e2d2bb72df7d7e62d83afd32d6bd8602d5eedfb
  | 7, 5 => 0x4c0a60d84c03835e4be566ed4bc468224bbd02394a3fadf249dd75b749492cfa491ea3b248eba98648c3ef1c48b5d9e7485aadf04843f1aa46d50fe246692393464c7731461e2d5c4590dffd45553f8844b8afa144acb681449cab7f44834c98446036eb43f8f18043f3925543f2dd6543dcf02d43aee96d438c9bc742c5273342aed54d428bfec1426e6db34248d2cd41e3be1f41d04df241a3321741642d7141632d31413e9ec740d937ca40cfa0e040b0f8cf40a2844f408d4e6b4084be1e40383abf3fbe81843f5f7c4b3ef8de9c3e6be8943dda2b833d6c99483d6746f53d4b42323d459d153d1c2b093d1a94ff3cd85cd23cca105d3c8db4783c40ff8f
  | 7, 6 => 0x59e3cce559b7fcc059b50b985969f0b4596290f258f9c31958ae9e8f588dd5fc587d24e6577cac465776848c575522b456e883d356e763b256bc9d16567d76b8567627c15624604d55cf124055b5af1655b2637e55a7f183558beff5557fd922556012295529bc295525176554ce354b5493695a548979ee547ddd8e5476faa3533f520a52bede4352b4673a527c85de5243579d5235187251b27c0b517d03ef516ff4c8514aed3b512b010a50da059f505042a84f9e9e3c4f7c41694ee7563d4ed009f34e2939474debd66e4ddd2f934dda79054dac8f334d2bcbe84d17ba324ccfb0684c83a5fa4c7652944c4ac2b94c44d0584c22658c4c217f084c19d804
  | 7, 7 => 0x6ad4cca36a8fa54c69df908669d17f0b68e334806869fb9b681506ba67f7f0c367b0a71a67ad94e7679e92206769073667672dde67536c9b669e58b36699228666796f1b64fdcb2864c9de6564c7305b64c70bfb64a03d4a648df3186489f5e1644d64b36412c20e63e0daa363902cd56372dea8634159c76301437562fb681962af548362aa45776287fa8d62862a776274d6bf622ef63a622276fa61d7e5846147bfd96141f9fe5ffb23d25fc647715ed797795e99d1705e3de3f75e3451565de068035dc555465d7a3f7a5d637a325d5b06ee5d384a345d1790475c539b3d5bb1851f5b956cea5b79faf25b5bdba75b2251ec5af9d14a5aba0e3c5a44c58d
  | 7, 8 => 0x83082355830757d182f6cf8d82524c1481fec164814e4b0480637ef5804e43567fd73f5e7f98ff3b7f6747c67f24fdb47f16c98d7edf79a77e6e4f727d6d98b07d5410fd7c9f0eed7b694c667b2d3ed67a8ccb7579fecb8879c677c778fd47d978df8a7778d1f4b477f6f1ec775bb929770b5dba76684738762e030575340813750150c874a16c39745d692773d834ca73c139c9736865147331495873086ed9724d347971f0a601718bcff3711f1ab2709d65f46f9f68d36f4873c36e80cff66e41797c6e295eb96d9deb9a6d9071996d5aa46c6cf2899a6ce7c25f6cb4bfe26c99e6ea6c8b00e06c093b046bea76b46bd0b19e6b7f01cc6b34f9f16ae874c4
  | 7, 9 => 0x99beb85e9983301d993a6305992f8a639815cd329791fc0b9764ab6296d2d3fc96bc2fda962479fa9602e4ce95f9899495e59d6494a3122a9439a8659433ea8c94187d9894110405940c91f19305cfac92f8cca7929de6e292824f8b9227485191f257789181ceca91437d9b911ba78c9110daea908f69f18ff1716e8f42a3bd8f0439188ec881858ec2e2f38e3c77c48de4625f8b64c9e78b549fa48ad8f9228aa5ebc28a708ac58a2b70398a063b7e896c9c9e89005f2788a92f10882f0416881d97e0881334fb87f8a546879cb8be86f408bc86d79ddc86c7bbed85966c7e85756bae8494ef12848b61e284890f1c847db29f84601a828425e5d083c0d747
  | 7, 10 => 0xb4b74a9ab4523142b4445ac6b3ce7facb3bc974bb33107d2b2df2d80b25138d4b1c24a7fb18e2078b12d927fb125cd7db10de5aeb0991c65b087ad96b04398e2af9e9e62af3dd81dae5f719fadc0bf04ace5c93aacb2ec70ac1dc4f6aaea9c93aa2adcf2a9df9f2aa9d234e8a9b5e602a8f0004da8e27163a7e5a264a773e0b1a71f529ca60bcf3aa5bfecb8a4baddcea44afd1ea43f90d3a39e86e1a31f67a1a2fa506fa2c037e9a2991fa6a2351e9aa11191f4a0aa0458a0a7792fa060c9f4a054c9bf9ec525f09e5494c79e23c3359d94ea5e9d34bbb29d0d0ebd9c924ccb9c8253ef9c5c3e319b0f7f179a9a9c9d9a53094c9a3a2cdd9a37395a99e92b22
  | 7, 11 => 0xdb441bffda970d0fd9575986d9335404d9245769d89b0361d76d371cd720df28d66d17e9d5a64993d53cf782d4a27a0dd43ee6d4d40b21fad3057f7ad2fd7436d2cf5a4cd28a48fcd21a60acd1dfbb6fd13bd951d02f862bd0076af0ce1f6b34ce1955c1cd3d5fe9cd2f4bf5ccd5d24dccab1497cc77db55cbac56eacbac0d68cade3cf8ca83fb01ca64c8dbca6087f4ca13cca2c7244e65c6f269eac6bcdc0bc47541b2c4567e38c39891ccc277d0b9c184400ec0b3ed53c03fd925bfec9735bee0b8f1be31eb63be13ee54bcf0e149bcdce5bcbc87c101bc708fb4bc1796e1b9fab21bb9c5edefb96c7afeb934e840b8a4789eb745e89db66fc151b58bac72
  | 7, 12 => 0xfd4ed672fa4b3c00f9df5379f8bae7d6f7b4edd8f49dc54cf3f58140f243e63ff18e6104eefdf988ed07d82fec184eeeebf8487bea8458e2ea0c19c1e8e4a77be6ec0f69e62ddff3e5370262e4cead20e4cb9d88e47acfcce3c547c2e243d4c0e227e5b4e1d37476e1c05818e107de7ee0f4334de048e963e03b31cce02b5e22de0dcec1dd596074db9cb6badb8828b0db691560
  | 8, 0 => 0x137f559c134c04e313172ba711f56dd811aa665d1130462f10fb98ac107bd7e21069f2811046f5440f0eb80d0f011b9a0ebc67fb0e8b8cce0df8ccb50dd52f760dcb36fc0c5d09e50c0d30c80bfe0a830a944c7d0a7c280e0a7b81a90a39349c0a332f5109d68ccf09b19a3509362f25090539cd08f35af208acfdab089092cb0833f08107c4f17b078c2302074f616d069910f8068a02260636a78e05dedabf053879fc04e2615e0430c5bf03b7b6530373a7290335e21d030b9f2e02c61e3b02aad2c5025d084f02364b0c0207384501dbcf080164f91b0151f42a0149a9e501203cb500e490f200e34df100ddf2a300cfb35b0079ee1b0028e6e600274461
  | 8, 1 => 0x35d682b235758c3a340a2dc333c660013380ffa7326090e2321af59831e4c1ee315793512fed1c872ee480802e4d59812dbc729b2d8692982b6edaf12b61d0852ad765462aa02e0c2a8c93c129d9da5e29cf964b29c1469029a87ee2299e18fb292cd5a0281f543527fb74ab27561ea92603f20d25665dad24ebbc0224b5eed524792cd824582c842406283b22a83ace20e76f15202a4f9d1e1533201da0ad9c1d6cc1251cca14431c429a3b1bfa5e071bf02e491b3c369e1afe2ed51ac0a6871a69146e19cec221194af0fa191da051188bc8eb17beeb92179e9253165c071915ecdf7b15d1728715c9f8f41519c452146bfc30143b447a13e03d4013a62290
  | 8, 2 => 0x4d654bd94c976bcf4c5ed48b4c197ce34beff0934b8bd0864b68370a4982a83a4979bcf2493fdda94917934748729a874827f46a4795521e4732c7a146710d20462e36a1460f7327455186bb454ab35b4518904744618ebc44474d2343cc671743baff44437784f0426ce24241f8ce1441f4466341ee016441ce8a6741a5e61041579f7d41063c8740c7e70740bb7374404f1c0b404bf1993f3c68383ed6458a3ea9d6383e95daab3e8e344a3e70b6583d6e44253d421e443cd658e83cc69ad73c6a999e3bef7fd43b256fed3ae53f653ad1ad2e3ac240543a5d6d8d399a377a392c4c5d38e133903828b640378e462f375cae6736b8da2f36703f89360b2631
  | 8, 3 => 0x6fe334a96fdeeb236ddf9bf86dd143dd6db13d6a6d7021b16c7230226c3d4dd16bc50eb06b6945db6905f1de68cac957687be4eb670c27f9668492776633c4bb661c891c658d4dec6589e6d0657e3cb1650d018564bf703963edca6b63e0daa363794d07632cf89862c0d36d6256236e610435b35fe8db155faa0f485f2c42f95f0070025e39d9dc5d220a4f5d10b1c75c2d37a15b642e405b104e755a659f5159140b1a58d9d41758c8d243586cdc5d581bad715709eed657071c3856cab36256bd2aed55ca6f1f55c416e9554b873753af9a6d536d36bc53064a7252f4ce405259d3f651e4efb55146eedb50a5f51e4fd860234fb656414f7b8cff4f23b3f5
  | 8, 4 => 0x9d74f3089d5b548d9af4a6149ae477109a89a54c99a889eb9980045f99563c299953801d98204296973ed5bb95f6170295cf9faa95ccbce595beaa3693676f2d92e93b1e92251e7691bc48de913f15cc9073265d904481bd903a07b58fd5b8278e6174548d0644538c7642ed8c1c3a878bd5dd3d8a98fbfa8a31c07586f6d09985618e778552cf1785096e75848e733984515c62843c7a358245fc6c7f4e6f717ee8f9c37ee6df907dbe67387d0011627b4f81ea7b0410d47a73dcc57a00961c79eed83c796de2c778bbf1df789c2ad678684b4e775fe21d770394487656ba3b7610422375ae762f758352767546e97a74c2d76b73fcdb2e6ffad4406ffad12e
  | 8, 5 => 0xf7e6f7f4f6318ff3f4062968ef56e089edc22ff3ec06ed34e9c11186e7d9c208e6b6c017e4fa4eb6e45009eddb9cc1d4da67937ed92f797bd7dd553cd6d9413cd64c5e49d422d79ed303e22ad2093797d0a04b2ccfa4cb5dcee4c0d7ce2f4783cdfdc547cd75390ecce12fcccb82b72ccb166e46cacc134fc74fc98cc5abd254c5a4c6f9c51ebd74c401c7bcc2838668c25b793ec068b8e9be9151c1bdfb7090bbec2fc5bb8c1028baf6b536b7f3667ab523ad4db270e6dfb0ba412eafb0ccd5ac0707d9aba72f48aa8f5ebaa9167427a7451c10a6cdad9ba6c36e48a5131d6fa390573ea35d48d6a2dc573ea1227608a0c06308a0580e3a9e57715f9d7dd3be
  | 8, 6 => 0xf9073b8f
  | 9, 0 => 0xf1b3c92fac905a35a71f529c9222e770904481bd6992b6f763e0daa35c4f4d0e475dbbe831caa44b227957f719d9378513753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x608804000000099100818000008005100001c532404301003880a824602000000010041800001320210000000000000050003cc202a6020000141100800002001c0918080000460402010023a2001460200000400488000000034201008001e65440301000000000000e000004005880000eca90201800015c264043000002c8c080602c943509101004008e32a201808011c1000a3018e992640808020076115100c04000000002081000000004010200238c202a6020047440048c040000000000018015c26440300
  | 1 => 0x688804000042440038c040064a1a84980800400280e301003802a81c6020000040048804000029a2010000000514402000003c20024602000010501080400808342018080195068403010000020880400004348d100c04008eb080a9808001e1000a301000008688040000364d8100c04004c9302018080195324403010023a64080602004350c100c04008688009180801d8424403010039a84080602000001a100800000b23220180801d832440301000002001c4000007840038c040000008091000010561015301
  | 2 => 0x39286080602000015110080000ea880091808011d310043010002c200246020041580154c04000b202201808011c068403010021a848806020005840028c0400caa1a201808000026440200003aa0d0806020005840038c040064b080a980801c936440301000004c8804100000148100800002001409180801011000a3010002c0d080602000000010042000e00aa091808000000040109000006c880400000000405880000ea88007180801c01540a301001926408060200000000000080000008071000000006804200
  | 3 => 0x2022002460200470c9100c0400e2a02201808011965440301000008a0804020000145010800008e9aa20180801d84344030100232c202a602004341a100c04000b192201808011d3244030100000ac88040000000400588040046880051808011d26440301002382a8086020075440028c04002022a051808011d1540430100000a808040000001951008040000232201008010d610153010033a03004602003241a100c04000002c201008011d6544030100000c202a4020071509010c04008a834201808000000040104
  | 4 => 0x24202000005503880400001b020100800000000410600000000082000000184324804000021a201008000006815201000004280840200000c5010804000030860900800003004020100000000802000000000000018000000000000000003650820100000200144020000000058404008c99264180801190684030100192200246020045440048c0400002b020100000dd25440301003828c8806020065501100c04008488005180800003140420000230c00aa60200474d8100c04008ca30201808001643440301
  | 5 => 0x8082a40200000c13008040000192641008000010002201000004c08040200000020488040000300829008000016402201000002a8244020000055404804000000002080800000540620100000000000080000000018400000001c091008000026440201000008081c402000005502880400002300a9008000060085201000000b19240200001844048040000014071008000000002100000000b008402000010d0088040000008091008000060055201000000301c40200000000000040000000090800000030440201
  | 6 => 0x4008040200000c8100804000002c86900800000080a20100000ca8084020000084010804000022a0210080000611092010000003004402000019500880400001aa201008000040412201000000502440200001081008040000000a4080000000100e201000000002c2000000109420804000000002082000006110d201000000b01c4020000000000020000021a05100800004150420100000409004020000004018804000019220100800000000e10000000820084020000109100804000022a20100800001000e201
  | 7 => 0x8c8aa4020000119320804000021a09100800002544020100000000802020000055008804000002a201008000006855201000002aa1a4020000041100804000019209100800002650c201000006c08040000001150488040000030031008000040440201000008608040200000160288040000080011000000051004200000002a9924020000055010804000011a07100800004240a201000000b00440200001150388040000000050800000005812201000006200840000000811008040000200201008000032404201
  | 8 => 0x22a202000000030040400000006408080000001091010000000202202000000021040400000008208080000001081010000000188202000000043440400000004a8808000000100101000000010220200000000184040000000608808000000055101000000010a2020000000038404000000082880800000010c101000000002a2020000000104404000000001080800000000a10100000648044020000115008804000002c809008000043509201000008080c402000010c100800000021a469008000040402201
  | 9 => 0x3544040000000648808000000080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x101a0c0482c08000502410000001c0c01000140803010000200
  | 6, 0 => 0x7878300e0287430040e038021b0d06422180085c2c010a85024140084c24110803c1e0e
  | 6, 1 => 0x188c0300f078bc5c2d008b01e2b150a446280c09c4c221289002010c08c44190c084401f
  | 6, 2 => 0x2003c7e181f08c080e0d0047a011403c783b1d0e43038020dc6c0e1a83c1e34008cc640f
  | 6, 3 => 0x118609c37240041e180c0409a010c130964a2483c30481b90c8e46228608843009088218
  | 6, 4 => 0xa060b65a2c960021a2b85c02042b0684c5502134080f0c860a8262991ca4510c1409e11
  | 6, 5 => 0x9194c86302010c46104950b65f0090454602a03c121825860be18079781e542e904b84f
  | 6, 6 => 0x2a1c0de11371a8366d020104c6c2a068d6010b860c8670c1a8ac693419c080113128c066
  | 6, 7 => 0x9d8020e3a8f030581b03c32540c1d0243a001a8e61a390040454301280804388040818
  | 6, 8 => 0x2060fc4e3e9f01c7b0706028260c04028370d1e8467921898f05e0a0984c0e25844ee5f
  | 6, 9 => 0x1d21074184183c300f1320822812d83c564e080e80880080901c1e12134fe040c060300f
  | 6, 10 => 0x45950e43a07010ba8a44a0510180c21cb66039174a8860c150a6181d12ca885259006667
  | 6, 11 => 0x4c3a2a234303a1b860a68c
  | 7, 0 => 0x4ba58309132860461831a3c30924a83d28180c060029300929249100a40c61847a383018
  | 7, 1 => 0x51a4cca18351a9446a07a84ca0123a813e9149a7926114e805389b4d26402010c2603018
  | 7, 2 => 0x488e8caab0c2a808a9540041e8949a9d421153060309b4983d4a0f08a90304a0783c300f
  | 7, 3 => 0x4d8683065008616aa2542d12218598d8c618592c430b0212bd5cad491a8829311ab15493
  | 7, 4 => 0x886124bc47af944935e80522185e29084184983926014daed7493522e570b749ad926a8
  | 7, 5 => 0xa4d8a9307b1186422123d3601250e980a43504584630c2a182b54d8e81e9308b001ebf
  | 7, 6 => 0x4d9299e180c15126936703c30b71d2c084cd6628996ca62804d4c9640058e0f08ac58c60
  | 7, 7 => 0x5092830d34e86030cf0c34830c46883c020f0700588113518d44a20c044d60f0c005a018
  | 7, 8 => 0xc03d26936bb381e935106008d600b5544c4698111ed40c24c3018521951e010c29c30ca
  | 7, 9 => 0x4780580a80c1a8241a4f80402182106034de6eb01b80f0d36db4184935402d96c0048465
  | 7, 10 => 0x4db901e0f08a6c1e180c289a2c35924cd2180c248024a31b8d32937106166e11d381be26
  | 7, 11 => 0x5124c1ecf4fa6d94930d2a1cac0650694aca0919494420c014300f00b2d26653198028a4
  | 7, 12 => 0x74ba1860108b4030110c315669361098d23a522c932930c39c0a180d398087302060300f
  | 7, 13 => 0x1d03c300107838741849ac874142523dd69f5224c3018752406c930c0612618498603092
  | 7, 14 => 0x5239084010c1e8460f49860026951038249376a4d849b5406874910c3b126c46018c6c0f
  | 7, 15 => 0x7883cc601499a830014980544181d068d26908838308f0c251e09b77bb944180c3041e91
  | 7, 16 => 0x8683001622e180d108bd494997a0051ca20c03c74180c33cd4f34d84982114eb29e411
  | 7, 17 => 0x35044220f783dc0205493d808bc0c2891e1813060300132b00ca8f498601e18488107454
  | 7, 18 => 0x48a4cca426c0601eb758061260f5418cd4187b03c30911b061f018352e526b077929aa01
  | 7, 19 => 0x678e9ae6a6023c94fc49aedf6fa2f3bd48657ca1150933506074934db216aa400a4c021a
  | 7, 20 => 0x5118cd2cf49950c69380a4c30015d401fe9a3506134260c3f808937ea4c84420c0612618
  | 7, 21 => 0x1d1941ebd0c40dce935e861749b08ae06c54009a522015910924424d950030200aa4d43a
  | 7, 22 => 0x82128d2f608a4ca8426f3e58a1849860c0930c060d4936085094a80898c7418752498011
  | 7, 23 => 0xc24cca260c2e1261a4dacc30cf48b78d4e713244d40160811e2c108b904d056b0603411
  | 7, 24 => 0x1799474185133d8a3330314341459a4c30f60706a0e3a08bc03004352cc083a720460c0e
  | 7, 25 => 0x697d909bc3a
  | 8, 0 => 0xc24430180780618a20c42d6aa20c244020f0c00594426503e14b5212883109078601f08
  | 8, 1 => 0x8a062261800bed248e7dc481f116524e20910c43c30cf6532a1c180c28830422103e1a18
  | 8, 2 => 0x48c5a28a22124522b548aa1f6a848c401e014fc3a10ca8ac3922a24742d229149a7d230b
  | 8, 3 => 0x8b861220148b101eca4944212188486122917dad41efb0783c30ca4f86136fb48bec3018
  | 8, 4 => 0x65060311c8703d94b548a8922a18dc22351948a453e010c00544918c4261c920c0613e8e
  | 8, 5 => 0x49439670a84c7a250985861264200bed22188ec2d4508653ed6b1007a4d94b37da443042
  | 8, 6 => 0x4fc419e9348bed1c919024a21097daa030ca078623b0e65328311f213ed94a88f8052709
  | 8, 7 => 0x5128a1b2148b1194b390c3084ca48b1214cf4906210924706002a2512c831080c4221291
  | 8, 8 => 0x6206145090c24610428da462afb4742d451c07a7c84916524a36918423922914da7df618
  | 8, 9 => 0x48c3a10917da8a129148a4d22920c23924b551311261848a39f6420c3ed9493473ed1c91
  | 8, 10 => 0x7da441e1848c413f10492d63b22489091c188933d22ca4face12a28944243087da7d449f
  | 8, 11 => 0x4fbec309f8fc4212fb67c7e129f4fa7d230948c42431c512888442212a122910c244848e
  | 8, 12 => 0x110
  | 9, 0 => 0x5128944a248a8944a251245449148a8944a2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 7 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 8 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 9 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 200 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 387 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 387 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 209 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 209 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920938458758948486358918758400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_111701__k11_aux

theorem PEqualNP.Outside.V_meta_111701__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458758948486358918758400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458758948486358918758400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111701__k11_aux.upper, PEqualNP.Outside.V_meta_111701__k11_aux.lower⟩
