import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128743__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xfcfc3c3cfcfc3c3cfcfc3c3cfcfc3c3cfcfc3c3cfcfc3c3cfcfc3c3cfcfc3c3c
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0x303c303c303c303c303c303c303c303c303c303c303c303c303c303c303c303c
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c101c
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xfcfc1c1cfcfc1c1cfcfc1c1cfcfc1c1cfcfc1c1cfcfc1c1cfcfc1c1cfcfc1c1c
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xeecc00cceecc00cceecc00cceecc00cceecc00cceecc00cceecc00cceecc00cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x50505050f0f0505050505050f0f0505050505050f0f0505050505050f0f05050
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfaf05050faf05050faf05050faf05050faf05050faf05050faf05050faf05050
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcfc303cfcfc303cfcfc303cfcfc303cfcfc303cfcfc303cfcfc303cfcfc303c
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfefc101cfefc101cfefc101cfefc101cfefc101cfefc101cfefc101cfefc101c
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5c5c1c1cfcfc1c1c5c5c1c1cfcfc1c1c5c5c1c1cfcfc1c1c5c5c1c1cfcfc1c1c
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x44cc00cceecc00cc44cc00cceecc00cc44cc00cceecc00cc44cc00cceecc00cc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x50505050faf0505050505050faf0505050505050faf0505050505050faf05050
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x545c101cfefc101c545c101cfefc101c545c101cfefc101c545c101cfefc101c
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (6, 2), (7, 3), (5, 4), (6, 4)]
def r1sG : List Nat := [0, 0, 1, 6, 7, 5, 6]
def r2sG : List Nat := [2, 4, 3, 2, 3, 4, 4]
def mpG : Nat := 0x7f
def pool6G : List Nat := [7726763737602]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x27d166b
  | 3, 0 => 0xd4bda944b9c4280cabe11ef2842da32b26eff1f41283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa033eeccaa0ff0ec
  | 0, 1 => 0x55
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x143314831473136315434323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x609fe58681fc78
  | 0, 1 => 0x4b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x188e9d287711d
  | 0, 1 => 0x6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (6, 2), (6, 4), (6, 22), (16, 18), (16, 20)]
def r1sG : List Nat := [0, 0, 6, 6, 6, 16, 16]
def r2sG : List Nat := [2, 4, 2, 4, 22, 18, 20]
def mpG : Nat := 0x7f
def pool6G : List Nat := [6622940365314]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee46287e8ce118cf1ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2ad00000a000a154000220022050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x669b84d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf803980e63
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d0b5c1aa5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_14

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 4, 5)] (by decide +kernel) (by decide +kernel) low_22

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (10, 2), (11, 3), (9, 25), (10, 26), (11, 27), (16, 18), (17, 19), (17, 25), (24, 25), (24, 26)]
def r1sG : List Nat := [0, 1, 10, 11, 9, 10, 11, 16, 17, 17, 24, 24]
def r2sG : List Nat := [2, 3, 2, 3, 25, 26, 27, 18, 19, 25, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057226754]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c06c35a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0e709ef75a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 4), (5, 4), (5, 21), (16, 20), (17, 21), (53, 21), (32, 36), (37, 36), (48, 52), (53, 52)]
def r1sG : List Nat := [0, 5, 5, 16, 17, 53, 32, 37, 48, 53]
def r2sG : List Nat := [4, 4, 21, 20, 21, 21, 36, 36, 52, 52]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [58502638994436]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000033000000330000c000c000c000c22002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8338a9ab6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf033cffc34
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_30 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (6, 2), (10, 2), (7, 3), (11, 3), (5, 4), (6, 4), (5, 21), (6, 22), (7, 23), (8, 12), (9, 25), (10, 26), (11, 27), (13, 12), (14, 12), (13, 29), (14, 30), (15, 31), (16, 18), (16, 20), (17, 19), (17, 21), (17, 25), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [0, 0, 1, 6, 10, 7, 11, 5, 6, 5, 6, 7, 8, 9, 10, 11, 13, 14, 13, 14, 15, 16, 16, 17, 17, 17, 24, 24, 24]
def r2sG : List Nat := [2, 4, 3, 2, 2, 3, 3, 4, 4, 21, 22, 23, 12, 25, 26, 27, 12, 12, 29, 30, 31, 18, 20, 19, 21, 25, 25, 26, 28]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | 6 => 3
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x89cee992
  | 4, 0 => 0xff497ce7faf638f4
  | 5, 0 => 0xcd39c9f0a031119c984c59ce7070cc491a37d5ef
  | 6, 0 => 0x974979bd599be9b224ae7990
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ffff0fff0eeeeeeeef0f0f0f0ccccccccffff0000fcfcfcfceee0eee0
  | 0, 1 => 0xff00ff000f0f0f0f33333333aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2615424034
  | 5, 0, 0 => 0x2b89a5261385264895264535243875
  | 6, 0, 0 => 0x2b1438602b38a50264385
  | 7, 0, 0 => 0x2b4385
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f00003f07fffe073fdff801f0fa800d66bc7f80000003f9ff001feff8
  | 0, 1 => 0xe0ff8287f83c15ffca650e395aae4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x50003efd7ffe09f79dcfb15f1f8245c663efff3b8033ffbffef1cee00
  | 0, 1 => 0xf0ff8003a8381f6e8e6704794aa64
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 5 => 12
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb9b421268b0a0cdd878547d75f342b3552b9fb644f673110351cf9702c86446527b9bfe12515df971f16380d1a79c0ee
  | 6, 0 => 0xc3e14ac6b762f0afb41bdfa3aacb8ff0a78f08148fd54a8762f72036564c935634b0cb8f258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x28d1004110000004000030610141102061000a1020000149101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x982765043210
  | 6, 0 => 0x61bab1b71a111b11a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (6, 2), (7, 3), (5, 4), (6, 4), (5, 21), (6, 22), (7, 23), (16, 18), (16, 20), (17, 19), (17, 21), (53, 21), (55, 23), (32, 34), (32, 36), (33, 35), (38, 34), (39, 35), (37, 36), (38, 36), (38, 54), (48, 50), (48, 52), (49, 51), (55, 51), (53, 52), (55, 54)]
def r1sG : List Nat := [0, 0, 1, 6, 7, 5, 6, 5, 6, 7, 16, 16, 17, 17, 53, 55, 32, 32, 33, 38, 39, 37, 38, 38, 48, 48, 49, 55, 53, 55]
def r2sG : List Nat := [2, 4, 3, 2, 3, 4, 4, 21, 22, 23, 18, 20, 19, 21, 21, 23, 34, 36, 35, 34, 35, 36, 36, 54, 50, 52, 51, 51, 52, 54]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 4
  | 5 => 148
  | 6 => 138
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4264efb643b16c8192967310d2cda10
  | 5, 0 => 0x6bd7b1e46511c490626d0b0861e1d24e5888469257e7a6255751e74e563f6954562535af559ef97f53f0547b533713764c6f4f4b4b0381e649841e57488a720145773634453857c8451f143f4464b83a41c21e98410986554100fbc13f8dbd3e3ecf93f53d3f326e3c442c4c3c3a983c3b692ddb39fd60763873aed837b7ac12341cc12c33dede7b329d73f3322b6e272f272bab2f0cf8062c912aec282aa735255711a224ddb310239705a71fc319631fb5d19e1e2da31e1d4c7a91115f919510f1d9f4103fbfaf0ddb20840d70d6920c8ccfdc0c0af4050bee6b3e0bd437990b6a539808f96f7a0705498006aaba0f045ab7b002d6e978021e5135015eb384
  | 5, 1 => 0xe4e2c678e0d7e443df2bdc80dc75d3b2dc660960dbcb44b2da5d6195d8cd4d32d8b3198dd814b4efd6128b22cff53c47cfe84ad8cefd3329ccc54961ca9b2298c9dd57eac437da08c376b731c02275dbbeb9e7bcbeb053acbe93cae5bc59d885ba2d6782b511d02cb0d41b38af06e65cadf650b7aa0d13c0a8b28696a60cc117a238d4d3a1ee787ea091896a95bb889d8f1cbef18e6426ae8e1e0c1c8de00f088afb1b2289953895897b04f0895e7c298434fe9f83e0d78380b7ab8b7fc51e8c7fa895c57ce5968a7c435b027c030c487b26855a77f4e05077ba877b779dfeb476f964a475d176d175640c54731f6d9f721678586fdc85f86f5b247a6eafe3d7
  | 5, 2 => 0xfe650e95fd4f631cfc792f15fa81412dfa74912cfa13ba24fa0b2f90f79fc622f75bdc30f595290ff544cc0bf48c33c8f483a934f2800696f2524168eda5f5ccea8dcaa7e9341ae9e59b5ebbe5812b16
  | 6, 0 => 0x6d1db9bc6d0386176beba39968111a2b634d9fb35b4308a258884692568436f953a251f44f577b814f3d47dc49a9e39049074e7a479e5ac5477f15a44587617844a985df44846250441b94133d7cca673d22f5d73cbba7903c7becc63aa3c6ac39f23b44355327d82b4844bd2afc17e62aa13bac284bd6bb236d2b7b2182bb76216887d11e286fb21b7dc532183709d617b2a16d161751111570480013d1ffbe13c0a56113a671bc11927a611093c78c1085cab81056e1ad0fa80a5c0f7a2c460ca1288b0c0af4050bee6b3e0a5e13fe0a1c195a09f08b5809b478de09493f8808a23677049f74ca0211824901e5f4470176ab7101505f720096414b00804d26
  | 6, 1 => 0xd47c4ea5d3e29ccbd1cd36f1d18f9ef8ca141635c7af0354c5095a34c1bbf05bbfb4eddebc67f6b4b9c2216cb842626ab8148454b19ce71bab07f9e6a82ef62ba6bd2373a6a2efcea542467ea3e41fb8a3c9ec13a0dd3c669e3895129ced096a9a1405af972756029661eed39519b07394214f829367956492b57b1f927f06f491484bc78f1cbef18f028b4c8e6426ae8e5b9c1a8dfb50e08ad5df288995389587e8588e87ac813386d07320856379f1854ca4e88544b8f7811e803b80acfaac7fefaa6e7fbd10297fb17ead7ee32e967dc654b37cd87af27ca93c367c80eb0079ebcb4579d197a072e36d2472908bda701bb13c700a69696ed249926d263ee7
  | 6, 2 => 0xff3c613efc89fbedfa5cabccf8c743faf7d9c7c4ece08e9de0127d14d7dd32b9d7555260d6128b22
  | 7, 0 => 0xfc6186b5ef93752cd8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d18c2a344e54055a682932dee327b801ee2659db28236d2b7b2352f7d6199d117211927a6110d1578a0322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0cc00cc00cc00ccaa00aa000000a00000f0000000f0ff000000ff0000fc00fc00fc00fce000e000e000e0aa00aa00000000
  | 0, 1 => 0xf000f000f000fff00ff000f000ff0000000f00000ff000000ff000fff00ff00000000c300c300c300c3aa00aa00aa00aaff001100ff0011
  | 0, 2 => 0xff00ffff00ff0000000faf00af00af00af0000ff000000ffff000f00ff000ff000f00000000000000000f000f033003300330033
  | 0, 3 => 0xee00ee00ee00eeff000f000000005500550055005550005000500050c000c000c000c0a000a000a000a0fa000000fa0000af00af00000000
  | 0, 4 => 0xff000000000000af00af000f000ffc000000fc0000ae00ae00ae00aeff00ff000000f0ff00ff00050005ff000c00ff000c55005000550050
  | 0, 5 => 0xff00ff00500050ff00ff000c000caa00a000aa00a0ff00ff00110011ee000000ee0000ff00ff00030003a800a800a800a8f000c000f000c0
  | 0, 6 => 0xff00ff0000003311001100110011fc00fc0000000000000000fc00fc0000ee000000ee03000300030003ff000300ff0003ff000f000f000f
  | 0, 7 => 0xfa000000fafc00ec00fc00ecab00ab00ab00ab54005400540054aa00aa00af00afff000500ff0005cf00cf00cf00cf0c000c000c000c
  | 0, 8 => 0xfa00fa00fa00fa30003000300030ff00f000ff00f0f000a000f000a0aa00af00aa00af0000fc000000fcea00ea00ea00eaff00ff00000055
  | 0, 9 => 0xff00aa00ff00aaff00fc00ff00fcff00ff00cc00ccff00ee00ff00ee05000500050005ff00ff00fc00fcff00ff00c000c0ff00cc00ff00cc
  | 0, 10 => 0xf0000000f000055000000550000330000003300000000330033000000000f000ffe00fe00fe00feff00c000ff00c0ff00ff00f000f0
  | 0, 11 => 0xf000f000c000c0ff00fa00ff00fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x160c5094101c30040e18284406080804
  | 5, 0, 0 => 0x62480f2ea2c3091e1145990e2482830e18a985162480f28a2c1870c5547030c247a8e0e1849450618a8f2ea581870c2545862a3ca2930e483095061848f22a2c689203d47071a184a8b181c3095
  | 5, 0, 1 => 0x461c30908a881870c2541823624028b421848f5160c31c1ea2c386385145930c747a8b061c3205161c68638a0c1073e01499e0c247a8b2618d0f516643091ea2c182367545830e70828b0608d9a5
  | 5, 0, 2 => 0x161d58920aa81870c2545823624a28b061d4905164c4901ea389870c25498612007a8b06094095269c38612a0c909203d41864c247a8b2618a8f5160869b12a2c125362545830c907a832418a8f5
  | 5, 0, 3 => 0x61c08600a2c1865a3d47030c747a8b4a1c31a5164c38612a4c3091e5d45ab0c247a8b061948f5161c32928a38186343d57030c247a8b061d6905161c68652a2d2870ca541823624baac061c3095
  | 5, 0, 4 => 0x1c343091ea0c38612d141873e00828b0e184b35160cd8964a2d8870c2545830e54828e062480f5061c31500a0c112362541a712407ab0061848f51c0c3151ea0d3862a3d57830e18e28b4a1c31d5
  | 5, 0, 5 => 0x164c38634a0c38600d9458304044a8b4a1848f5160c4901ea381870c25419f0c007a830e18a9750618a981ea2c1862a3d45870c54a28e0c24794526483091ea2d287124141826a6c4a8b0e343155
  | 5, 0, 6 => 0x160c3867aa2c987124149870c24028b061c33c5061c32612a2c9870c5547130c247a934e1848f5061c9062aa2c1870ced45ba0e184a8b261c31d5069c11b12a2c1b912e15b830e184a933c1c3095
  | 5, 0, 7 => 0x1c0c3863aa2c686343d4187821802836a1848f5161c31a08a2c38d3a4149870c24ba8b066880f5161cd1028a381870c6945930c247ac0061c3095161c3097ea2c38d344145837c1c4a836a1c4905
  | 5, 0, 8 => 0x161c30984a381871241418900407a8b101c30951618e8f28ac01870c2545832a407a8e061c31550618a801ea0c389204541a70e18aa8b1a18e8f51618d0f28a2c3863a1145833a407a8b0e748145
  | 5, 0, 9 => 0x161c49008a2c6862a3d45830e1a1a8b0608da95
  | 6, 0, 0 => 0x69c3863625800b061c31550038186123d45830e18a896161c686123d85c70e343096000d386123d45c8061c31a617141870c698583041c3296160c389203d85838e1c4906160c386131981870c2400f617141870cb585830f103096
  | 6, 0, 1 => 0x161cf86125185830e184cb6160c1070c6981870c247976161c69f0c2585c8061c31d617141870c7585870c247946160e386123d85c70e184946002c187124140030e7c3005942c1870c25a48b061c3096160c39f124181a70e184906
  | 6, 0, 2 => 0x9a2c18712418187241848f616092870c258583041c49061720186123d81820e1848061714186123d8583041cd8961c2c186123d85830e184b661720187124185cc061c3096171418712418583041c31d6002c186123d45833e1848f6
  | 6, 0, 3 => 0x2c186343d400b0e18d145173c1871241800b061ce905002c38d0c69400b061cd105002c9870c25668b061848f60608386125d8583041848f61608386125185ce061c3096164c386123d8583721848f6164c1870c2585820e343096
  | 6, 0, 4 => 0x6083920c2585d1061c3096160c3863a4187030e1848f6173c186123d85830e18d9d6069c386123d80030e240105002c1863a3d400b0e18e945160c386344185830f043096002c38d0c7545830e18d9a6a02c187124185830e248466
  | 6, 0, 5 => 0x61c31b1201800b062480f5002c3892051400e061c3095000c309003d45830c247b860609a870c25800b0618a8f5160c315123d85830e184d46000c386124545830e184d36002c38d124145830e184b26160e9070c25a80b061848f6
  | 6, 0, 6 => 0x160c309203d85870c248146000c3091e5d45830c6c48f6161c31b1251800b0c247945160c3a80c2585871a184906161c6863625800b1a1848f5160c386123d85830e184d56061c309004180030e248175002c386121145c7321c3096
  | 6, 0, 7 => 0x61c906362585c806083896160c1070c258003241848f5160c3b90c25800b0608d895164c186123d85830e184d76000c3921241470b061c3096160c38613598583041cf896069c1070c25800b061c31c5061c309205d81870c6c4976
  | 6, 0, 8 => 0x160c3810c2585830e18a8f6160c3d90c2585d8061c3096000d387124145830e18e8f6160c386343d85873eac3096061c9061241800b261848f5
  | 7, 0, 0 => 0x2c1870c2545830e7c3096160c386123d85838e1c3096000d3870c2540030e483095160c386124180030e184975160c3863625800b061848f5002c3861251400b0e343095002c187124140030e184805a02c1870c2585cf061c3096
  | 7, 0, 1 => 0x2c1870c75400b061c31a59a2c1870c258583041c309617201870c2585c5061c3096
  | 8, 0, 0 => 0xb061c3095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3e30fe28d88358f0d30ac00f803f8fc03f0038f8c3f8e3e30fe3c34c000
  | 0, 1 => 0x1c1cf01fffffc07e0030003f00fc07ffff0002fdfbf5ff0d3cad3f03fc03
  | 0, 2 => 0xfffffffc007fcdffadc0ff03fffc1ff01f8f8c00000000fe17277ca7
  | 0, 3 => 0xf3f3cff3f07c0000f2c352c0c80148a3620d63830c2b0f003c003f37c000
  | 0, 4 => 0xfc030003f37fc07e0030003c34f2b4ffff0fe3fffcc03fc03f0003c80d48
  | 0, 5 => 0xffff0523fffc000f0c3cac3fffcc03f003c003ffffc07e0c30ac38d8c358
  | 0, 6 => 0xffff029c3030c03e3e3000000003f803f00ff07073c07fc1ff01ff07fc07
  | 0, 7 => 0x3f00ff38f8c3f8fcdffadc0c80148f0d3fadff03fc03bf7efd7c0000000
  | 0, 8 => 0xf3f3cff102040a0ffe3ffe3830c2b0f0dfcadc0f803f8f3f3cff3fffc14b
  | 0, 9 => 0xfcd3fad3ff8fff8ffff0d63ffcfffc0c0c300ffffc3f8ffff0d63fd8ff58
  | 0, 10 => 0x1c001c0cb014b009c029c0003ca70000f01fcfcf3fcff63fd63fffc3f8
  | 0, 11 => 0xe3e30d63ffcfffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcb8baf8ad9d971d305000000620062fe03fe03fffffff82038e00c140000
  | 0, 1 => 0x34745077fff141dca03ae03f80ff9dfffc000208083003053ca53fe2ffe2
  | 0, 2 => 0x3fffffff001d3477da7407f007ffe77fe772e200000003af8926268e2
  | 0, 3 => 0xb677de77f9d0000cfac35af2e2096282020c00000e280fa03ee00d1d0000
  | 0, 4 => 0xfe000000d1d141dfe03fe00d1df69dfffc018bfff0409fe77fe773e20d62
  | 0, 5 => 0xfffc258bfff141d3003ca03fff0862b603de03fff00003053ca53280eb80
  | 0, 6 => 0xfffc01892620862fffc0000000ffff007400740000000fe03fe03f9d141d
  | 0, 7 => 0x1d801dbf9dff9d3053ca533eb0d6b3053da77f89ff89b6765c74d1d141d
  | 0, 8 => 0xfbdbefd926268e2ff8bff8b280eb803077ca7407f007fb253ce53fff006b
  | 0, 9 => 0xfe53fe53ffffffffffe5c77f9dff9d04241027ffffffffffe0c03f9dff9d
  | 0, 10 => 0x74007406b006b0188018800068e200005077ffffffffe03fe03fffebe2
  | 0, 11 => 0xcb8a0c03ff6fff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 256
  | 6 => 355
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf65a903ee89e5ceed613dc37c28644c29575b2a539609a07
  | 5, 0 => 0x3d24fec93b8f843d39e55ccf390a903a37fbc292356a32e53372021e336f186530b35e6230992abd304074ec302641472c3c7eb12b66a2db29b4d323280e3ec227f40b1d27b801ee26e3445926705ae3265d721224d30e0824c6ddc124b46923236d2b7b2352f7d622b257691ff852aa1e65c3d21e3e24b91b402d391b25f9941a631cec1a46a9e7199d117218fc71051831440d17e6579a17b9423b1635af2f16338da8148a96221483df7711927a611170133010d7a64f10d1578a0e1da1900bcbad050ab1561109b478de09679da609657c1f08886bd207b5cdee0721bfeb0440840b03b87178033abe290246cc450215c6a101c0fc5701a6c8b2015ba87a
  | 5, 1 => 0x89993957872489c986d7984186d07320854ca4e8844df2138436b7c7831fb4ac829a1c3981f9508681e87bc27d6ea3657cc9b6c57c80eb007c285e9f79ebcb457549d8af712742f970f1a60070d17802700dcaa86d1db9bc6d1b9dcc6b93f24b6b3d3de669788b91693ad1dd68dd249b68111a2b6798c319603318a8601635005fc4b3415fbf5a985eeb8f225b4308a25aedabc05acab1905a8a3fc75878d24c5608d62754055a685365071f52bebc644f06fbbf4effafe34e58678e4e3b83e64e1f9a374bc00de94b37641b4af737b14a37500148af5d5348447cd3482bf3d147e9cce546ef79194578ba8f4549c97f4478835f43a39563418a560540d7ee9c
  | 5, 2 => 0xcdad1f8bcc38d61ecc1ea279c9fdb87cc92a959fc7ff248fc7af0354c653b78ac6317941c5741175c346c10dc302ff1fc281578ac268bc15c1b8699dc1232a40c0912a16bfb4eddebf2a503dbefc7227bcc8d86fbaba839cba5e2504b6247375b5c39720b59c0c79b56a2eecb3529809b19ce71bb1284e05af5dab68aa6e0a29a9fff9b7a89c1d63a748c978a6a8f265a5e2e6eba5b6ab3ea542467ea3e8e606a28eb24fa177e6efa0dd3c669c2b0b5f9bd98b619a065f109893590f97e4347e9797688c9727560294ce414b9474cd53940885de9367956492b57b1f91bdccfb90b401358f028b4c8ea467df8e5b9c1a8e03d8778c2a344e8aad5a7b8a2849c8
  | 5, 3 => 0xff742561ff59f1bcff419536ff276191fe789170fda3ebbefc6186b5fbc0e648fba6b2a3fa8a9da7f9f0fbebf96e662cf8d6a4f7f7f0e24ef7d9c7c4f795a6d9f5a40b58f5717b2df4fce08ff4e43a9bf3676170f3577826f1f0cc3ff141aa86f03b1587efe64b3def93752ceef2d4bfeed8a11aed997447ed66e41cea623ca5ea61a559e9e6352ee91e897be9051274e7ceb94ee79e3ee7e793b512e689669de522bab6e4da3be4e28bf070e119dee7e0ac5641e085f5a2dd4f12eadd1823a5dc5ba00ddc37c1bbd9f00b22d8b524c4d8a1bf30d886f43fd80c2a5bd72a615ad3cdd285d3b39ee0d2ff8acad2a5b9a9d18f9ef8d139ec44d0810161cdf13bc9
  | 6, 0 => 0x2f7892332ce3c5992b02e9f02a8721e62a28e49a29e018d52932dee3291eadd527b801ee26f831bc2659db2825dd97ca25cd91e925046dbf2485f8792352f7d622aa80aa21ce839f219efe1220430dda1c43f5f21c0f70781bda94ab1b3fc826199d11721831440d180b7bd4177d485b16ea88c3153da8bc14a6b234145f961312c3ee3b12c3ea3912bc9db91249c6e8111a234f10d1578a10aca41e10710c500ffabc5e0ee6e7850ed4e76f0e9757710e50dca60c29fa380b0410e40ac26e5a09fa3b3c099a45390893e0840728131f066ea6de05d03a1d0544f158046f0bf6046d0e89045e373203f2196303de92950322b61c02524f200124d170003c1023
  | 6, 1 => 0x63cc237f63069edd61a0bfac60769a71602887c15fd736de5f12804e5eeb8f225d0008a45c3ee5cd5bfa55295b32eab85acf0d6c5a81e5cb59a155e65996289b58d505c456baafed566a035456438df555bbd1f4551d18f75496adee5468cfd854055a685246f92352446ec5521aea634eae918e4cd3445d4cb41cf04bfae1204a74dfff49ec9e644973cb5a47cf14f8459eca234578ba8f453cea0944608fe24458d44e43e86308416dcc4a40c6c3393f1df3553f020b743ed527903e9797923e5066413d69cb3e3d08c2323c61b9213b01036f396baf113839529037f33d3e37b848e4375c925536a95e2935c8537934574b443352dbce32abd2bd31d366d8
  | 6, 2 => 0x861e251484f7d11f84d010b8848b82118436b7c782112b2682092a6e81e9e0d181b750a68092c7077fcce0a17fc5eb4d7e36a1b87df95a5e7dac210e7d3837877cb261947c89c1b17c7dae347be4219c7a847ae57a37419579c3580e783eeb3e7824b79977729bff76dce0a375a9ceb274e14ff774c71c5274b37831744373fa742a57f473f63aaa738251237325903172c2b7ec7168902f704b57ba6fbbb0286edab9be6e6ed1356e2182756e1126bb6e01e2966de3f2776ddf7d246dbb24c46d141bb36cf22bba6cd760c96c5436476b7acde46b70d9b56b56a6106b454bb36b2a80c26b1135ee6adaf0ae68c866b267d0cec2674ff75466643a2465a3174d
  | 6, 3 => 0xb81aba69b6b65401b437223bb32919d2b30c18cdb2b6305cb28f5217b2148ce0b1815d03b14e5d99b1452999b0102358afedb0d7afbb20acaeadde77ae5e83a0ac3a71beabad67c5ab525bfcaa84bb06aa83fa32a96ded2ca8d71a2ba5e2e6eba5dffeaaa538f599a52812d9a3f876e6a26e0e1aa22b8d0ea2103d09a1722eea9f72e8ab9f6c60359db5e8a99cd8d85c9c0908a29b722c759adf2fac9adb30cf990c6155963660d1941ee1eb92096e9e91225c2090aa027290217cb18ffb421a8fd40b788f79c49e8f1300818e4168758e111e238d2711818cef5f288c5f2bff8c2a344e8bf2a1508bb6e1da8a68fb878a3fc4498a2394ca871c65e6863cd907
  | 6, 4 => 0xe2ec55e1e2a8d418e28bf070e25e28a0e1dbacfce114841ce0fbf411e0ba0062e0b8d214dfe6ef12df4f67d6de1e2226dd1e0fa6dbfaeb30db307044d9d115ebd9c7a2bed90ff314d8f9f269d8b524c4d887ca38d797c291d70844bdd5dac28fd495aacbd42de288d3806238d3461684d33328e8d32be2dfd1756b53d12b9335d0205544cf4fe8d5ce35c959cc3a6601cbb9b8afcadca862cac97e54ca21c25cc975fc7bc8be71d0c7bf84efc5933e73c53e9485c1ead472c1d0a0cdc1975700c16b656ac06c3a65bfb70f65bf98b147bf413fccbef1a836be98f3a0be4f6e8cbe053fadbdf6ae64bde63789bcf75aecbc5f6c20bc45387bba2e0454ba154586
  | 6, 5 => 0xffe45ed5ff936efeff793b59ff1c5b1cfea998f5fc6186b5fc39995ffb295814fab4a6aefa846335fa7716b0f891144bf7570b67f5c354f5f51c34d2f365db08f150752eeff69d78ef93752ceedb2de7ede69525edb8bde4eda90527ecf14e68ecb5009bec090fb3ebabc705eb919360e96d8581e96a037fe7eb93b5e7878000e6835d86e5da9ff9e55b1352
  | 7, 0 => 0xfab4a6aef7570b67f150752eede69525ba2e045482092a6e6e21827567d0cec255bbd1f444608fe23ed527901249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x32040c00c11030000840c000e1030020040c00000020020040000081010010440c00021010001840c00841000002840c00021000001840400000010000000c000a10000200404000a101001044040000000000184031408201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8310820
  | 5, 0 => 0x221044082e521cd624e922d65524a9420e2204c5
  | 5, 1 => 0x4912e79849098262a52131d8c705e25a08453026
  | 5, 2 => 0x408ea7084b11c22391492908c79c88128e418948
  | 5, 3 => 0x4104748c48510244b58149c89506097898750824
  | 5, 4 => 0x688eb3896d5a88792122191a1135026a48b19cf1
  | 5, 5 => 0x404cc3ae48504eb231455b44241d4d5c44113564
  | 5, 6 => 0x2288b4294c605016344a41d225242d099485a04e
  | 5, 7 => 0x982642041321216b1ab630813b1924a84132946
  | 6, 0 => 0x41cc839eb2a084291c4c9210811ce8388f33c842
  | 6, 1 => 0x12048422473924d11c48108f2149074204710907
  | 6, 2 => 0x388ee91d0711d08388ef39d0829cf259ce712107
  | 6, 3 => 0x3a98b11dc7920a73884a109023a84239ca238902
  | 6, 4 => 0x1210838902230479084840907384c21304e38942
  | 6, 5 => 0x21ce8108e23a0471250838842508413211209849
  | 6, 6 => 0x44c48122b6109124084821d0899ce13c908120f2
  | 6, 7 => 0xba0e238ae7148ed99d02aa24d120474210242027
  | 6, 8 => 0x3d4e29dc42ba10212e926a1083a10241ce25d0e8
  | 6, 9 => 0x389086204210a47124ea408e2aa0424092b15107
  | 6, 10 => 0x4084768a4241ee244842409a238901308e810844
  | 6, 11 => 0x2174
  | 7, 0 => 0x42408e7120e73a048
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 148 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 148 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 138 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (10, 2), (11, 3), (9, 25), (10, 26), (11, 27), (16, 18), (17, 19), (17, 25), (24, 25), (24, 26), (57, 25), (59, 27), (32, 34), (33, 35), (42, 34), (43, 35), (42, 58), (48, 50), (49, 51), (59, 51), (56, 58), (59, 58)]
def r1sG : List Nat := [0, 1, 10, 11, 9, 10, 11, 16, 17, 17, 24, 24, 57, 59, 32, 33, 42, 43, 42, 48, 49, 59, 56, 59]
def r2sG : List Nat := [2, 3, 2, 3, 25, 26, 27, 18, 19, 25, 25, 26, 25, 27, 34, 35, 34, 35, 58, 50, 51, 51, 58, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 102
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x198f3ad4
  | 4, 0 => 0xfe6490cdf6067b53cf7cded1b5bb0a9093b6114c76ac8b7f74f0029c447d415f200e19f20b9c5ef0
  | 5, 0 => 0x938c1a479113e5438e23c44988352f618823e42e82d368a17cb1d5ec7c729c91795292f67925c81c777c7dbb76951acf730a829272b8b3547263318a702d51cb7025b56a6e9b4a636c283c9c6b3e2fe96a1c970c670f24d1670c46a4641c84cb620001ae610c0dc460d437a7608556705e51666f5dc1e8d85c6d5b055bf39d3a5bafac8c56eb0cc355c1b3dc539e384e518fca97511efd44501afa8a500516034d82f2c449dda643480b13b744c40fa4400634443cfef8d33cee81e53a411201344e528932f551bc3221364631a80ded2f4793972ce36e242395a0e321c98ad11fad09d71c2b91e0192361bb175753110f63a6900ef458310323eb3002b60a5f
  | 5, 1 => 0xfeea19d2fe84211afa257a09f0dd32ccf051ad01ee31682cec490353e96cc863e80b1283e4fac21be1f31a5addc13115ddb676d6dd2e7a91dc3fe1e6dc3bea1ad91c4c91d8fc914cd88f1b14d0fd7416cf7e460ec9dd96dcc91fe863c7a7fedac64a0e62c45b489ac3c83a5dc1458dd3bb78fa15b71e5a6cb6b45a4cb0e3cd33ad04a6caa576a76fa3985895a1e300c5a15526b79a34f06a
  | 6, 0 => 0xff8168a2ff13f26af051ad01ebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62b23cce00a967b509a1841c5a9d544d899545ce889374a8b29113e5437d6da2187c729c917a230fa4771306257407ca1a6ecbae435bafac8c56eb0cc343cbfcf33d562263104786800f0260ba0d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a00000000f0f00000f0f0000f0f0f0f00000000a000a000a000a000000f0000000f00f0f0f0f00000f0fc0c0c0c0c0c0c0ca000f000a000f00
  | 0, 1 => 0xf0f000f0f0f000fa0a0f0f0a0a0f0fe0c0e0c0e0c0e0ca000a0000000000f000f000f000f00a0a0f0f00000f0fa0a0a0a0a0a0a0ae000e000e000e00
  | 0, 2 => 0x30303030303030300f000f000f000fa080a080a080a08f0f000000000000f000f0000000000f0000000f000000e0e00000e0e00000000f0f00000f0f
  | 0, 3 => 0xf000f00f0c00000f0c0000a0a00000a0a0000a0a000000000000f0f0f0f000f000f00000000f0f0f0ff0f00000f000000505050505050505
  | 0, 4 => 0x505000005050000f0a00000f0a0000a0000000a000000a0a0a0a0a0a0000c000c000c000c00a0a0a000a0a0a00500050005000500f0f0f000f0f0f00
  | 0, 5 => 0xf0f0c0c0f0f0c0cc0c00000c0c0000a0a08080a0a08085050f0f05050f0f50f050f050f050fa0f0a0f0a0f0a0ff000c000f000c00f0f0a0a0f0f0a0a
  | 0, 6 => 0xf0a0f0a0f0a0f0af0c0f0c0f0c0f0ce0e0e0e0e0e0e0e00f0f0f000f0f0fa0a0a0a0a000a00f00000000000000f0f0f0f0505050500000000a0a0a0a
  | 0, 7 => 0xf0f0f0f0f000f00f0f0f0f0c0c0c0cf0f0f0f0a0a0a0af0f0f0f0f0f000080808080808080800000000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x2d10474141010418b347414f044408b04e418b34c42c12894188047414604041411034
  | 5, 0, 0 => 0x181247595b181256514b0490d452c95d0518b05869452c11105194049594564b04952d20491d4518b61751462cd25464c125651462c155542d204950862c1254b4d20495
  | 5, 0, 1 => 0x1462c95d4518b044518b4c161451818c45146058594518b062518b05d694518b061516018111462c125f514b441254b04941a515e2c1254518b757514b48161462c175c5
  | 5, 0, 2 => 0x1462c1b54518b06c51462c1ad4b4c1250514606a59451a904951412564145a0b05d51942c1614518b34451462c19d4598b049514f04959452d205d51462c1954518b0645
  | 5, 0, 3 => 0x18b04775451812565146201254b0491d05c462c1614650b05d518b049c1452d2049516f2ee25454818c9550b04941462d305d516048125462c11d8514605d59452c13905
  | 5, 0, 4 => 0x14b4895d7118b049514b05d41452d2044518bd411d452c1274518b257694518b073518b044695b18b04952d2c8125452c161051462c45d452c1b9d518b044314518b04e5
  | 5, 0, 5 => 0x1462f5e54650b04451462c1a9452c1250518b4c95d451895d6518b049e1462d3044514f2c1254b48125a508b04941451811165146dc111451b68c951462c161452d20655
  | 5, 0, 6 => 0x18b2475d45481256518b047114604959a51462c1754650b2575
  | 6, 0, 0 => 0x62d30495ec518b0496005181256516818b04960052d204951462c18c961462d2049616018b04960062c125a500518b257500518b04451462c124461462c12576e8518b049600518b04951462f50496
  | 6, 0, 1 => 0x1462c12566146dcb049600518b05d5f4518b04960052c125051462c125061462c125d600518b05851462c127961462c125861462c1b896146d8b04960062c1247516f18b049600650b0495f0518b0496
  | 7, 0, 0 => 0x518b0495
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb2b000f83f80fff000a2305807007cfff07fa7206ca7307c
  | 0, 1 => 0xf8ff83b7f37fa7307ca23000e73c7cb7f07fb2b35aa7307c
  | 0, 2 => 0x58df9318c383a23058f83000e73000e03c00b0330007c07f
  | 0, 3 => 0xc7ce03c00b03300b03000fff383000ffff83c004d4ca5
  | 0, 4 => 0x480c80f03f00a03000b2b300a7206cb23358450c24ff3ffc
  | 0, 5 => 0xff3feca02000b233484fccff5dcfa7baf3dbe73c6cfabfda
  | 0, 6 => 0xf7bf7ee73c7cb7b37e1fc3ffb2b058e03000fffca500035a
  | 0, 7 => 0xfffc7cfff06cfff35affff80a22048000f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x328000fc3ff0ffc000003650000000ffc00fffe9ef003650
  | 0, 1 => 0xffffff33f75fffffff000000c43e7033c00f32b75ac43e70
  | 0, 2 => 0x16103bc18f32b75afc0000c40000c43e70fc3ff003c00f
  | 0, 3 => 0x3e70fc3ff0303750300000ffc18f003ffffc3e70cd48a5
  | 0, 4 => 0xcc08a0f43f7000365032b750c42860303750c40820fc3ff0
  | 0, 5 => 0xfffffffc29e032b75acfc8afffc9af3bf7dfc43e70febffa
  | 0, 6 => 0xf6bf7affffffffffff3bc18f32b650c40000ffc8a500375a
  | 0, 7 => 0xfffe70ffe9effff75afffff032a14a003ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 62 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 62 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 62 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 22
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xecb908c5eb76522fe5ece2a2e13f0746b23cce00a828d88ca1841c5a9545ce8874bf188e6ecbae43596c7aae58f1c5ba56370fcf4d507cb849ce25c83f946af338c9eb162eb3dbda23a41a830f0260ba0387678201e47fac
  | 6, 0 => 0x89a9dbc078f12a1a6cb2dc48638b81de4638bc03
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 102 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 102 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (5, 4), (5, 21), (8, 12), (9, 25), (13, 12), (13, 29), (16, 20), (17, 21), (17, 25), (53, 21), (24, 25), (24, 28), (57, 25), (61, 29), (32, 36), (37, 36), (40, 44), (45, 44), (48, 52), (53, 52), (56, 60), (61, 60)]
def r1sG : List Nat := [0, 5, 5, 8, 9, 13, 13, 16, 17, 17, 53, 24, 24, 57, 61, 32, 37, 40, 45, 48, 53, 56, 61]
def r2sG : List Nat := [4, 4, 21, 12, 25, 12, 29, 20, 21, 25, 21, 25, 28, 25, 29, 36, 36, 44, 44, 52, 52, 60, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [67333225972740]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb7caeec08a3220a94d9aac59
  | 5, 0 => 0xed0bf776e3c1d732e335c3d3788d02850b22c608
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0002220222022202220cccccccc00000003330000033300000cccccccc0000cccf300330033003300c0c0c0c0c0c0c0c2222222222222222
  | 0, 1 => 0x222200002222000044444444444444443030303030303030000cccc0000cccf330333033303330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x571645410432104
  | 5, 0, 0 => 0x5210c55721b55720a5521095578105
  | 6, 0, 0 => 0x572105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0ff015591dbff200707c00ffc8ff99e1e2aa233556776
  | 0, 1 => 0x506700553112aaee643c03ff77c7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ffa801bd53fc000787fd4ff005799e9e3feaf7806f54
  | 0, 1 => 0x6f54ff215600a8403c015ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5eee4dad56418a1c927feb7782e51cd755479d4653667d830ead9671c168bed1010b7e4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x171
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (6, 2), (10, 2), (7, 3), (11, 3), (5, 4), (6, 4), (5, 21), (6, 22), (7, 23), (8, 12), (9, 25), (10, 26), (11, 27), (13, 12), (14, 12), (13, 29), (14, 30), (15, 31), (16, 18), (16, 20), (17, 19), (17, 21), (17, 25), (53, 21), (55, 23), (24, 25), (24, 26), (24, 28), (57, 25), (59, 27), (61, 29), (63, 31), (32, 34), (32, 36), (33, 35), (38, 34), (42, 34), (39, 35), (43, 35), (37, 36), (38, 36), (38, 54), (40, 44), (42, 58), (45, 44), (46, 44), (46, 62), (48, 50), (48, 52), (49, 51), (55, 51), (59, 51), (53, 52), (55, 54), (56, 58), (56, 60), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 0, 1, 6, 10, 7, 11, 5, 6, 5, 6, 7, 8, 9, 10, 11, 13, 14, 13, 14, 15, 16, 16, 17, 17, 17, 53, 55, 24, 24, 24, 57, 59, 61, 63, 32, 32, 33, 38, 42, 39, 43, 37, 38, 38, 40, 42, 45, 46, 46, 48, 48, 49, 55, 59, 53, 55, 56, 56, 59, 61, 63]
def r2sG : List Nat := [2, 4, 3, 2, 2, 3, 3, 4, 4, 21, 22, 23, 12, 25, 26, 27, 12, 12, 29, 30, 31, 18, 20, 19, 21, 25, 21, 23, 25, 26, 28, 25, 27, 29, 31, 34, 36, 35, 34, 34, 35, 35, 36, 36, 54, 44, 58, 44, 44, 62, 50, 52, 51, 51, 51, 52, 54, 58, 60, 58, 60, 62]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 18
  | 5 => 162
  | 6 => 835
  | 7 => 728
  | 8 => 213
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdbb4a06232ce8a5c
  | 4, 0 => 0xfb293af5f84d3da5f3e520f8de23eca2cb25c287bb924ea1b75d98c18f35ee1c84469a0a6512db826386dd5e6043aec741d4088b3c7dba6329a35c6b1cdc0fc8135c8e41108a9bb6
  | 5, 0 => 0x4f5a68bc4f2ddfd04d59fbff4b8338924705571043b597bc43b24d9d42f904a5410a350540dac48d400b035b3fd156873c7e4d143c5aa0f037142bb9368b81d43526a067350496a234e59b083303be302fe015982e0bdea72deefe472d60f1f52d2338f92b179281285da420283c75a326b4894126aac49a262cf16c2577c24525032f532473b90f241176e12107e5b820188e3e200800301f70ba5d1f314d9a1ede97f31d25d75c1cdc0fc81bb8323a1a62c7da18e1b2a817b146761719440e14347dc313c4fc8111979d671041e5950ed851900e21e4620d6ada2b0cf40ad40acf53f40a3ff0ba0910591008d5a86f07a45107072d7fa8061483b904d86afc
  | 5, 1 => 0xc3193c3fc10cc8c8bdddb7ffb4ff36e2b3c14cdfb2c3e2b1b11f9b36ae9a9c3aae326ad0abce8b5faa410091a73d0a28a16b1e2d9e2e42b89c18717a9a1ce7c49590c7b99519aa1b94ea7c41948d64558d92cf948c99d9de890f5a548841cf1587c0f21586eeb45485bd7a3684b518ce8363aef281db59cb81ab78c580a8a4d0801f7aa17fb8495a7eeb37bb7cdc4c0a7c2fae6978e061be77cb72c4779cb2c0736fb30271ec06bd6d9362376ca6c0ab6c19151b6bcedebf65e3964162b2fb076201fe68611e6ad6601a5a79601080345fc7a1095eeddca25e986eca5dd702915a7f29a85765150a56c9df51568e694554f5a86052526120502fba404f6363c1
  | 5, 2 => 0xfb7ecc02fabc89e5f7f3384cf74ef779f09b8b9fef24a46eee54b61aee484f17edc0bb37ebad5e33eb6253fde9a1e9e7e97fa74ee815ebc3e68cbaaee5dbfd15e32c98f9dea7fc8cdd2147fbdcbda15ad8bde113d82aebe4d7d13476d4fe7dd2d476a42bd3839f5dd12aca4ad0dff582cc6847ccc9ca0496c83adab5c76c7d6bc66316f0c63da9ad
  | 6, 0 => 0x110c790110a6e8961044220f1004b54c0f3aec1d0f1b01720f01efb10e1b12c80de98ce60dbe9e780d9e68b90d3428e20d213aee0d1abd520d0876b00cd0dd7a0c50007a0c477da10bc565b10bbd41b10bb864710bb7f2590b69a9690b1419d90b019e7c0ae763740a532bb40a4c889b0a2aa9f5095b10c7094427330910591008a28f480876f61a0845fb7607cdef2807b9f169073c221f06afe5cd0691e0390687c99b066a6830063a872a05d4608f059cbd1a04ebb28c04cfada604ae890604914f90048463e8044376b003554939032e490f031bf14a02ce808e0217e81801fc88d501f12f4201b9a7e1014ae29b00fd5b0d00d9396800b6b499006244bc
  | 6, 1 => 0x2767f137270e39c925f2b3e725af719d255270b224b37aae246c609e23f48c98236e59fc23251f77230caaff228c5e56228af893227bc2492262f71a22546a992204d48e21ef7db1212acd6b20d86c1b208afb5f20280e651fc63cc11eed3a6a1eabf6291e706c561e1bca2a1e1608841d77b9f21d4220fa1d0f89bb1c9cd72f1c9375371c5fa1511b56f80a1a8a4c6d1a6550151a28acae19f6156f1965a691193b46d318d2e327189f05441777e008174bdbc917053f5b164f6b531625405d160e207115a298ce155b11c7150552ed14db3fcc14d95959148bd58f143d341913e1735813b430d3137b93c21356364c13482b5e1344276f1161e45f1128e843
  | 6, 2 => 0x3be59e023b60acff3b4c69023b3d39543b2a274b3ab461163a9b6ad83a614ee63a3d368c3981e4423974ad0b396dd94b3969f7803917c73338505b44383a77d13752f11636804131363550a93604cb2b357a4feb34d67fcf34d0a49c34c1ba2c34a3e890348f4a113462eab9340be6243331475a3329aa9f32cfa2f432699e4c31f9aeea31a615cb313524bd311c452330bbf392307b2ae73075e8ef305d99c42ffd98062f3d9ee12f1c50392ec0ae3b2e9911952e0f56512dd3124f2d85ed332d1409fc2cf1bebf2c4ebbc92bcc188d2b7b19492b2d40692a03776e29e32c7f299109a429472a5e2926243a29237e3a2895e7c1284c444927e724c627c19bb6
  | 6, 3 => 0x4dba12d74db5e3764cc706e34c81bce74c73adc54c046f614bf2bbb64bef3f624bdf3b684bb6b9ec4b9591104b769de14ac1826c4abbd1554aba41c54a2f5d254a1f268f49f98f38495be4ff48d9476a48d864ed481333ed480eb20f47dd52f147c34b2647a84aa44671c68646435b144542ebf244f5b6b644878ebb445f7bf0441133b544095bfa43f4fd7f43e0856443a6031e4386a0e84357468f42f7dfb642de58b442c58eaf426ff57f4266b5fe4225be4d42093c5f409df8093ffd5c943f7b84a73f72cf1b3f0828f83e973a643e61a9c13e46f7dd3d91bb6d3d6089e83cbca7153cb5e2a83c9d50d23c7f6b573c77e83d3c2d0d843c2346063bef1ca6
  | 6, 4 => 0x6057a3046014d05d600ef52a5f1683c65eb4e4075e7acd525dd190ff5d7361d05d5f1a805d37ff785d1fb4d85c1b60f55c0372ae5bcbf76f5b308ce55b1ff49d5adba2ac5ac452045abbb5ff5a04ed7b59e7475d5956b60158e0cfd458cda01a58aba86d5818a4b45812adc25807cb1b58060edc5764f4a056d1192756aadda35692c101564852af556f03e75563a202554b1044552bee8d54bcdc08549b237954761e8b5407a7ec53fdd3b5534a686352878300523cb78c5206a02d51fe82d451f54c86519d33e5518a1b895176d33c50f7563150a17daa509bd757506210e75030f417500d47f34f79b0194efbee5a4edd19d74ed203d14e2921dd4de74820
  | 6, 5 => 0x7581d996756b7bd1752a9a0474d111d97489cf5f746a8342744034a67423ecf67301b41d72dde26e72b7c2f4725abe32724fc99c71847f45717df6187151e44a7108f0487076f80570601f96703c6c986f53f8ce6ee453ac6e13a93d6dd94f3a6dbfd48f6d7f57506c2cb5ab6c19151b6be933226baeec006ba26c6a6b78d0c26b1bc9136af5378d6adec7386a6b0b7a6a6a907969fa379d69b7b878699bb6396929058e67f5d6fe67d59b016799db9d66ad06a5667b89e2664b412f660460fd65b8fb9064b11524645d017a6452eee463ef9b8c63871a8b63730da263370af16244098c621440fd620fb8cd6172128d6157df4f614cafbf61464e0560b3a95b
  | 6, 6 => 0x88b8220c889d6b0e8812d84186e4a27d86e48ce5863566088602a29285bd7a36859eadc0859af4148574044b8448e43984419bf5843ad15c8407bc0083e9f8fb837144098360b03e82cd5fa4828fdf8381c56c6581842183814cf51181421a0181041f9680d47a7780b895cb7fd974077fb08c5c7f4b984a7ef194d47e70242c7e42b9337db9008e7d3268d47cc86c177c854a887c8246b17c603e4c7bdfce387bde05de7ba061757b3832d67b310c0d7adc2fa97ac188027ab6b3ba7aacc2dc7a67e9e67a5497d47a129b1479b3a730799e74517962b72878609cf57808bb4f77c00d7577bd7eb37720b68576adc7657687f9577685000576324d2475e7c9ed
  | 6, 7 => 0x9b757b5f9b7399189b03c85f9aeee3a59a92f79d9a5e5f7d9a1437a9997265a99936fd8799179fc898c38c28989f6a839867bfd1975aef229700bb9196ee3d0a967babcb9626abcc95f4215e95e48bf7958244889504f7d594de518794d6300b94d0f3fa94c63b0e9464e06d94417ad69405e77293f8fcef93675ff5933b4af0927b7f719219023191df50da91acc6c291948cec91831939915efa7b9132d32690a5f37c9021c8698f96905d8f4808ae8ee932258eceff1f8e18a3068defe0e48d350ae88d1c941c8cf2a0c18c9f6b468c335f6c8bd505418bbb52678b6ed1e58b3bd2218b0c0d488a250c5189fe16c989677961894e46cf891e122788f6bf95
  | 6, 8 => 0xaf8734c7af226316aeef4df7ae866ef6add5741dadce569ead9bbf5fad5b53c2accb8408ac72ae14ac5a99e3ac13192fab39d2ffab1386adaaf185b9aabeaa79aabbffd1aa4d2fcfa9b3ca61a9923db8a9653ebaa8a08546a82be3baa7ede94fa7a25f84a69a5615a5fa39b5a5d74ff8a530e784a4c5377ca4ab63c4a4a79ca3a3875197a3820f24a3558638a2a511b6a29a4e76a2699332a219dcb6a1b4e5c1a1ab51bba192759ea16b1e2da11891aca04c80e1a047409fa03581e59f9cae309f8b9d6a9f43a1ca9f096fe29eeb810a9ec8974d9d70c10d9d70b2ea9d1c16dd9d00f5089c9701529c4ec1d89c4054db9c31f4a49c1a15d69bf9fc849ba50b78
  | 6, 9 => 0xc15abdb1c1482936c1378da0c10d5b79c0e9af55c0398576c0260e03c0051837bfe60955bfdcfc05bfb73f57bf9f019abf92c5fabf666da2bf38fa35bedfac9cbd7bb106bd6e504dbcecd44ebcd0678abc7123b4bbb4bfc9bb2c59e1baefb12bba6ed4b9ba39708bba0b3ca9b9dc6fa0b9b5aeccb974a96db95c6a06b8c7173eb88e5ca8b87e8b86b85ec571b8036206b7d82a6cb7d0b27ab792cc95b76a19c7b743fa4db714f781b70c13cbb70b9222b6b58507b5de1ba3b5d73188b59527a1b438269cb4351023b434601db3f16d26b39d4d71b38934ffb2fa6b44b2e31d9ab29ada00b2119f36b1f0005ab1b2475eb0a429e3b0133c5eafe0f6f8afa6a0e6
  | 6, 10 => 0xd3c8933bd3bcee35d312de23d30c9892d2efed51d2dff55cd2a4da5fd1ee557ed12fc961d125c1b8d0808464d0791b94d05754d1d01246f7d000b146cf64d69ccf5c7ff4cf43e4e0cf2569d9ced9eef6ced4a843cec1f621cebcaa6dcea4b730ce998100cdfd02b4cd9f8e4dcbe62509cb946575cb70d9d6cb55a7d8cb4742dcca9a91c8ca8eca19ca81f258c9995479c9635fa9c959e7b6c8ccb0bdc8ba374bc8415c02c7ece797c779d938c770b6a7c7384d12c72e99a3c723f55dc66735e2c613ad25c59b32f6c599436ac569d2f2c49a11c0c46064ecc3fdfb2bc3a85e1ec37339adc3100462c2eaeb4ac28a9bcec2605a6ac24b2f0bc2211642c1a3321c
  | 6, 11 => 0xe887d2a3e7d46751e7c35f42e772a3ede70f557ae6fc12ede6d4d4bfe6d12609e6b6a718e69fd25ae68a060ee64a994be622c3eee61eacf7e60fd2fae5ad793be4d377f8e4ce9ab8e4baf305e49746e1e456af6ee4278194e417d4c3e40567cce37a83dee35c02bfe340e03ce283b555e26610f6e21e89c8e1ba75fce1965bdae18d2c61e122161ae0a750b3e08e6e4fe07cbaa4e037c843dfb1d982df0e380dde53e380de2dc406ddc19308dda94868dd9a9a2fdd634658dcc7e55cdc9c8da1dbe190c0dbafc56bdb4de2b1db1e79a0da2d9e85da23eddad98d7fbdd9502656d90f90d9d798ea71d707b6cad67b5753d6030033d57038afd521ad9dd3cece46
  | 6, 12 => 0xff68c626fec5a7e4feae2f9cfe68a6f9fdf18083fded9a48fdae2d85fd6f7023fd0ac2dffca8d544fba12edafba030b4fb769481fb6c70cbfb65c339fb5e6ec9fb2061e7f994896ef98f60f8f98ea418f90a5d82f8ee09e8f8111979f7a597bef67b1522f5ec7cddf5dedc51f5a8f427f57417dbf553c2fef52a4ceef4e1a1f2f478fda7f46d2e51f3a082b4f287988df26088e5f25aa38ff25a8df7f255ad13f251fbe7f222709cf221ca1bf1f9750ef13936c1f0a82380efa05f85eed6b150eea2ec59ee8eec69ee08eae0edff92a1ed2150faec4a7b89ebeef38eeb268d6eeafe0066eae8bbc4eac4d238ea1cc139e9d26d90e9bd1edde946daf6e91222a9
  | 6, 13 => 0xffccf618ffc5363cff6eefbc
  | 7, 0 => 0x15653d681537b5d8153501e1149a4ea11425a52613fda56313d71713133bd655129e1cc31288b0461227f09d11acec85115cfd85112ec5f5108dfb001082e40b104a60cc100e76b80ffa40c10f230ea80f1d47e30eeac9300eb8d46c0e5684bd0ddd55340d5e83790d5cda560cd494d50ca1e6a60c4b673a0c00178c0b1419d90ae4a7740abe3b480a4c889b09ab6e5f095b18e8086df8bb07ece02907ce1bcb070355c706444d740590e222053be41f0532d2370510a6cf04e3ea0204cbd04b04089d6002776dd60253c1b20233d514021f224601ff235e01dfe0b301187d900104b42a00ef4cb100bd6281009d282a009978f500918f1c005394b100030e7b
  | 7, 1 => 0x2d7eac952d32d14d2c002f4b2aafe6892aa716b42a607c4c2a4f350e2a03f8722985845f295445e128e288d627e4949d27bf8f03276eca5b271793b927178b9827139475271201df26f8a19726f630db24efa82f2452fef1244600052414ac9723efb98523be33a3237b121b234f6a072308cf9f228c287722725c46212acd6b1eb1f0a11e732f6a1e1aa2331df565bf1de8e6291dc60bec1daf8ff81d7005111d2540f71cf457251cd136001c6ef0421c6686f61ba9074c1a7088311a181d6d1a1152ed19f58fc019d2c36c19653e701929eff618a064fc18880b54188672a217ec8ed517ea9bad17e5a7ad1714a0de16a0d74d166e5f3f15cd944a1599dcf9
  | 7, 2 => 0x415f75ef41055e2c406d164c403aa2ec3fd81e2b3f7b84a73e049c783ddc8a2f3d5625a33d3c97f43c6738d13bc75aa43b9b22303b44936c3afe9bcb3a5952003a24360639eaa2dc38f9c63438f656b838e2996d386105133846c73e37e5277f36c90eb036936f68368f5df8365b88e63607119c35e5f043359ae37e3577243735333848352d90be34d6594234cef71b34824e4b3445131334107d4b340be62433f8b6f933f7f85833ca9b4233b2c29e3357dbf832f430a932c772ce32a1c46d3292f62f32681bf431ce712d31c24097319dee29318aecc0314fc4ae3142280931380e93311656bb3112b11d2ef858f12e91ec2b2e73ac012e1f778a2dd5e411
  | 7, 3 => 0x58ac0a505840b374581dc9b758039e4a57dde31c5532c42f55073dee54f4c9c4548cc5b55478803b54465654542a9fec53f1cb7a53eb8e5953dc75bd534c3a7b5333c5955292faa05281d8da5271f78f51d54e5151ba44bf519d51a55142489f5102dbdc50fece0850edc22b5011dd494fc4d3114f62909c4f4953c84f4280084f1939584f023b8f4eb232304eabf50f4ea5cb794e786e634e4076434dba12d74db707604cba213e4bffc50c4bbb60d74b4ef6a84b43aa9c4aae39904aa2bb8a49ec05f449bee5ca49473550493b37f74819470e473c5cb246b024a746882f4d4512459e44b51c6843e3fd0e436ebb0142e8b0b9423d3c4e422c7f4c417be2b3
  | 7, 4 => 0x6b9e63df6b9ca6a46b1fb7016acc29296ac5e7666a6356dd6a35c6d96a0e7b2d69dc4ea969b06abd69520be1691f0f20689eda766894763168784c2668245bfc67dba16067cad92e675e66dd671c528d66ad982d667b89e265cfaebe64ee663164e21f4364a6aa8e6499ad0a6440e7e76412729761f2ab3361d9161e61cdae8661c7627361c5d6cb61ac3cee616dfee361431bb960b086586014d05d600403e25fe2391e5fc218705f66e6445f1837695f014e9d5eb927d35e1c8e225d97f1e35d37ff785ccfb9fc5c8e153c5bfa44205bd02ce85b791fcb5afa47045aca5d735a920e985a725d795a34630e59e8d94359c9a43c5967199a592cfafe58e0cfd4
  | 7, 5 => 0x82d22f1d82771924820f69b581ca25ae8167be348130b7408103242c80458e7c8004283a7fed7d2e7fcb0c4b7f8b9f887f7cb5047e5eb0787e151cff7d6e825a7d19276c7cc86c177c9f7e7c7c3f68397bf200327bdfce387ba061757a5716df7a31a83779f15f8f79c7fcfc797ec6d17976ef1678f4340478842fb1781eede876e99c5c76332793758859847480d247742f6dea73944620738ea2f57348088d7333c13d72cf101f72ab5f4f722375c471e57b5971e21fda71427bb6710533a270eee4837098f8c1708db2d56fb59bd36f987e2f6f585c856f334e0d6e5053166ded4b716d7b8cdc6d362aea6d27ef796cb4bf456ca5bfe46c6767be6ba2e3c5
  | 7, 6 => 0x9c18e74f9c0a015a9beb40609bdd91c59bd7494f9b6f9ad19b2c44b59b1c40bb9aeb76b199fe87bf99bc1b5099428cac991ae3f499179fc898a2066198693dad97e544b1979e95799716c0be97160d1996d8c65396cca740961d17c693db4aaa939c8143933202d292a383f792646ea3923e240b9234e50991c33747912940e29105b2ca909a5d3f90962ebf90743dc5905404da904798308f74fa938f0e5f1b8ec56b198e6a768d8de86bf08d9225708d919de88cd509db8c839dfd8c3afb688bbc70aa8b34a47b8a636ef489cec5d188d65ada88b1b25e87e29fff87b6b26e87957091875bd4e78759260286390c7a856847cd84bc4e4e848757c583324e8f
  | 7, 7 => 0xb57154edb4c9c506b47473acb4430294b4265a72b3837fb6b2069b61b1b5697bb0cbfc3fb037fa42af586082af470c66af41a461af0ba444ae43e66cadce3011ac6a27a0ac637f17ac2a5629abd51dd7aaf860f8aab59f25aaaad6c8aa0b2f28a9956835a9744f92a8f805e3a8255610a7ba919aa7b3f797a77db8c7a6f2057fa6e378fea6bf7766a6768364a5f66f26a5bf2465a57adbf8a4b7b929a4a11d4ea4a107b6a4862226a468f3e0a2c7477ea2aad88fa26167aca257f9c4a214873fa11d2b0fa0da39389ff9b30e9f6df96a9f67cab99eda7c809eb2adcc9e99c5e79e90f5489e7211cb9df350f39de77efe9dcba6579d6d072d9cd4d4749c6d6699
  | 7, 8 => 0xc9f8ee7ac9a4ef39c95b1a9dc81fd4acc7e9128dc7e66c01c7704532c7549d14c721b98bc6984ac4c658701bc6033cefc59cb00bc5066060c4dd1aacc4cf2a05c47bb400c45b15b3c456d0e6c3a85e1ec37b9f36c344729ac2ed6255c1e7bfecc1a2befac1009540c0e82d6ac074ac67c0618c87c0051837bfefbb64bfc15324bf4ef06fbf436f7bbeab9042be03bb70bdfede30bd48183bbd0f3acdbcc98e90bc7123b4bbecc5edbb35131dbabd6fd9bab5d615ba99de39ba1bcc8bba095e50b95bf854b8d8bb8cb8ce435ab8c42226b8bd4e66b8bba543b8af0253b81ada4eb75eb159b732dc51b73161e9b6cadda7b657f013b60a28a2b5958e07b57dd68f
  | 7, 9 => 0xddf60047ddc536e5ddc19308ddc18e54dd73ba28dd647a39dcc2d6ebdcae8f9bdc8e32f7dc240b61dc145254dbace4cedb73afb5db0c48e5da2d9e85d896b651d86277c4d83420ded825c4b2d7f5eb5cd798ea71d6ca5b64d6422a3bd63b0657d5fe0fffd5b4d3bbd55324bed5340983d4e03c33d4d17252d466f399d3eac63ed3d832c4d37116a4d3571d07d342f70ad2c17b0bd2b65212d26e8824d1cce4d6d1ba769bd0b6e615d0436128d005ac46cee27a34ce9bbdfbce889d9dce409af0ce317d5acdeaf364cd9d71c9cd7fbe86cd18a10acce0ba88ccd0c62cccbf29a0cc3a60e9cbb2c260cb8ad16fcb69ce5ecb349801caaca66dca91108aca6e1160
  | 7, 10 => 0xf7568747f6b5bc52f6a56c72f5cd1aa7f586803ff5373f08f524d273f4bb4d41f3b343d2f353e2dff2b10a64f1fe0360f1de31ecf165d328f159b8eaf0a82380f047ce9cefdaafc1efafc2ddefa703a7ef8445f2eee43796ee803053ee60f2f9ee359665ee28865dedf34286ed7dc820ed36093eecdc5d87ec8679c4ec4ffe10eb9e1ad9eb222eefe9a37503e8ec0fdfe8e13f4fe84b44eae77177a8e75621b1e6d3c175e6d25368e62b425de61c5f1fe577c119e53126b1e4ae95b3e3e4be1ae3ac7695e3a5922be30baba0e2cbffe1e2a3a791e2027035e1f35799e1d78511e1560784e05b05d4dfb43381dfaf0302dfa56efcdf04a407de8ede08de49630f
  | 7, 11 => 0xfffc5d35ff0d80a2fee3a639fe7ddfebfe4ae920fe393575fe24198cfdb4251dfc4c8d18fc02cecffbca05ecfbafb367fb1fc129fad797fbfac1fc7dfaa81eb5fa76d852f9b38880f98fd556f978651ff955b00df8cf430bf7f33085f761d31e
  | 8, 0 => 0x3fd89f2f3eca17bc3eb72f933d7b1e3a3ce83b323c153f903bcc4b8e3a2919be3a1aa6c239dbea50376a4f6936aa157734bd92e333dbc03533ac49493263f9b831c32ec330452eee2ee5f83b2ea7d59d2c9d909e2b3aadc32781934226c74c06268e2ccc24f1d90e2331811322d42c9421f40ce01d42c60e1d0c61251cc1ea541c1a73291b6588df1ae554351734dff0172899021723715416ed244d141f8fdd140ddc3213b478a213899578128177ed11f546a61147c85c10dfc44d0f970d4b0f1633bb0ed48efb0eccb7400e49fc2e0de1f81f0d40c0c30af2840f0a4a18090a42f49509d69a710801277907793dee073b438306d33f7403343bea00f26ece
  | 8, 1 => 0x8f0950aa8ed4acb68cac4f718c0b847c895adeb088a3b6dc8888a3fa86ac8c48859d96c68507f4ca84fccbd184135e9583490ab082fc96368128f3f38077f7197dd14b2e7db0481d79b6bef17723946b76abcfae769d4aa57596bf2d73e927a173a4843a739f2b3971e3fb216d7b8cdc6c62464a6b0a9be56977dba86722ad0067103ec564ede01564d6e24c644d15206438425e63ff7f47608a602b6014a9d05f938c875d3edab758bcfd2355da718053fb90b353d9433551b47329502df8bd4e240b844c4e66fc4c02950f4bba970049e5240848639185477294e64716cec646e757da4621c46944aae8624323f83b4307780a42de074341e4c453410be4d8
  | 8, 2 => 0xd6363344cff609b7ce904c00cdef810bcd52d7cdcaccec61ca2c216cc9d81675c7abb727c66c1ee5c5825014c52d073fc5164b1ec3753fb4c2d474bfbfa4fd38bd541193bd15572dbb553d6fbab4727ab9a8c71bb940c30cb7794bf6b5a1bf82b535655eb4659c05b3c7f7b0b399a266b34b2de9b141b29aaffa9edcaf359018ae107fabadf62d26adb8d1c0ad08763caaea7c7eaabb0592a99d0106a9536d8da906a98fa8fc3611a7de7870a77db8c7a61c3eeda59a5c9ea558841ea3bd12ada3ac4ce7a0c6aa12a039bc459eccf3839e86591b9bce994c97e41072978477cd95f2f054958aec459552255f94ea215091ebe8bb914b1dc690c13cd38faa1b9f
  | 8, 3 => 0xfdf4a2a0fc327fb3fb81b1b6f8350b36f3caa704ee82c328ec9f0221ea8d40fdea5d0618e8a202a5e84d8b5be72b167be68b8cd2e414eaece3963e6de3592adce042b81ddf0b1436dd44ebefdcf66048d65b2656
  | 9, 0 => 0xf9554771f92dd199f56a71faee12c54de5f2c308d43a869fc43bc065c09075edc02871debc896e54bc1d1430ba47a138b749d50ab03b1c5f8f8b65ae62a89ff75d017f51448b58423ef2c9303e51fe3b358f846f242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aaa000000000eeee0000eeee0000aaaaaaaa00000000eee0eee0eee0eee0aaaaffff0000ffffffffffff0000fffffcfcfcfcfcfcfcfcaaa0eee0aaa0eee0
  | 0, 1 => 0xccccccccccccccccffffffff000000000000ffff0000fffffff0fff0fff0fff0aaaaeeeeaaaaeeee111f111f111f111fffff0000ffff0000fefcfefcfefcfefc
  | 0, 2 => 0xeeeeeeeeeeeeeeeeffff000fffff000feeeceeeceeeceeecfff00000fff000000303030303030303aaaa000000000000eee00000eee00000f0f0f0f0f0f0f0f0
  | 0, 3 => 0xfff0ccc0fff0ccc0aaaaaaaaaaaaaaaa00000000ffffffffffff000000000000ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa099999999999999991113111311131113
  | 0, 4 => 0xeeeeeeee000000000000eeee0000eeee1111111111111111ffffffff000f000fffff0000fff00000ff00ff00ff00ff00a8a8a8a8a8a8a8a8fff0eee0fff0eee0
  | 0, 5 => 0xaaaaeeee0000eeeeeeeaeeeaeeeaeeeaff00ff33ff00ff33ffffffff00003333cccc3333cccc33330f0f0f0f0f0f0f0fffffcccc00000000000f000f000f000f
  | 0, 6 => 0xfffcfffcfffcfffcffff1111ffff11110000cccc0000ccccfff0000ffff0000fffff0005ffff0005555f555f555f555fafafafaf05050505eee0eee000000000
  | 0, 7 => 0xffffffff555555555454545454545454aaaafffa0000fff0ccc8ccc8ccc8ccc85555111155551111aaaaaaaaaaa0aaa05555555555555555fff0fff000000000
  | 0, 8 => 0xffffffff11111111ffff000f00000000ffffffff0000eeeefff0000000000000fafafafafafafafaeee0ccc0eee0ccc0aaa5aaa5aaa5aaa53333333333333333
  | 0, 9 => 0xfff0fff0fefefefefefefefe8888888888888888ffffccc0ffffccc0ffffffff0000fff00000fff00000fff0ffff000f000f000faaa0fff00000fff0
  | 0, 10 => 0xccccccc0ccccccc0aaafaaaf000f000ffff0ccc000000000ff11ff11ff11ff11000f333f000f333f000fffff000fffffccc3ccc3ccc3ccc3fcfcfcf0fcfcfcf0
  | 0, 11 => 0xc8c8c8c8c8c8c8c8bbb3bbb3bbb3bbb3f4f4f4f4f4f4f4f4fffcccccfffcccccfffa0000fffa0000ffff000cffff000caaaa0000aaaa0000fcfc0000fcfc0000
  | 0, 12 => 0xaaaaafafaaaaafafffffffff05050505fffffff0fffffff0ffffaaaa00000000ababababababababfefe0000fefe0000aaafaaafaaafaaafaaafaaaf00000000
  | 0, 13 => 0xfffffcfc000000005550555055505550fff0fff055505550fafaf0f0fafaf0f0f8f8f8f8f8f8f8f8aaaabbbb000033330000333300003333fffafffa00000000
  | 0, 14 => 0xf0f0fcfcf0f0fcfcccccccccccc0ccc0fffffffffff0fff0fffffcfcfffffcfceeeee0e0eeeee0e03232323232323232fffc0000fffc0000aaa8aaa8aaa8aaa8
  | 0, 15 => 0xfff0fff00000fff0ffffffff0000cccc00000000fafafafa00000000aaaaaaaaffffffff000a000a0505050505050505fafafafa0000000000000000ffffcccc
  | 1, 0 => 0xfff0fff0ccc0ccc0ffff0000ffff000fffffffff00000303000c000c000c000cffffffff44444444ffffffff000f0000aaaaaaa0aaaaaaa00000fcfc0000fcfc
  | 1, 1 => 0xffffffff000c000cffffffff05050f0fffffccccffffccccf2f2f2f2f2f2f2f2ffffffff00000f0ffefefcfcfefefcfcff11ff33ff11ff3300000000ffff0000
  | 1, 2 => 0xff00ff00ff00ff33ffff0505050505052222222222222222f0faf0faf0faf0fabbbbbbbb11111111ffffffff555550505555505055555050cccc0000cccc0000
  | 1, 3 => 0xffffffff54545454ff00ff11ff00ff11000f0000000f0000fff0fff3fff0fff30000fffc0000fffcffffffff0000000f000a000a000a000a00000000eeeeeeee
  | 1, 4 => 0x3030f0f03030f0f555555555550555000000000fefefefeaaaaafaf00000000fffcfffc00000000ff00ff03ff00ff03ffffffff55505550fefefefe00000000
  | 1, 5 => 0x5555555055555550ffffaaaaffffaaaaaaafaaaaaaafaaaaffff0000000f0000fffff0f000000000ffff0000ffff111100000000fffffff0ffff0101ffff0101
  | 1, 6 => 0xff01ff01ff01ff0100000000fffafffaffffffff000300030000000f0000000ffffafffafffafffafffffff000000000ffff11110000000000000000ffff3333
  | 1, 7 => 0xcdcdcdcdcdcdcdcd3330333033303330ffffffff0000fcfcfff0fff0fff0ccc0ffffeeeeffffeeeeff33ff33ff30ff30aaaaa8a8aaaaa8a8aaaaababaaaaabab
  | 1, 8 => 0xaaaaaaaa000a000acccfcccfcccfcccf00000000fffffcfc05050f0f05050f0fffffffff01010101aaabaaabaaabaaabaaaaafaf00000f0ff0fcf0fcf0fcf0fc
  | 1, 9 => 0xffff3333000033334444444444444444eeeecccceeeecccc00000000fffcfffc000e000e000e000e0003000300030003000f000c000f000c0000fffa0000fffa
  | 1, 10 => 0xfefe0000fefeffff0f0f00000f0ffff0fff0eee0eee0ffff0003ffff0003ffff000affff000afcfcf0f0fcfcf0f0ffffffff00000505ffff111111111111
  | 1, 11 => 0xaaaeaaaeaaaeaaaeaaaaa0a0aaaaa0a0fff1fff1fff1fff1ffffffff00001111aaaaaaaaaaafaaafff55ff50ff55ff505555545455555454ff00ff00ff11ff11
  | 1, 12 => 0xf0fff0f0f0fff0f00707070707070707010101010101010100000000fffff0f0aaaaaaaaaaaaafafffffffff1111333300050005000500055554555455545554
  | 1, 13 => 0xfffffffff0f0f0f0fffffffffcfcfcfcccccc0c0ccccc0c0fffffffcfffffffc0000ffff0000fff0ffffffff0005000500000000bbbbbbbbaaaaaaafaaaaaaaf
  | 1, 14 => 0xfffffffafffffffa3333303033333030fffffffffffff0f03333000033330000000000003333333300000f0f00000f0fffffffffccccccccfff8fff8fff8fff8
  | 1, 15 => 0x33330000000005050505ffffffffffff0000ffff0505ffff0505fffffafafffffafa3333333330303030fffffffffafafafafffefffefffefffe
  | 2, 0 => 0x11111111ffffffffaaaaaaaa0000000003030303fffcfff0fffcfff0f1f1f1f1f1f1f1f1fffffefefffffefeccccccccc0c0c0c0fffff0f0fffff0f0
  | 2, 1 => 0xf000ffffffffffffafffafffffffffffffff00000111100001111fffafff0fffafff0000000000f0f0f0fcccccfcfcccccfcffffffffffffcfffc
  | 2, 2 => 0x1111333311113333aaaabbbbaaaabbbbffffffffffffccccffffffffccc0ccc0ffffffff03030303ffffffffeeeeeeeef3f3f0f0f3f3f0f00000000000000f0f
  | 2, 3 => 0xfafac8c8fafac8c8fffffffffffffcfcfffffffffefefefe00000303000003030000050500000505ffff0303ffff0303f0f0f3f3f0f0f3f3
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20401980802003
  | 4, 0, 0 => 0xb0402a0740a004080540482008054048100a134010401e004048040812400810220540480408074008100a0d4080101e03407004000d401030020b4048040a0a4048040805404820080740081808054
  | 4, 0, 1 => 0x702402004060042e034
  | 5, 0, 0 => 0x12024021b0f28242004078494121f008780aa0e11804361e50e050021b0f288802100b80d41c090081042a0e04880021e507024081e09a8243e010f07541c160803c34a10020441e05504870021b0d2838120c080654120c0801c30a0e04830020b5
  | 5, 0, 1 => 0x4830022e02a838121f0f04d41201020c03ca220803c162f507024022e0d282420150d81d41c2d080ac3ca2c11040561e50702444191528a4121f0087940009008100a8090085c0a2850702410040f282402270207941c0c008784ca220803c06255
  | 5, 0, 2 => 0x4804361a0ea8246e100201541c36060043ca02060043c35507058020f0d2830020f0187941c340803c3ca0e0a004081e5060042e0602a82418010201541c330803c34a0e048043632512058200f0d282418010289541c090081034a090603c621e5
  | 5, 0, 3 => 0x7024361a09a83812011e069412100a8100aa0e06004160d50707c28010f28242015038a1428010d8780aa02110401e3b507024021b1d28381201020e54120c008540aa0e0487c021a50480436050d2850021b0f07542c380803c34a09060202a075
  | 5, 0, 4 => 0x22888200f05a85088010d87941c0c080ac3ca160e0401e1a5070040c040f283812080d869412430203c0aa0e04804841e5070243e011ca83812100790541c160806880a0e0a06c3c13506040061e20280844010802d47e090603c7ca0c0803c7a1e5
  | 5, 0, 5 => 0x60042e0506a838121007801496100786894a0c0805c1e03524824200f0d283812010f02941c221587854a220805c06405060401e1e24283828010d869412010b8100aa2201878802a50702402040f291c12220806542c460803c34a14080101e055
  | 5, 0, 6 => 0x48402a0403a8400c040781542c100781434a220b83c062a50b0401e1a0ea83828010d8e541c4c0a0043ca09060042a07504804361e27a838124e0213541c090f8043ca090086c3407524850200f0f28389809008694120c0085c0ea0e0b0401e325
  | 5, 0, 7 => 0x487002040f280818100782d4120c0801430a0e0b0402a1a5048e03e010f283802040f03541c361104032a0e048043c535048401e0505282418010b84941c010786894a0e0086c3c52504840080f02a83812102887941c092803c34a091c004081e5
  | 5, 0, 8 => 0xb0401e1a03a824381f00879404220782c54a090605c0a135048402a1b02a824200f2b06941c090401034a0e00810221e50704034402528243e550087941c1f008781aa220805c1e2f504804080f02a83812540806541c10078001aa0e0b10c1e1a5
  | 5, 0, 9 => 0x4804081e02a838021b0d03541201020783aa09080100a40504830101502a838b4100786941c140095c3ca0e04804085950707c02580f282420040781d4200f0187850a100203c0a0d50702402570d28e028010d8794124e0203c0aa091c004361a5
  | 5, 0, 10 => 0x12100a81450a0c0a0042e055
  | 6, 0, 0 => 0x702418010798581c6504840344063202418010787981c090603cc61e607088c4100f1018481007878500d6048401e61300a181c0906138be1e60008820030f10141c0906040bc1a607024185d07879812540803c3c1d61202418010787981c092e030021e60716c200f0f0a18122d0803c3c1d6
  | 6, 0, 1 => 0x4950200f0f0158120c08078244060702418010b9658120c0803c344f6048b4200f0f0158000c0803c061e5070401e61140358120c07878261d6010883c401503581c4c048401e1a60483020170781d81c090600472406060e0200f0f12981c09110402e1960702420150d0a1818100b83c0a0d6
  | 6, 0, 2 => 0x48401e1b0f13d81c0107878500d6048307010079858120c0805c0a4060719428100f10181c36110402e4d6048401e560f0a181c09110401e67607030201a200358120c2183c3c4f633088200f0f03581c090f8401e1e612024201e200a1828440803c3c286048401e1b0d01d8000e0b0401e1a5
  | 6, 0, 3 => 0x7088202b0f1a581268060403c406070b4201e200358582208078800d607024a810268958121c060041e39606050200f0f13d81c0c21878800d6048301e1e0284d81c090818480286071302810078798120c0085c3c1d60003844101587941c09060403c1860483070101c9018120c080541e076
  | 6, 0, 4 => 0x7024860f0d0a181c2203078802a604830da100787981c09060041e32607024186c0f10188e22080181e1e60483002170f01581c160803c7228607024d60f0f0a1812220803cd41e61c0401e1e1403581c090087880286148245a100787986c220809c1e1e63302444100f10181c140803c36396
  | 6, 0, 5 => 0x7024181e201c98441707814540d60487018100d1018123808078802860705818430787981c140803c34286071c418100786981c0c0a0401e7060002418100a81547e090803c722863782418010787981c09008101e1e6070581810078698121c0803cc228607024200f370a181c220803c16266
  | 6, 0, 6 => 0x7024a8100b9358120c0083c341d6238244410078798480c0803c3c0d604830200f30981812220f048802a6071d0185807879800220780c3c2a5048e02004078798121c0610c3c4060702428010d87988e36110401e1e60488820730781581c142183c3c286071c41843078798121c0083c3c286
  | 6, 0, 7 => 0x702418170f04d81c0908054361e604830f20f0f1e981c0c080e4800d607030201e2012981c5a0803c3c28607030200f3083581c23060403c406048882e05200a98120c271e41e1e604888201e201e181c0c3b83c3c0d60e03028100f1018120c0803c724f60702418013b0798ea0e04804361e6
  | 6, 0, 8 => 0x4830020f0f1f181210078680e28604830704e0787981c100786c3c526070241810309018c809060403c4060702418010b885800220805c1e035049502027078798120c0083c0a1a604830200f2b079818140083c3c1d63d824200f0f0a18120c0803c3c7861202418100f10181c222c0403c696
  | 6, 0, 9 => 0x70581810078e581c090803d0228601088200f0f20181c090f8041e1e607024860f1c8a1818140083c3c05604830fe10078798120c0805c1e126048401e1e1413d81c0c310041e1e604830700f0f1e98fc09060401e1e60e030200f0f1298120c2183c3c7d6070241801078e981c22008403c266
  | 6, 0, 10 => 0x7040080f0f035848090803c3c84614824200f0f0a18121c06040724060483002171387981c140803c72286418241810078e58121c060401e616071c41810078e5904090803c3c28623824a8100787981c09060401e6e6070403c401403581c090803c3c5360483070010d87981c09270101e1e6
  | 6, 0, 11 => 0x702418010f1a591a09060e0021e604888200f1887981c36110401e39607024188c0f10181c0906004ae1e64582444100799d81c090803ce028607024188a0787981c09448401e1e60002418010b8154120c0083c3c886070250e100786981c86060401e1e6048e03e100787990a09110401e1e6
  | 6, 0, 12 => 0x7058200f0f0a1812220803d2625649024441007a4581c0c082403c6960702420040f10191e090803c3c2860702418080a87981c221c900540d6048dc70100d879804090803c3c28604830020f1c87581222008400a2560e0401e1e1403591c09110401e1e607024180f0d04d81c090604064406
  | 6, 0, 13 => 0x1f824200f0f0a181c090805c9a28604830020f028e5844010803c061e62382444101c9018121c080788028607030280f0f04d844010805c0c05632024441e200a981c09060042e1a60716818100787981c094a03c3c286071c4200f0f0a181c0c008781a3560721c281007879812220787854786
  | 6, 0, 14 => 0x48041e1e1407581c0c0a0042e1e60702418010a8698120c08068801d60108802100f0d5812440803c3c286048882e0f090a981c0906040bc1e6070301e1e3d0358121c080101e1e63f024440f0f0a992c09110401e1e60716c18010787981c0c2703c3c0d6048401e611407581222078152a2a6
  | 6, 0, 15 => 0x4830200f0f13d8121c110e4802a604888201e20261906091103c722a6070252e100787981c09061383c40604830861e20075844100303c0a256048401e61028a181c09060201e1a6048404e0f0f0a181c0c0086c3c0d6110402e0f0289981c09080543c286070d844010807981c0c271881e1e6
  | 6, 1, 0 => 0x702538100787981237060402e05607024a810078e581201078780a2860707c200f0f03581c09168401e39607030200f0f26d85809110401e3960483020050d1018181408078801d6070401e1e290a181c09060409a2564d02418100787981c0906078807a607024200f30a6581814220041e1e6
  | 6, 1, 1 => 0x483140010787981c2248078546960487caa100787981c370806c3c0d604870184e0787986c220803c0a2560702418101d10193e09110401e396070253c100787981c8d060043c0d604830201e201f18120c218780a40607058200f0f275812220805c1e93604830200f0f26181c220803c760d6
  | 6, 1, 2 => 0x70241801079b981c090603c723e604888200f33a91812a3060403c4060717028100d87981c09510401e1e607024200f0d0a181c0911040ce406508241810078e58121c0603c3c7a607040081107879818380083c3c0d6070243e100f10181814080780a40607024180f1c84d81c0908054081a6
  | 6, 1, 3 => 0x4830201e2022181c140803c3c286418241810078798120c1c0043c406070302801078698123751840361e6072343e104807981c09060042e3961f8241801078e581c16060401e1e612058200f0f0a18181007878941d6478241810078798121c06004361e633024180f0f1e981c8d0487c021e6
  | 6, 1, 4 => 0x48706e100d87981c090803cc21a646824380c0087981c09078782628607024181007a998120c080e4801d6060401e1e02929812380803c361a604830200f308758121c110401e676048307010079b980009060402a075070880210058358121c0f8401e1e604888200f0f29581c160803cc2286
  | 6, 1, 5 => 0x7024200f2b86981c090085c3c2860483020051c901870140803c361e604830200f0f2a58200f0f0a01a1d6048881e1e152618120c0803cc2056072a044100787986c220805c1e05623888200f0f03581c090603c3ca7607024444d128a981c36110401e1e607058020f0f0a187e09110401e3e6
  | 6, 1, 6 => 0x48403c401407581c54080181e1e604ab0200f0f0a181c09080101e5960705812100786988e09110403c4060000844100782d51609110401e3965582444100799d82c380803c3c2860716c18100f1018000e04804081e5072a8441007879812220f100547c604888201e201f5812540803c0a256
  | 6, 1, 7 => 0x1030200f0f1298fc0c0803c3c0d604840080f0f07581814220403c40604830020f0f13d81c09060401eaf60702418011707988e09060401e1e60723418012c07981210078780e286072b8200f2c8a181c090803d5a28607050200f2b8798120c272801e1e604830020f0d01d8200f0f014500d6
  | 6, 1, 8 => 0x483020052025581c0906004081e61b2c444100787981c362a0401e1e612024860f0f0a181c0c0a0041e396048403c05200a1812220f1005488641824440f0f0a981c0c00878800d6061fc200f0f03584410078781ab0607058281007879848090803c3428607024180107a0581c09060043c256
  | 6, 1, 9 => 0x4950201707815848140803c3c28607024860f308a181c092a0401e1e6070cc181007879812100203c3c0560703002170307981c09168401e1e6070401e1b0d03585809110401e1e6048887240150758120c2185c1e0561205818100787985209060041e1e607030200f37035964090803c3c286
  | 6, 1, 10 => 0x38200f0d1294041007878500d6048309c0f0f07581222028e4802a60702418103710181c090610c3440607050200f308a180409060041e1e60e030020f0f035812433c83c3c2860702566010786993e09110401e1e607024020f0d0a1818140805c1e056060e0201e2003581c16060401e616
  | 6, 1, 11 => 0x703028430f10187e09060041e1e60487018010f101812380803c3428607050020f0f0a18120c0803c3cb6607024180f0f0f98000e0487c021e50703028100d1018120c07878f41d65a82418100787987e090604072406070246e100207981c090803c34b460705818010787994209060401e1e6
  | 6, 1, 12 => 0x7058201e200a18fc2207878540d6048301e1e029e98120c220041e1e604870200f0d86988e091103c3c2a607024021b0f06981c140803c3cb460b0307010078798121c060401e6e6048309c0f0f015812382183c3c2860702418100782d8120c0086c3c1d6070256e100787981c361104072406
  | 6, 1, 13 => 0x70400c0f0f0a181222029012a2a64682418010f07581c0c0803c344a60702574100f10181c09100401e1e60702444105c901848090803c7228604830021b0f0158120c0089c1e1e604888200f3387581c09060042a1e607024441007ae18121f0803c3c1d61c050200f0f0a185809168401e1e6
  | 6, 1, 14 => 0xb070200f0f0a18121f0803c3c0561100420170283581c090805c084d60702418010f2f997a09110401e1e60702578100787981cbb04830021e60708c200f0d87981c0c2183c3c4a6060401e1e0693d84809060401e1a607030020f0f14981c090607c021e60e050200f0d879812370806c3c1d6
  | 6, 1, 15 => 0x120302810078798120c08078804f604888200f6087981c090610c1e616048dc201b0f01581c090083c7228607025800f0f0a181c09062fc1e1e64682418010f01591609110401e1e612024200f0d87981c092e040361e604830201a03901848090610c1e1e607088201e20099812220803cce056
  | 6, 2, 0 => 0x70401e1a1403581c092a040724060703028100798584410078144a0d607030200f3803581210138101e1e60702444101089581c090604102406048401e1e090a181c0908054081e60b118200f0f0a181c0c0803c3c2660702418431c90198609110401e1e61f8244439200a981c09060401ec26
  | 6, 2, 1 => 0x7024184e0b93581c090606c3c1360702418011e07981c4307878500d6048401e1e638a181c0900b183c28604888200f0f315852090f8401e1e61482418100f101812380803c722860002420040781541c091103c162a60703028101c901812100b83c0a28607024180f0f31181c09061381e216
  | 6, 2, 2 => 0x702420040786981c091b8403670607024861e200a18120c080b81e05607024d80f0f0a181210020c01e1e60102418100f1018380c08078800d60702566100d10181c0908068802860488820052009581c0906040e0406049a0200f0f0a191a2904830021e607030200f0f32181c09080b81e1a6
  | 6, 2, 3 => 0x1f82418100f10181c090806c3cca6120241810078e581801078781a1d60702486040787981c140807880286071c418100f101844100780c3c40607024200f0d8c9844100b8180a40607030200f1c92981c8d048303c13604830200f028958120c2709c1e1e60705818100f10181c090803c3cc96
  | 6, 2, 4 => 0xb07018100787981c36110403c4060003812220806541c220787854266238244410268958120c220403c40604870860f0f0a181c090803c3ccb624824200f0f0a181c3738840361e607050200407879818100b8181e0560003812010d8694120c1c03c3c13604870200f0d0a18120c080101e056
  | 6, 2, 5 => 0x4830200f3707581c230803c3c28607024184e0786989609060401e1e60003828010d87941c09063001e1e601030200f0f0d58120c0083c3c076072b8180107965838140803c3c286070241801668798120c0809c3c4060483070010b87981801078780a0d604830200f0f3318120c00878801d6
  | 6, 2, 6 => 0x1b07044100787981c09060041eb9604830021e0290181c090085c081e612024200f0f0a19a009110401e1e607024180f0d1e981c0c08078805266782444100787981c10078e4500d60b11818100787981c1007878504a6048401e1b0d07581c36060401e1e614824441e200a981c090600472ce6
  | 6, 2, 7 => 0x735018100787981c09080e4802860734c200f0f0a1812100786c0a1a60a0401e1b0f07581c096903c3c2860702418016307981c090803cc228604830200f029b98040911078802a632024200f0f0a1838220f100540d607030284e078799a209110401e1e65902418010787981c0906004361a6
  | 6, 2, 8 => 0x703028010d87981c0c3110c1e1e607024200f0d8e981c09080101e3960483020150781581c090f8401e1a60b0401e1e140758cc09110401e1e607150200f0f03581c096a8401e1e6048881e05128a981c2d0803c3c0d607030280f0f1e9858220803c3c0d60717018140087981222008402e126
  | 6, 2, 9 => 0x4888200f090958121c0803c7228607024a8100f10181c09168403c4061105c0c0f028a985809110403c406070246e100d86981c0c07878260d60a0401e1b0f0158040c0083c3c0d6070243e430787981c8d04830021a61f824441e200a981c0906040341866b02444100787988e09110402e4d6
  | 6, 2, 10 => 0x703002170f0358042207878543561623444104807981c090603c3c72607025b41007a4581c09110401ed96048884e1e200a981c8d06050021e61602418100787981c096c0401e1e607058200f0f26581c091b90c361e60707c2810078798120c1c0041e1a60b0401e1e028a181c220803c3cd76
  | 6, 2, 11 => 0x4870a8100787981c090803c781a625830200f0f12981c09061381e39607024200f0d2118121c168401e1e6060e028010787981c096e8401e1e66e02444100787981c361103c3c2a607024181007b6d81c090803c642862482418100787981c0c0803c160d6070dc28100d87981c8d16841201e6
  | 6, 2, 12 => 0x702418770787997a220803c3c0d607024200f6f8a188a220803c3c2661202418100787981c140803c3c8460702418010d8e587e09060401e6e604870180f0f04d81c0c0803c3c4a60703002060787981c09061741e39607130120c00879818100f1001a1d645824441007b798cc090610c1e1e6
  | 6, 2, 13 => 0x4830020f0f04981c0908054361a607024200f0d38581c092703c3c2860490c1e1e1407581c09060401ee060487018010b87981c090f8401e39604830201e0390181cae06040b240607024181007985848090803cc2286071941201078698121007868501d6060403c0520035812220803d261e6
  | 6, 2, 14 => 0x483002170781581c650a0041e1e6048401e050d0a18281007878501d6070400c040787981c160803c3c1a607030020f0d03581c09060043cce6070246e100d8e581c0907878f428612024020f0f0a181c8d11040561e60702420420787981c8d04830023960b030200f0f07581210079803c286
  | 6, 2, 15 => 0x48401e1e141f181243078780a286070881e0b1503581c092a03c3c2a607024021b0f0a1812220807880e4607024020f308a191609110403c40607024441007b8d9c409110401e1e6070245a0f0f0a9858091103c3c2a65902418100f1018120c1c0041e396070d8441007965828440803c361e6
  | 6, 3, 0 => 0x7025ce0f0f0a1812a30803c3c286048e0200f308a1812220805c0a13611078802a068758120c219e43c4060a0401e1e028a181c0906004344061b088200f0f07581c090603c3ce6607024180f0f3958120c368401e3960702444104890181268060041e1e607024200f1d0a182c0c0803c3c056
  | 6, 3, 1 => 0x110780a40150358121c060041e1a6048e0020f0f0a181c09060401ee8607024860f0d8698120c1c040344060703028010f10186c220803c3c0560723420900f0a1812100b8101e0560702444100c89581c0c270181e1e6070241843079b981c09080101e1e60723412010f0a18040c08078800d6
  | 6, 3, 2 => 0x7502418100787981c142183c361e607058200f0d0a1818380a0403c40607024181007b7d81c36110409a256048401e391407581c09060202a1a607050200f0d86988e09110401e396072b84459200a981c09083183c8460483070430f10181c0c0a0401e6e604888200f1cba5812100787850886
  | 6, 3, 3 => 0x48401e051c8a181c0c0083c720d625830200f0f03581c0c0083c3c4a60703020060f10181c2d082403c6961608820900f1a581c090803c3c0a60708c18010787981c162183c3c2860e03028010787988c090803c3c286071c41810079c194209060401e6e61202418100798581c09060043c356
  | 6, 3, 4 => 0x1c0c0803c3ceb6048309c1707815844100b814800d6
  | 7, 0, 0 => 0x487018100787850e0004830200f028698000c0a0401e1e0eb03812220803ddade70488886790807880e750708c181007879c1c2208078800d34b8001c090603c3c7a60002444100f100f8c0e060402e0607879c1c09110401e1e733a34121c1103c3c2a707024441007879cae0204888200f0f101c38220803c3c4006b839d809060401e1e7
  | 7, 0, 1 => 0x702418140083c3ce0e04bc0181007879c000e0487c200f0f300018140803c3c05607024200f0f0a108eef0702444101c901c7e09110401e1e203838444e080181e1e700038120c0803c74c0004830200f0f1f1800090610c1e1e02b1d0de09110401e1e77703812220807880e090e2cc181007879c5209110401e1e34b8001c0906004361e6
  | 7, 0, 2 => 0x7024200f0d87834e000723418104807981cb32d830200f0f3838120c0803c3c6e73a838120c0083c3ce0e04888200f1cbc9c000e048dc201b0f33c41c2207878540d704830200f0d8783ae0004888201e202218000e4682418010f3038441007bb43c0d70487018100787880e0004a8c18100787981c7404888200f6f38001c09110401e676
  | 7, 0, 3 => 0x7883812220f10054e2407024200f0f0a1c120c0803c361e02b83844010803c720d7072ec12220807880e0e1103c3c4015035c1c09060402a0f0f3bd41c09110403c4070002418100787910c0e048883c407a0a9c1c091103c3c25153838120c0083c3c1370002418380083c3cc8d04888201e20075c00091104072400eb0384410078781af37
  | 7, 0, 4 => 0x70241810078797ce005582444100f10181c097c030200f0f38397609060401e1e70702444100798c3ce0e1105c0c0f0f0a9c1c090607c200f0f3a341222080780a40707024444e0817c3ce0e7b824181007879c0009110400a3920303812220807880f67071d04410078781ae8d04830200f0f075c0009060401e390eb024444e0805c1e057
  | 7, 0, 5 => 0x702444100f101f4e000716c18100787981c091100420172cb800122207878547c600024441007878fac8d04830200f0f015c1c7404888201e203838121007878509970002418100781472c0e048dc18100d879c1c09060401e1e79b9981c09110401e1e704888200f0f04c3ae0e0488802101c901df20e04830860f0f39901222008401e1e7
  | 7, 0, 6 => 0x7024184307878f4e0e04888200f2c895c1c09083181e1e1439d0121c110401e1e70487044010803c72e090e0881e1e200a9c1c0906138860f0f3a345209110403c4070708886100f1001ae09110401e1e0284dc1c744688820900f3800121007878501d60488802100b8783ae000702418100a8698007e110401e1e06b0008e09110401e1e6
  | 7, 0, 7 => 0x24440f1c8a83ac0e7d824184307879c12220803c3c250eb8381222360403c40700024200f0f01450c091100420170f015c00091103c3c2a4430001c0c0083c3c0d6048dc18380803c3ce8d14824181007879c1c090610c1e5f0f3838120c0803c781e7000391a224807854c000488820052025581c09060401e1e4238001814220401e1e6
  | 7, 0, 8 => 0x4acc1810078783ae0e04888201e201c9c1c0906050201e203838ca09060041e1e700038120c3583c3cc09060401e1e14075c003f0488820392033b81c09060041e1e7000307010078781ac0e5d824440f0f0a9c000e04830021e2031d41c0c0803c3c0d707024200f4807850e6f04888021007879d1a091103c3c2a0eb888200f0f1001a1d7
  | 7, 0, 9 => 0x3812100786c34c220803c3c0520035c00091103c0a39153038120c0803c3ce1707024440f0f0a9e6e090e08886100f101c1c09060042e0f0f38001c09060401e6e6073f012220803c3ce0e048401e1e0d0a1c000e04830860f0d30381222080784240704888200f0f0144ae2407024181007879cea0e04830200f1d39d15609110401e1e7
  | 7, 0, 10 => 0x4830200f0f1003ae0959830200f0f015c1222271e4200f0f3994120c1c0401e1e704830200f0f01450e0e111dc200f0f035c0009060e0201e2030001c0c0a0401e1a607024441007879fce0e57088200f2c901c003f04830200f1cb0381222083343c4073a838120c0807880efd07024180107879c1c7411160200f0f3a341222078780a2a7
  | 7, 0, 11 => 0x702420170203c3ce8d14824440f0f0a9d1a09110402e0f02b8384410078781a8070702444010805c42e0007058200f0f0a181c09060041e1e2cb838120c0803c3c4a7070241810078e59ce0e0488820170f04dc000e0a0401e1b0f302444790803c3c7a70702418106683c3ce09060e0201707879c000e06050860f0f3000121c060041e1e6
  | 7, 0, 12 => 0x740012220837880e0e3a024180107879c000e110401e1e1330381237060403c40707024441007879fee02110401e1e20035c1c5c06050200f0f3838120c2183c361e707088c4010803c3ce0e0483020c607879c1222218401e1e3eb838120c0803c361a704888021007878f8e0e04888200f1c9a5c1c37060401e1e06b8241810078780a407
  | 7, 0, 13 => 0x7234120c2183c3ce0e048309c1707879c002904888201e20303844100b878800d707024200f0f0e450e00070241843078e58003f048881e39153000120c0803c3c4f60705818100787850e0e04888201726895c1c8d04830200f0d3838121007878500d70488802100b89c3ce091ba8c181007879c0009060401e1a03b03818140803c361e7
  | 7, 0, 14 => 0x723418140803c3ce00070302810078e58121c1b830200f0f382444010803c721d7048881e1e200a83ae0e0488802100f1a5c1c65060401e1e06b8391a09168401e1e71623412220803c3ce0e0488918100f101c000e060403c4006b0381222450401e1e70488820170787930e0007024181007a058000911004201702b02444010803c3c887
  | 7, 0, 15 => 0x7194120c0807880e0004888200f028958000e04830200f3833e41c09110403c4070708802100f0346ae000102444100f10181c091103c72ce153800382208078800d60740044100f1001ae7404888200f0f075c12220809c1e1e12b83a0409110401e1e7000a4120c0803c3cc0e060402e0f0f035c1c220803e021e06b83812226683c3c2a7
  | 7, 1, 0 => 0x382c0c0803c3ccfd0702418100f101c003f04888201e2030001c092183c3c2863a0244410078780ae0e0488a061007879c1c09060402e1e203838444e0803c3c0d707130120c0803c3ce00010241810078798001c060401e1e06b0001c09598401e1a60488802100781472e0e57024200f0f0a1c1222078780a401538001c090803c34286
  | 7, 1, 1 => 0x488886100f1003ae000702418100b93581d0004888200f33b8391a09110407240700024380c0807880c0e04c10181007879c000e0a0401e1e143038444e310401e1e700038e20c0803c3cc0e04830020f0f085c1c220803cbe1e06b91c12220803c3c2570487044100b87880e00110402e060781581c09060401e1b1cb838441007878f40d7
  | 7, 1, 2 => 0x241801078783ac0e04830201e202f9ce82904888200f0f3838120c0803c3428707234120c0803c72e00070d84410078798000906110200f0f3038120c08078b24078002438220807880e0e04888201e201e9c0002110401e1e1ab024380c0805c1e1e70002444101387880c6504870181007879c1c0911138201e2038007e09060401e1e6
  | 7, 1, 3 => 0x7024200f0d87850e0e1105c1e1e15035c121c11138200f0f3c181c090803c3c287073ec12220807880e0e04888200f0f415c1c090610c1e1e143bc41c09060401e1a7072344401080781ae8b04888200f0f3c9c0009060404e0f0f30244443080780a40700038441e200a81ac0e04830200f0f339c000e0483020150f303812b3060401e1a7
  | 7, 1, 4 => 0x84038120c0803c3ce0e04888200f1c8f9e00ab04888201e203838120c0803c344070702444100787a0ee0e59830281007879c0009060041e1e02b03818140803c3c28704870441007878f4e0e04888200f0f1a5c000e060401e1e2933c41c090610c1e1e70702444103983c3ce0e04888200f1c84dc122250004200f0f380052091103c3c2a6
  | 7, 1, 5 => 0x703028100787880e0e04888200f6f3c9c1c09110401e39853bf41c0911078802a70723412100787850e0e04888210907879c000e048401e391430381222008402e3971f82444010803c72e0e04830860f0f101c1c091105c3c4015380004091103c3c2a600070440f0f0a81ac4704888201707879de20e06050200f0f399812220803c3c7a7
  | 7, 1, 6 => 0x3844100782c1ac0007024a8100787981c0911078b24015383812220803c722570487044170787854e00070245a10078798002c04888200f0f33bc1c2208078800d7468243822008403ce4707024441007879c1c090803c3c4d1438007e091103c3c2a60003812220b93454c0004870441e200a981c09060041e1e0d3838130b060401e1e7
  | 7, 1, 7 => 0x7025660c0803c72e00110403c40068758000e048301e1e09b038120c0803c722870702444100787a18e0e3a024441076879c00091109c1e1e1530381222078799c2a7048dc1810078783ae0e04830200f0f0d5c1c09168401e1e34b8b012220803c3c697788381222080e480e0e46824440f1c8a9c1c220803c724006b83812220803c3ca77
  | 7, 1, 8 => 0x70244401080784ae00072b844102c90181c09060401e3920380044100f014800d60723444012c0403ce000702418010b87981c09110403c407938001810078781a1d60702444100b96480e091b830200f0f015c122227280200f0f3c341c09060401e1e707024b80c0803c3cef1070241810078e5c1c0c0803c3c0d25383812222c0403c407
  | 7, 1, 9 => 0x488886100b83c0ae0004830200f0f01d8520911004200f0f38001cae060401e5960702566100787850e0e04830020f0f035cca09060401e1e0eb8001810078780a0d60002418100f1003ac090e088200f1c901c1c0906138020f0f3838440108078800d70702418870803c3ce0e04830201707965c12220805c3c400ebbb81c09110401e397
  | 7, 1, 10 => 0x7024200f0f10050e0e048881e1e150d5c040911004200f0f38381237060401e7070e0880210078781ae6504830200f0f015c0009060403c0520302444100b8780a40707024440f0f25454e0e04830020f0f0e5e1c0e04830200f0f3c00122208078801d77883812100787850e0e11004201703079c120c0805c1e1e0eb82438220803c3cf27
  | 7, 1, 11 => 0x3812220803d22c0e04830200f0f43dc1c09060401e1e653800042208078800d6070244410078787ce09110401e1e3d075c1c22080181e1e12b8381210079843c28707024441007bb472e0e110402e0f0f099e0009110403c0520380012220803c3ce46048302017078780ae004582444100787981222270401e1e0eb8016409060401e1e6
  | 7, 1, 12 => 0x81810078781ac0e048dc18100b879c1222270401e1e02b838120c0807834407000881e1e150343ac0e1b9c4181007879c1c09110401ede20383812220803c72f370002418433c83c3cc3f04888021007879c1cae04830020f0f38243822008403c40707194120c0803d02e000702418010786995609110401e1e793bc41c091103c722a7
  | 7, 1, 13 => 0x3a83812100786c3ce001103c3c05150358000911078802a0eb02444010809c1e1e70705812100787850e7507024184307879c1c7404888200f1cb800120c1c0401e1a60003818140083c3cc0e048882e0f2c8a9c1c36110401e1e12b8244410078780a7a70702428100786c3ce7507024181007869c1c090803c3c284eb8381222078e4802a7
  | 7, 1, 14 => 0x702445110807880e09110401e1e201f1c1c09110401e1e88380018380a0401e1e60003844100307880c8d04888200f0f1e1c1cbb0488802100f3838e809110401eb973a83818140803c3ce091105c1e1e15075c12220805c1e0512b8001cae1103cb22a60002418382183c3cc8d0488802100f075c1c09110401e1e12b838120c0803cec1e7
  | 7, 1, 15 => 0x7024444e0803c42e09110402e270f101c12b334030200f0f380000220803c061e507088200f0f034d2f1207024181007879c1c091110c203920380044100b83c0a0d6048882e0f0f01454e0007030200607879a0c0e04830020f0f38381222082fc1e1e70702418012c03c3ce8d0488802100f015e240e04888201e20380012220f014802a6
  | 7, 2, 0 => 0x7024444e0805c9ae0e04830200f30879c00021103c3c2a06b00012220805c0a40604888200f0f10110e0e46824180107879c1c091b830860f0f38001c09060041e3960483070100786c3ce0e1b088201707879c1c09060403c4006b8001c65048401e1a68983812220803c3ce0e04888200f0f311c1c091b830200f0d380012220807824406
  | 7, 2, 1 => 0x2418380803c72c0e04830200f2b879c12220803c3cf20eb800120c0805c1e05600038ca140803c3cc0007030200f0d0358ea0e04830200f1cb8386e0c0a0401e1e70009012100787850c09110401e3920075c1c09110403c4034b800120c0803c3c12607024a810078784ae8d14824440108079c1c09060403c3920382418100b89c1e1e7
  | 7, 2, 2 => 0x4870441007878d2e22008401e1e06875c000e04830201a203000cc09110401e1e607058120c0803c3ce09110401e051c901c000934030200f0f30391a09110403c1378002444100b83c0ae0e4688820900f1a5c1222270404e0f0f3838120c0803c3c697000381843078781ac0007024200f308a191a09060e0200f0f3c501c09060401e1e7
  | 7, 2, 3 => 0x702444101c9004ae0e04830201e20255c1c09110401e1e7b3838ca090610c1e1e70003844060787854cbb04888201707815c000e04830861e203038120c0805c1e1a700038120c3603c3cc0e060401e1e068d5c1c090a0401e1e1438244410078780af270003812010787850c0e32824181007869c1cae04830201e203838122207879e82a7
  | 7, 2, 4 => 0x8a83812220807880e0e04830201507869c00090e030200f0d303812540805c1e1e7072b844010803cb2e0e04888021066879c00091c0401e1e1430386c09110401e1e70719418140803c3ce22008401e1e02835c000e06050201e203024440108078801d78903812220787854e2404830200f0f0a1cea0e048401e1e143838120c2185c1e1e7
  | 7, 2, 5 => 0x702418010787850f1507024181007879c1c8d110403c4006b8381222008401eb970488802100f01480e0007088203920035800091103c3c1215303812220f0e4802a7048882e270787854e000487018430787981c091b830200f1cb83818100786c3c0d707024441e200a81ae0e0488802101cb39c1c0c0a0402e0f0f3838120c0803cc2287
  | 7, 2, 6 => 0x702418100787968e003202444100f10181c091103c3c2a34b8001c0c0803c720d60003818100787894cf107024180107879e0c0e04830201e2038001c23060401e1e60702445180803c3ce00048882e0f028a980009110401e1e3c303812220803c3d17707025660c0083c3ce000e0302810078798580e04888200f0f383812220803e2c1e7
  | 7, 2, 7 => 0x38120c6903c3cc0e048dc200f0f0a1c000e04830200f30b00844010803c3c0d700190120c0803c3cc000488820170784981c09110402e392038fc12220803c72407072b812220f10054e0004888f2100f101812b3060e0200f0f383812220803ccef270746412220803c3ce09060e0200f0f0a1c002404830200f0f30391a0c0803c3c0d7
  | 7, 2, 8 => 0x4682438220807880e09060e0200f0f101c00090e088203920303812220803c3d1a7074001222080e480e0e048302017078e5c1c09110401f011cb8010609110401e39607024441e2025454e090e030200f0d879c1c6504830200f1cb8391a090f8401e1e707234120c0807880e000702418101c90181c220803c3c1306b838440f0f0a81a357
  | 7, 2, 9 => 0x38441048078d2d1507024440f0f0a9ccc091110c200f0f3a34121c060401e1e707024444e0803c72e00048701810078e581c220803c3c0d853c741c09110401e1e78e03812220803c3ce6559024181007879c1c09110401e670f383812220803c3d1b700038200f0f0a01ac0e1100420170f035c1c09110401e1e393838120c0803c726e7
  | 7, 2, 10 => 0x7234440f0f0a81af0004888200f0f391d170004888200f0f38001c22078e4540d60702420170787850e090e088200f0f04dc1c09110403c4085383812228f0401e1e700038120c0803c64c0e110401e1e12835e0c0e048883c4015383812220803cbe3970719412100787850e0e11004200607879c000e048403c4014303812222e8401e397
  | 7, 2, 11 => 0x723412220f10054e00070244439200a99e20e060401e1e06b800121c0803c3c2860487044010805c3ce0e04888201e20095c0064048881e1e153039660c0803c3c0d707030200f0f0a01ae000702444106f10181d0004888200f48b824441007878d21d74583812220803c3cef107088201e20035dfa0e048401e1e1438001c09080101e1e6
  | 7, 2, 12 => 0x7030200f0f1001ae000702444102689581c0959830201e20383844100b8183c407000241810078683ac0e04830201e203d1c1c09060403c4014382444010805c1e057070241810078784ae0e048882e0f1c8a9c1c09110401e1e403838121007878b228704888200f0f014d2e0e04830202e07879c1c8d0488802101cb82444010803c3c127
  | 7, 2, 13 => 0x243822078e454c0004888200f0f26181c0906040080f0f382438220803c3c25700038120c2703c3cc0004830860f0f0759dc0e110401e1e06bbc41c09060403c407
  | 8, 0, 0 => 0x3f41c09060401e1e7000007e09110401e1e6000001c09110402e4d600000121c110403c4060003a0009110403c40700038120c0805c1e1e700038ca09060401e1e7003e41c09110401e1e7000001c09060403c406003f41c09110403c4070003812220805c3c407000000409110401e1e60000038220803c3c0d60003a00220803c3c0d7000001c0c0803c3c0d60003844100b83c3c0d7
  | 8, 0, 1 => 0x7a83a0009110401e1e80002444430803c3c057000001c2207878540d600038120c0803c3c59700400121c110401e1e7072ec12220805c1e1e80003812220803c3c7a7000381222270401e1e70002444430803c3c1d7000391a09110401e39700000121c060401e1e6070244410078787240800038122208078b24070002438220805c1e1e70740012220805c1e1e807024441007878800d8
  | 8, 0, 2 => 0x3c41c09110401e3977c8381222218401e1e800038122207878b22a78303812220803c3c408003bc1c220803c3c0d700000121c1103c3c2a60702444010803c3c138003f41c091103c3c2a7071d20009110401e1e80003812220b83c3c2a7000391a0911004201e7004015609110401e1e7000001c0911078802a6072b812220803c3c40800039f609110401e1e70740012220803dda1e8
  | 8, 0, 3 => 0x3844010803c3c0d70002444100b83c3c1d70702444430803cbe1e8000001cae110401e5960702444430803c3c7a8000004410078780a0d600000122208078801d60003812220803c3cf2707024444e218401e1e80003812220805c1e5970003812220803c724077783812220805c1e1e8000004410078781a1d6773bc1c09110401e1e8003bc1c09110403c407788391a09110401e1e8
  | 8, 0, 4 => 0x4220803c3c0d600038120c0803d201e70040012220803c3c0577e8381222008401e1e80702444010805c1e1e800000120c0803c3c056000381222358401e1e7770381222008401e1e8000381222008403c4070002444100b83c3c0570040012220803c3c1d7000001222080780a406073ec1222218401e1e80723412220803c3c6987abbc1c09110401e1e800000120c0803c3c1d6
  | 8, 0, 5 => 0x2444100b89c1e1e7072341222218401e1e807024444e0805c1e1e8000381222218401e39700038122208078800d700038122207a403c2a7004481c09110401e1e7000001222078780a2a6071d01222008401e1e8000001c22080181e1e600000122207878541d68a8391a09110401e1e8893c41c09110401e1e80702444010803c3c59800038120c0803c3c1a7000243822008401e1e7
  | 8, 0, 6 => 0x1c0c0a0401e1e60002444010803c3c1d7000001c090610c1e1e6000395c09060401e1e70003812220807880957000001c09060401e1a60702444010803c3c2188abc41c09110401e1e8073ee0009110401e1e8000384410078781a357000395c09110403c4070003812220803c3c69700038120c0803c3c3970000012220805c1e05600038120c0803c3c0d70003812220807872407
  | 8, 0, 7 => 0x3812220805c1e397000395c091103c3c2a7000391a09110403c407000001c09110407240600038120c0803c361e70702444430803c3c408004181c09060401e1e77cbbc1c09110401e1e8000391a220803c3c0d70002444010803c3c057000001c220803c720d600038122207878722a7004181c09110403c407788381222218401e1e800038122207878540d7004541c09110401e1e7
  | 8, 0, 8 => 0x3c41c220803c3c0d70003812220803c3d0a7004181c091103c3c2a7000001c090803c3c286000381222008402e1e7072ed1a09110401e1e80003812220803c3c13700038120c0803c3c4d700234121c110401e1e7074011a09110401e1e800000121c110401e3960003a0009110401e397000391a09060401e1e7000001c09060401e3960740012220803c3cf280723412220805c1e1e8
  | 8, 0, 9 => 0x3812b3060401e1e70003844100b8181e1e77883812220805c1e1e800038120c0803c3c287773c41c09110401e1e8003c41c09110403c407000391a091103c3c2a700038441007878800d70702444010803c3c398000001c091103c722a60003812220807880f470003812220803c3c2570702444010803c3c0d8000001c09110401ede6071d11a09110401e1e807024444e008401e1e8
  | 8, 0, 10 => 0x7024441007878b2408000001c8d11041201e6778391a09110401e1e8003bc1c09110401e3970002438220803c3c4070740012220803c3c408003b81c09110401e1e700038120c0803c3c4077e83812220803c3c4080002444433c8401e1e7072b81222008401e1e87883a0009110401e1e80000012220803c3c7c68903812220805c1e1e8003c41c09060401e1e7000381222078789a2a7
  | 8, 0, 11 => 0x3844430803c3c0d700038e809110401e1e7072341222008401e1e8000381222008401e39700038122207878802a70023412220803c3c0570000012220803c0a3960003812220803c3cf37003c41c091103c3c2a7000397609110401e1e7003d41c09110401e1e7830381222008401e1e80702444012c0401e1e80023412220803c3c1d70000012220803c721d60000012220803c3c886
  | 8, 0, 12 => 0x244410078780a407788381222008401e1e800000120c1c0401e1e60003812220803c72ce7000381222083341e1e7001d41c09060401e1e700024441007878801d7000243822218401e1e700038120c0a0401e1e7000007e09110401e396000001c09060041e1e60702444430805c1e1e87783812220803c3c408000381222218403c407000381222360401e1e7002345209110401e1e7
  | 8, 0, 13 => 0x1c2208078800d60003a0009110401ede7000381237060401e1e70702444100b83c3c258000381222690401e1e7
  | 9, 0, 0 => 0x740012220803c3ce00070241810078799fa0e04888200f0f383812220805c1e1e70003812220807880c0007088200f0f03581c091110c200f0f383812220803c3c4077883812220803c3ce0e04888200f0f135c1c8d04888200f0f38001c09110401e3968303812220803c3ce0e57024441007879c1c09110401e1e1cb83812220803c3c0d7
  | 9, 0, 1 => 0x7024441007a403ce0e04888021007879c0009110401e1e02b00012220803c3c1d67783812220803c3ce0007024440f0f0a981c09110401e1e2cb800121c110401e1e6
  | 10, 0, 0 => 0x1c09110401e1e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7821c1e300000039f000078f800000e7c21c9e300000039e3dfc78c1feff8e7cffffe307ffffffffffff8c1fffffe78f7f1c307f3fe39e3dfc78c1feff8
  | 0, 1 => 0xa58d6f14206b35e3fffffff8c000000000fffe0007ffffffe3ffc7fc1ffff8e7cf7f9e3e7fbff061c203873e01007fff0001fff8000039e3dfc78c1feff8
  | 0, 2 => 0xe7cf7f9e3e7fbff3ffc003fffe00007e78f7f1e307fbfe3fe00007fc000000187080e3cf80c01f9f000078c000000e780001e300000031a39d460c1f0fa8
  | 0, 3 => 0xff8d6f1ff06b35e39f087278f95aae400000001cfffffffffc00078c000000a58d6f14206b35e39e087078c15aae0bdb08c75e1c2618c61c203873e01007
  | 0, 4 => 0xe7cf7f9e30000000003dfe0001feffc18308061c180400ffffffff8fe00007fff0001ff0000003e43e287f01ff050e7821c1c30562b83fe3dfc7fc1feff8
  | 0, 5 => 0xe7cf7f9e307fbff39f3dfe78f9feffcf90f9affc07fcb5ffffffff8c053287a58290f42014ca1ce5c62b9f3e0f057fffd6f1e3000000001c003803e00007
  | 0, 6 => 0xff8fff1ff07fffe3ffc201fffe01003000d6f00006b35e3fe0003ffc000007fff0007fff80000c61f78f873ea551ffff39efff181404f9e3dfc78c000000
  | 0, 7 => 0xfffffffff1a9546c00358c0000a4518e7cfff9e307fffe29635bc5081acd7818308061c180400f9f087278c15aae0183de361c1a9546ffe3ffc78c000000
  | 0, 8 => 0xfffffffff180400fffc003f8c000000fffffffe307fbff3fe000078c000000e7ce7d9e3e7ebfb39e35bc78c1acd78e7b21c7e31d6ab8d69ca43af7e53287
  | 0, 9 => 0x1c07fffe39f3dfe78f9feffca5800c1420422183fff5bc7fffacd78fffffffe307fffe0003ffc0001ffff8fff000fe3f80001f9e3ffc78c1ffff8
  | 0, 10 => 0xa58d6f14206b35e39fc873f8fe00007ff8d6f1e30000003e4fe29ff07ff053007290e00f94ca1c01ffff803ffffffa5fd6ff42feb35ff9e3dfc70c1fcff8
  | 0, 11 => 0xa58c6d14206a35a3ffca73ffff5bae7c68f7718307d3ee3fe35bc7fc1acd78ffc0001ffe000003ffc0007ffe00000e7c0001e3e0000039e000070c000000
  | 0, 12 => 0xe7c39efe3e57ebdfffffffffc605013ffffff1fffffffe3ffc87278c000000fff29cffffd6eb9f9f000078f800000e7f21cfe3fd6ab9f9fc873f8c000000
  | 0, 13 => 0xffff7f1e3000000060378c0700a5518ff8fff1ff02954639f39d478f9f0fa8e78e7d1c307e3fa39f0a73f8c053287000290e00014ca1fff3ffe78c000000
  | 0, 14 => 0xc68f7f18307f3fe29635bc5081acd78fffffffff07fffe3fffdfc7ffffcff8e7ce751e3e7c3ea1090842287852284ff80001ff00000039e087078c15aae0
  | 0, 15 => 0xff8fff1e307fffe3fffffff8c1acd78000000000e7ebfb000000000395aae4fffffffe3e00001060c609870605013e7ce7d9e30000000000000073facd78
  | 1, 0 => 0xff8fff1e306b35e3ffc0007ffe00007fffffffe3000c01c000000000000000fffffffe30291463fffffff8fe00000e7c21c1e3e56ab80003dfc0001fcff8
  | 1, 1 => 0xfffffffe30000003ffffffffc60f057fffd6f1fffeb35e31b39d668f9f2facfffffffe3003c15f9f3dfc78f9fcff8f93f9affc1ffcb5c000000073e00000
  | 1, 2 => 0xf90f8a1fc07fcb5fffc609ffc6050134242108a1e148a131b39d660f9f0facfff29cfff180400fffffffffc6a0508183c6101c1a81422960000508000000
  | 1, 3 => 0xfffffffe30291463e43e29ff01ff053007000000f800003fe3fffffc1fffff000fff00007fffe3fffffff8c000007004000800e0000100000000039feffc
  | 1, 4 => 0x18718ae3cf83c15c60f78d8700a5518000000000e7fbff39f0e7bf8c000000ff8fff1e30000003e43e2bff01ff057fffffffff02954639f3dfe78c000000
  | 1, 5 => 0x183de301c1a95463ffc8727fff5aae4e7f21c9e3fd6ab93ffc00078fe00000fffe751e30000003ffc0007ffe0100300000001cfffffe3ffc201fffe01003
  | 1, 6 => 0xf93f8a7fc1ffc14c0000000739ffffcfffffffe3f80001c000003800000007ffcfff9ffe7ffff3fffffc78c000000fff0807e30000000000000073e53287
  | 1, 7 => 0xbdbdef75e1eb75ed680a402f4053280fffffffe307f3fe3fe3ffc7fc1acd78ffff7f9fffffbff3edfe6bff41ff2d0e7c21c1e3e562b839f0a73f8f95bae7
  | 1, 8 => 0xe7c21c9e3e00001297f5bfd0bfacd7f00000001cfff3fe060c62b87060f057fffffffff180400f9fc873f8ff5aae7e7c39efe3003c15f1a39d460c1f0fa8
  | 1, 9 => 0xfff290fe3014ca1c00358c0000a4518e7cd6f1e3e6b35e00000000701ffff8004000800e00001001c003803e00007007000000f800000003ffe0001ffffc
  | 1, 10 => 0xf7f80007fbff3ffc62bf8c00f057ff8fff1e307fbfe3ffc003fffe00007fff0009fff8000139e39d470c1f0fa8fffffffe3001404fffc201ffc601003
  | 1, 11 => 0xe7c21c9e3e56ab939f085078f950aa0ffbfff7ff1ffffeffffffff8c001003e7c21c9e3fd6ab9fe4ffac7f07ff558183d6301c1a91463e43e287f07ff053
  | 1, 12 => 0xc6fe75183ffc3ea061c60b8f3e0701718308061c180400c000000073ff0fa8e7c21c9e3e57ebdfffffffffc653287003000600180000c60378c0700a5518
  | 1, 13 => 0xfffffffe307c3ea3fffffff8c1fcff8a58c6514206834a3fffffc7fffffff8000fffe0007fffe3fffffff8c60000300000001cfd6eb9f9f0873f8f95aae7
  | 1, 14 => 0xffffff9ffffffff169c8402f7e50280fffffffffffc3ea169c0002f7e0000000000001cf94ca1c00062b80000f057fffffffe306b35e3fe3ffc7fc1ffff8
  | 1, 15 => 0x14ca1c000000070605013ffffffffff800003ffc609fffe05013fffe7d9ffffebfb169ca43a84050280fffffffe3e7ebfb3ff3ffe7ff9ffffc
  | 2, 0 => 0x1c180400ffffffff8f95aae400000001cf80c01ffe3ffc7fc1ffff8debef579f1fc7eaffffdfe7ffffeffca58d6f14206834a3fff9d47ffff0fa8
  | 2, 1 => 0xf80001ffffffffff9ffffcffffffffffffffe0000201800001003ffcfff1ffe7fffe0000000073e0f057a58deff4206bf5ffffffffffc1ffff8
  | 2, 2 => 0x183290e1c194ca1f9f0a73f8f95bae7ffffffffffeb35e3fffffff8c1acd78ffffffffff80c01ffffffff8f9feffcdefe751bfffc3ea000000000000f057
  | 2, 3 => 0x39f31b478f9a8d68ffffffffffff3fe3fffffff8f9feffc000080e00000c01c000609800005013fff080ffff80c01f1a3bd7e0c1f3faf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2b765007bfbcee0001c00c8000000002b025007bf1cee0001c6bfe0000c47ffffffff8000311fffffffffdb7ff7ffc00000079f14aa00
  | 0, 1 => 0xadd94fb4a2e331f7ffffff8000000000006bfe0000c47fff8bfc17ff5fff8201c00fbe7e52a9f54fdaff840e311fffff9401ffff3b803fffffffffffffff
  | 0, 2 => 0xadd94fbefef3b9f7ffe53effffcee7dadd94fbefef3b9f7f8a5007ff5cee000000000248008000070000000000000ac09401efc73b80358bbc164d5f1f82
  | 0, 3 => 0xfe29401ffd73b80007003279f94aa640000001fffffffffffe500000000000ac094014a063300000000079f14aa0053e6bcd5234e6799489ac1040431182
  | 0, 4 => 0xadd94fa00000000000003e80000007d5226b041010c460bffffff800a0007dfff9401ffd73b803e03e007f21ff00001c00c9c36522993f8a5007ff5cee00
  | 0, 5 => 0x1c00fa0000001f6b725327bf9cee64f80fb05fc87fc60bffffff800031182addff054a2ef7608a7443e9b2a0e07dfff94fa00000000007403e800a0007d
  | 0, 6 => 0xffffffffffffffffffffc17ffffff8200000fa0000001f7f8a53efff5cee7dfff9433ffff3b867ffffff860eb55ff29d10fa080810066b02500000000000
  | 0, 7 => 0xffffffe181ad566ff8ffcd8606b559b01c6bcc0000c460ab7253252898cc64fe3ff04181ad560807003279f14aa00fe3ff36181ad566ff8bfc1000000000
  | 0, 8 => 0xffffffe1010c460bffe53e800000000ffffffe0000001f7f8a500000000000d7eefcdf7f7eff9ab025007bf1cee000010033e7cd2a865489ac12d7473382
  | 0, 9 => 0x1ffd7ffe0bfffffffffffffff01c00c9422422193ffe5007fffcee00ffffffe0000c4608001ac1000031182fff94fa0028001f4001ac1000031182
  | 0, 10 => 0xadd94014a2e3300007403e800a0007dfe29400000000003e8bec17f25ff18201d6bfe0028c47fc075aff800a311ffac094014a0633003ffffc176dffdf82
  | 0, 11 => 0x85c84c9422623191489ac17df57bb82fe3ff379b5fd7e6fffe53effffcee7dffe9401fff73b803ffe53effffcee7d01c0001e7e52a803ffe50076dfcce00
  | 0, 12 => 0x1c00fbe7e52a9f7ffffff820204019fffff05ffffffe0bffe53200000000001c00c9e7e52a993ffe5007fffcee0001d00fbe7ed2a9f407403e800000000
  | 0, 13 => 0xffffffe000000003f8bfc10604b5582fe2ff041812d560b5fbbc17dfdfbf82d7eefcdd377e7f98071af30000311820006b040000c460bffbff3000000000
  | 0, 14 => 0xd62efff9357c7ffeb7653ed2818cc00fffffffffd7ffe0bfffffffffffffffadd9401efef3b801489ac12d7473382fff9401ffff3b80007003279f94aa64
  | 0, 15 => 0xfe2ff040000c460bffffff80000007d0000001f7f7eff9800000079f94aa64ffffffe002000190a0440c820204019d7eefcc0000000000000007fffcee7d
  | 1, 0 => 0xfe2ff054a0633003ffe5007fffcee7dffffffe00000000007403e800a0007dffffffe080a11067ffffff800a0000001c0001e7e52a800001aff8000311ff
  | 1, 1 => 0xffffffe0028001f7ffffff82020407dfff94fbffff3b9f758bbc16df5f3f82ffffffe0000001f7ffffffffffffffffa2fb05fc97fc6080000007fffcee00
  | 1, 2 => 0xf80f801fc87fc60bffe50c8202040190000000a5c1088035fbbf364ddf1fe653e6bcc1010c460bffffff8606b5582fe3ff04181ad560ab76500528b8cc00
  | 1, 3 => 0xffffffe181ad566fe03ec17f21ff18201d0000002800003f8bfc17ff5fff820006bfe0000c47ffffffff80000007d01c00c80020001900000007bfbcee7d
  | 1, 4 => 0xfa2480081f7f8ffcd8604b55820000001ffffffffc07003e800000000ffffffe000000003e03e007f21ff000ffffffe1812d560bffffff800000000
  | 1, 5 => 0xfe3ff04181ad560bffe5327fffcee6401d00c9e7ed2a993ffe500000a00000fffff04000000003ffe5007ffffff820000001ffffffe0bffe5007fffcee00
  | 1, 6 => 0xf80f801fc87fc0000000007ffdfffe6ffffffe00000000000003e80000007dffeffcdfff7fff9bffffc1000000000fffff040000000000000007ffffff82
  | 1, 7 => 0xadd94fb4a2e331f5489ac12d7473382ffffffe0000c47fff8bfc17ff5cee00fff94fbffff3b9f7e8bec17f75ff38201c00c9e7e52a99007003279f94aa64
  | 1, 8 => 0x1c00c8002000192b7653ed28b8cc7d0000001ffffffffca0443e82020407dffffffe00000000007003279f94aa6401c00fa0000001f75ffbffe4dff1fff
  | 1, 9 => 0xfffff040000c460ab0650c820284419add94fbefef3b9f40000007ffffffff01d00fa0028001f400000000000000001d00fa0028001f4001af30000311e6
  | 1, 10 => 0x6bfe0000c47ffffe53e80000007dfe2ff05efc73b803ffe5007fffcee00fff94c9ffff3b993ffffc176dffdf82ffffffe000000067ffffc1040431182
  | 1, 11 => 0x1d00fbe7ed2a9f407000079f94aa00fe2ff05ffd7ffe0bffffff80003118201c00c9e7ed2a9f7f8ffc17f27ff582fe3ff36181ad566fe03e007f25ff182
  | 1, 12 => 0xd7fef05937fc7e08a0440c8b220601900000000000000000000007ffffff8201c00c9e7e52a9f7ffffff8404311820010032000800067f8ffcd8606b559b
  | 1, 13 => 0xfffffff9357c7e0bfffffff6dffdfffadd94014a2e33003fffffffffffffff0006bfe0000c460bffffff8002000190000001f7f5eef9807003ef9f94aa7d
  | 1, 14 => 0xfffffcdfffffff99489ac12d7473382fffffffffffffe094880002d74422000000000b5d1cce0800003e80000007dfffffff4a2e331f7ffbff37ffdfffe6
  | 1, 15 => 0xc4608000000020204019fffffffffff3b803ffe50cffffcee19fffffcdfffffff99489ac1245471382ffffffff7f7eff9bfffffffffffffff
  | 2, 0 => 0x1010c460bfffffff9f94aa640000000248008003ffffc17ffffff82d62ef059357c7e0bfffffffffffffffadd94fb020603003ffffc17ffffff82
  | 2, 1 => 0x28001f7fffffffffdfffe6fffffffffffffe08001ac1000031182ffeff05fff7ffe080000001b2a0e07dadd94fb4a2e331f7fffffffffffffff
  | 2, 2 => 0x5226b041010c4608071af379f97bbe6fffffffffff3b9f7ffffffd2818cc00ffffffe248008003fffffffbfbcee7dd62ef05b7d7cfe0800000000000007d
  | 2, 3 => 0x35fa1327dfdcae64fffffffffffffffffffffffffffffff000000000000000000000c800000019fff9401ffff3b80358bbc164d5f1f82
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 287 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 287 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 287 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 287 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 156
  | 6 => 1626
  | 7 => 3203
  | 8 => 954
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff10f8a8fb3bbd59e3606d5ecd4e785ba9f5cf5762385cc94747c4622fbc61351f480c9a15854415
  | 5, 0 => 0x7f9e02f77ed0fa0c7930cb0a786a026e7720cf9b75a2a1ec749d899873f131c073d2ff0f73ba90e671e659f5715b49c36bfcf6106b3eee006ade0f2b6a0d233668cdddfa66ead5f463a6fd036172128d60fcfdaa5fe84f5f5fe614695e9793d45c72fc7a5a5781ef58b44ed6578232f45083bd5c4f648b424f27bdb64e4dfdfb4d4d18db4d0bc294479b88a043b0e53940ba5b35409e94a63974ad0b38b6d6a1389162b62f6021db2e84ddbc2e39435a26e196ad263f688722f9101d22b9ef67215a332e21495c721c8b7dae193b46d31598b64e13c2d01a0f4b673a0d9a27830c1556030b3487410b13545c09c9aa6b0861da4c07f3ba8d06a62c2801cd445f
  | 5, 1 => 0xd6be3847d69f59ffd2185a9bd062f2d2cde8339dcd0e26c3cc1c4a63c7ae03d4c7395680c68e6c9ac46972bcc298e42fc2639d51c14ffe70c1336b5fbdbe9fe7bbcd2f7ebb16874fb9587198b68a9f5eb6692797b666f33ab4430294b224710fb17516b2b0b3df0bafae5a2daf3ed320af32f2b1ab733582a9a55230a81ce023a7e2ec0ba6550662a4da0051a4899814a3d96d45a34c7203a25f2029a248c7eda19fa58f9bd7d56a99a7360698fb5e1f988dd4b49701f5f2960dac17957c52bb93393c8a91a3b17290e1e3558e8283ed8e40d00d8e1cae688c65d0ed8b9525278a4e37df88e4a3da8870f10385a9d6108473bc7b83e57ea98371440981b0a351
  | 5, 2 => 0xffa852fdfec16b18fb098fc9fadf2db3fa99a455f95f474df7e525e7f4cab77cf3aee9dcf018a66aee43942eee1b7bdfebf85907e909edbfe6c76b2ee6475af5e3824310e30f16a6e1e2ea60e08cdb8ddf245cfcdd1a5b1cdc4e4287dbfdd191db2abd20da8323adda716b2dd8616474
  | 6, 0 => 0x9f6371f099f228409982feb08fb8ac208c070ee08b5638a089390b1083610fb08265c8d07f9afc107db8a2d07bef69807abe9a007793dee075b3a91073b4383073ac27f073821660722e32e06c31f25065f9d9b064c177706444d740604c1e905fcea2e05f9be0505f8231305f302d605d7b71505c7a4b10590e222057a2f1c05511247051c9caf04fa55030453e2e2043ed90004100dba040ca78903ed4ecf03ecc48203c1d79e03ac1ede038defbf038ad5ca03600871035a991903343bea032bc7600313758302f4eecb01f8881c01f7dece019b9df00184d806016b967401683d6f0104b42a00f8abef00c78cfd00c74f9c0090f864008af60f00872cba
  | 6, 1 => 0x154b1a541539a85414ff055414f6b44914916604148639ca14483f5f14230f8813bce07913a9104d13899578131170d5129e1cc311da319411d241071171be90113d839b111f1c1710aa6d7610391b980fc04b3d0fb71aff0f6ea3620f66ac310f4b55240efd143c0eea62820ed48efb0eccb7400e8e74580e83e1d40e4ca7ae0e49fc2e0e33c7b90e0bc0f10e05a7cb0dcc87210dcb04cb0d891f440d5e83790d15d59f0d105dff0c8fe1390c88dff00c74e9f20c627c780c509d380c4514960c3b8fae0c1e936e0bfc7ea50bf9d2f00bf6166a0bdd704c0bd620ca0bc762e50b5bf53d0b2ce6710ab245c60ab1918c0ab0025c0aa1a23b0a42f4950a1b7fb1
  | 6, 2 => 0x1e7826c11e732f6a1e21e0af1e08e4c21df565bf1de8e6291dc91dab1d906ddf1d5af3161d2538f01d15a44f1cc56c541cb89f2e1c39690e1c281eaa1bfdf2541be18ad71bd52b471bc9faa71bba3a531b92964a1b8f23d61b8b54171b30b61d1b1120bc1b06eb1a1b0216911ae554351ae232181ae042511abc21a51a8ad68619b17dd419a4c6871971f02b195cab851958e8ff194fa7a3191955ba18fa752117e7234017ba9f93179fae16177905e41761b3ab1725f176171629e016e8856016d6d09316be58de16b3b75a16a17da9169da8f0167f55ad167c6b5416754f001658ec561654c0e9160be5361603466915dcf01715bdf7a21562d6e1155e02fc
  | 6, 3 => 0x2613f8da25c887c425a59cc325a06476259d9ae02567a7af255b6460254e95f52549d6ff253e0ff1251e2ebd25109b8a24f7fe9d24d7236b24a7c73324a0cddd244bec262426e824241e87be241394c3240f47cf23f7478023f3f89623f3022e2374b2842373e1a22365e8322336d75523158b60230db3a522fcff5b22f9de8222d0072922ced8f7229733a9228c2877228932ab22640686223ee0df21f40ce021c7734e2175157d2135cd2b2114c49120fc733420b4edca20a5f0b4209b5dd3208d6524206011b0205b78dc2039fdd71ff72a8a1fe38b0f1fca6fd01fb469791efaff231ef327681eef9d831ee939b11edeee741ece321d1ece03f61eb1b33e
  | 6, 4 => 0x2d802aa72d4c458d2d3b2d7b2ce8af752cae63a52ca9e7022ca7cc942ca20f472c219f472c1f54352bedc5d12baf86882ba104452b425ff52b3aadc32b2b48092b1e007a2ae7ecf32ac984862ac264322ab45a3c2ab07c2d2aaf500d2aa5d5152a99e8bb2a836b2f2a7da93b2a6d1ed72a637b872a4f350e2a258d9229f9284529f473a129d1482d29c0290029b679362966816e2930cd80292d610328d82d2228b37aec28ae58f328adf34628a91606289ee267288252a728638cdd27f25011277e7a29276eca5b274a073b272e6faf272c2a21272b2b13271b5b8a27178b9826e205fd26dfeebf26a277a9268b436d267f5c7e264c30bb263f8ca32637ab7f
  | 6, 5 => 0x368f5df8366e59d636350945358890f43566f3ff3543c16a350728703502801f34f6276b34e063fb34bd92e334bd11df34ba70c634ab5128347e4e513469b779344a51a9342e445d340d192a33d936f533d88edc33cde185339a36b6337a7273335349a03345727e33337a0f331b23c233049af532fc7e7c32951f293293b4003286b5d8322077453213e06331fca2f931ea124231e47cb631dc594c317b08ab3177b817314fc4ae3121414b311f4b19305fb15d305a7d0330209e242ff4912c2f910b522f7ad77c2f340ceb2f1d2aec2f0108bc2ef612802ee597d32eca00c82e9f17e82e6329672e5295f42e05d9f22df9c82e2dd8c8a02da3dd682d979a2b
  | 6, 6 => 0x40ff1b9840f3c12140e53e2d40c8fdac40649337401fff6f3f7baa283f5c80f43f2f92743ef471763ecf290a3e3b64933e13bb533e1249613de77ffd3d9c7fa53d7b1e3a3d45543c3d39fb983c5ac6be3c1f75ad3c153f903c14be8c3c121d733c0629fa3bcfa0093bcc4b8e3b4d542b3ae7efa03ad21f203ac7bd893aaaf6cd3a915e303a811f743a6690353a542b293a151ed139feb07539fb5db839f7395239bddf0e396aa3ac395b5c7c3947cee83932175d38ebfee638d4220938c5dcdc38936b67387313593847a99f37d4b87337acd33a378e1227377e5c10377b881b377afe023746e61436dfdc6336de334036d2842936d02bb336ba3dd336b37f74
  | 6, 7 => 0x4aed2f234abadb504aae39904a540a034a2584894a08c08b49d9016149aedbdd49473550492ad1c149223b6c48facd0148893a7a486bcade486391854827dc2e481df1fe47d3bad747af81c04770fbb5473f86db473265e847137bd54707790446e5253646ce433746c9a4a546b42da146a72acb46938914464d026a45dde1b545b84e3845543e72454a1d3e453ebef44535bd8944e4030b44d7d65b4459c9ea43d2b79243aebfc643a5743a439fe1f54323f83b4317df3142dc18ef42b5338a42ad9c6542a500d842a02332429e41fd428154b44264420442432247422ec1864203d1a741f7da5c41ca8ebf41826078414ee5ff411799b941158bbb410be4d8
  | 6, 8 => 0x546f0da55409510f53d08df853c335be5399d207535697805302f5f352fc81ae52fbdcbc52f634d052f57cc052bc80995292eaea528fc2be52835df8527d19fe51e23a1951c993fb51bee76f50e013e250d8007850a2dad3508ffb20508a642d504483b25038ff2e50350d14502e59365026fcf750242ba45021f8ef4ffd11bb4fe0e7274fc04c154fa68d134f85d0be4f62909c4f590b934f4953c84f37d1434ec0a8e14e7fb4604e4076434e240b844dcd1f6b4dc98a5c4dc7addc4dae235d4d8c41624cef1b0a4cee613d4ca3c5b04c7702134c6b89114c53151f4c3bafb84c363c324c0d8bce4bfbcd8a4ba4300f4b6882954b4f5d6f4b1d7aff4af4a553
  | 6, 9 => 0x5fa5e51f5fa1c0d25f3c4d2a5f06e1195ef4833c5e9075435e886c8d5e4a7bac5e498fb65e23d37a5e0d39645e0b954b5e037ceb5dfe1ab55da858db5d41f4ae5d3edab75d0338e85d0097cf5c8e153c5c7861e05c6148365c06262e5c02f4d05b525b565b5076415b3107605b2ea5385b1034de5abd7cdb5ab12b455a8d313a5a725d7959ea979759c0e6e659b11a8759a1a395597f8b875948ea5958fd6b2c58f183a258e22eee58dfce3b58bcfd2358a4d1995840b374581dc9b757c8fdb757c70ba957c6554357c0fe855743c5bf5738c8965730b19a56c687de55ff9d9555cf618c55c4d39e55968e4a557462b95532c42f54af237854ae7981549cf2f9
  | 6, 10 => 0x685f1889685c2d1b683eba2167c4504e67ae2a066788936a67734ea9674ba19167451e9a670e9ddc66f4a31c66edd0ee66c8e84266427f576617a20d661467a165fd309065e8fa2865c9f8ff65a4e0c365a4186a657e37b6655c0cb1653d59ad64f83f6464e8f0ee64ba1bf664a033556493b3bf64861f76645003e564467a63641bda8a64042d6a63d00e8d63636cc46336f55962ff20d762dd61f262ce934a62b9bb7962818df8627876cb623d605b623aced36215298861d91fd661ce6deb61cdae8661bd266561b509d261a21006611ba7c460f9504260a05d56608a66a26077527d604ccd44601b5b2f6014a9d05ff0e7995fe2391e5fd8d2225fc3552a
  | 6, 11 => 0x73ce6d837397d8a37352a4ba7319797c72b80ce972b0ab21722375c47201d8f771d87ce671ad8d9d70fa02a470ee854a70e205b470c9b277709f4137703fd8c9702be2877020915d700363b56f91a6b86f6dd1346f1ebc866ee241d66ed79add6e5d80296e29de0a6e1997f16e043c1e6d654adf6d38c5926d362aea6d2aed1f6d293e1e6d257b046d21a5ac6d1e17b56d0bd4a06cfdf9886ceeaf4b6ccb175c6cb2e7f36c76c0d66c4aae496c2afe536bf9638b6b573b576b5400eb6b2ed6a86b0a9be56adda5806a4bd69369ea755169d023786995a67d69904ec96936f60d6933fe8c690bd84069061cbf69026e7468ea44c068aa067968784c26686f9e9f
  | 6, 12 => 0x7ebfb6277eb41d197ea5bb677e92c19b7e520dd27dd14b2e7dbb4e8e7d6663457d4854997d3a2b8e7d3628a07d275ffb7d013ea67cf4a08a7ca423e57ca333557c7c410c7c5e851e7c2cfebf7c21e74a7c054cb37bf792ae7b8126d87b2c2ecd7b14850f7b1432be7ab8ae8e7a7568d87a32a6437a0fb99679bf63cc79b6bef1798c4f9b797ec6d1796ff81379630c42794458b578f74df578eb4ea278b04d887848bbbf782415f17812ba8177fa924477f5b63a77eac07677ea519077d6596377783e0a76f59f10769d4aa5768b69a975deda8175be51af75a998207573568e74f6c07174d14c2a74b1b01a7481d01a7455a635744da56b74297a2b73f82e44
  | 6, 13 => 0x891d6740890f0f9a8904b20688dff3ec889e154d8895935388931dff8892843e8888c9e788699665881f883d87ecabec87dcf20087d78b4387cf78cd87bb00b2877a8ff9870524e88701552986b1f5a6868658128657072b86219c6085daf65585a350f08599a8558548a4a38512fb3b84fccbd184f9a9b4849fc7968480f4bf8464003e84353f2f83f6e21a83f3b66383b9ab61833bb76a830853a2830677ff830604af8305193682ecbe89823172d882064d6581aacd8b819f4d85815020c1813595dc8096cd49808545538078d6488077cc20801ab2f27ff29c7e7fefd26c7fd9ddf77fcd66a47fba106a7f57746a7f39b5777f2e06107f0dcb9c7eed863f
  | 6, 14 => 0x936856f492e5915892e1793392dd78f892c08da292aaad0092aaa1b1923b3f2f92225fe191fec2ef91c1c36e91b38df491a2dd9b91590726914b1dc690c5414090a13530904ee2a89047f60c901dc8458fea30eb8fc9a9748fa262c18f912d658f8c43db8f7f1f4b8f508dfb8f3e0c0d8f2f69968eeaf95b8ee54ea38ea83f4a8e6a85208e438bd78e1c9a678e0cb6028df9a1dd8de60bc78d8ff2cc8d8aaf428d36604d8d0b11f28ca051508c82584d8c73f4aa8c5e82c98c0b847c8b937bba8b8de4ab8b85cc4b8b64e4658adbcc928acac2668aab7a3f8a7a9a9d8a5041d08a3f86018a3672408a20bf1289fd17fc8999b24389891f858968a6008959450a
  | 6, 15 => 0x9daf83b79d9d00759d43c2f59d3a56e89d1d8f9f9d13f6189ce633969ccc00a99caac1ff9c6696d19c60bce39c18e74f9be899e99be368fd9be246699bdd91c59ba4ceae9b66ff6a9b39fd939b0c88fc9af2a3719ab242fe9aa59b5e9aa472259aa10ac59a9c99109a77a5109a75c6029a24743799e47e9199dead8999c8a8af99b553cb99428cac99149a6e98c2469f98746191986a0d9098281c749809dc9897af11c7979a14f19787bc0e97879679972a7c9e96c52dee967c1ecf96350a4a96324787961320a6960d5e329579961a956462af955cffc69552255f95514e8a95233bf994eb43d994bce7df94a5a0c99490ed3c944b7002940e2947937e4275
  | 6, 16 => 0xa8fc3611a8e82b79a8cb6c5ca8c9bb1fa8787c1ca870a461a84ff2a4a80e6506a7dfc29da7a87345a776d3dea73911c8a7303796a71170a7a70e9efba68a63d8a67b8ad8a662b7c0a6595795a6512ef0a5c1ad00a59a5c9ea5789587a521ba5fa4ff673ca4f45d4ca4edb26fa46e5771a46ba2c5a45d9fbfa449e919a4099569a3f57703a3e92749a3c65131a338e2d2a30f4518a2f5a5eea2f0ff14a2eea8b4a2e8117fa2d223d8a28f5f55a25f2029a2427353a1745b98a143bc1ba13995cea11d2b0fa093a6d9a053cb34a0475e609fdd701e9fa621f09f3f73b09f3ddd219eccf3839ebb97029eb63d339eb61dfa9eb5ddb99eaf6edf9e25990e9dc582a9
  | 6, 17 => 0xb34b2de9b329a0b7b3277d66b2b7afb9b2b1c5a5b2ac7dddb273a5d2b253334bb24db15bb23fa5b7b235699ab2172202b18b9460b15e8999b0e90067b0e5bad3b09aa2e2b088540fb0735eeab0512c3ab037fa42b026540baffcd977afa43204af7d733faf6a0dd7af2319bcaf1df0dbaef8575eaeeaf629aedfb14faec8e3d2ae664ba8ae27c4c3adb0c883ad7cdb6bad63bdecacf5d050acdbf53eac7a7c54ac637b96ac420587ac1ef04fabd50b32ab8bfbb6ab79fa39ab62e702aafcb5c9aaf860f8aabd402daa7b60d7aa6ee141aa4d529baa3f0086aa38d0a2aa25bc7daa14d430a9e10311a9e0dc83a9cd74b3a99321c4a9894a88a964a63fa94a4e01
  | 6, 18 => 0xbe73ae50be23ea0bbe03bb70bdd5bfc6bdca456cbd78115abd3d3276bd15572dbcf58462bcb5f9c4bc679e03bc39d56abbd29a59bbd2514abba68f4ebb97fa01bb58141fbafb6840bae3eb25bada0a70ba4dfefdba38a4b1ba0cc872ba04a7adb9f38b9eb9bdb02db9aa216db9695cedb937eaefb903f315b8ff3bd1b8ce435ab8c5fdefb8c42226b8644aadb84d11c6b7f15eefb7e82a09b7e000bcb7c0d643b71c01a3b6ef0feab6e26042b6d53026b6cadda7b69694e0b62a2f81b62064adb617068eb5b72fb0b574c2ceb5587166b49e51aeb48f9b0eb48889eab45eeef7b4458a1bb4394d58b42a8f73b41441d5b40f2c7fb3f4c573b3d3248eb399b234
  | 6, 19 => 0xc7e9128dc7e568fcc7e2374ec7dbf01bc7adf1c2c78c2a4ec75b09abc6da3b61c6d8befcc679fc1dc6698c6fc65f438bc5d8dd0ec58c89d2c582f02bc569ffc6c557ea94c5432be8c521f219c51c954fc51b9151c4f3ab3cc4de9ae4c4931119c436520ec430a664c3da8eebc3c2f545c3bf4ab0c39e1bcfc38b07aac3719e11c2d474bfc2c8018dc2ab5cacc27e854dc2468550c229b79cc20e0af9c1f2a3d0c1f018d1c1daedadc181ff86c15c545ac10820e4c09075edc05fca4bc05829c5c056c947c0299467c021bcacbfa4fd38bfa4be73bf81124fbf78734abf5c1bc2bf3f53c7bf27ec29bee9fe29bee24793be9c0350be94a216be8fa449be78106e
  | 6, 20 => 0xd3e5f99dd3e50720d3cf3014d38c8742d37f3e32d32283fcd2fae4e7d23da449d1c5a1a2d1a65019d18f0343d1812503d16ec878d1424602d12085f0d1130627d10788add079e694d07870dcd077163ad0654d0ad03020a3cfcb6d60cfc8eff6cfa2773acf994254cf7f976bcf425560cdfa877ccdc9abd4cdb567a1cd934414cd8addbacd57a29bcd3bc755ccd0c62cccb1f914cc9c2c20cc91a8d6cc77e65ccc700ea1cc4b3da9cc3c097fcbed538fcbdba7becbca0834cad2adadcad21c58cabf0833ca8c70f4ca52e1a4ca4d99acca4422daca2c216cca225309ca01e845c9e681e5c978b7d7c95db825c90fa1e4c85a370ec84b32a1c827eabec803b5f7
  | 6, 21 => 0xde06de7fdda3b72cdd7a553fdcfe1c20dcfbce98dcd78abddca0403bdc631357dc089746dbe06c38dbcf4ee0dbcf249ddbcd1d99dbc78eb0dbbed725dba2d640dba08007db7964c7db645fe5db3cb3cddb382d48db1403dadb0dd160db05fce6daeaaf34dae03706dac6715bda529194da4ef925da3e1979da3cbbacd9b5441ad971a4d2d8d1bd2cd8ce7b18d8cd9ce2d89dbbeed8886d67d8870bbbd7e64eb4d7e062c0d7d47c79d7452ad5d7157124d6f675abd6da56a0d6d199d3d6998fe2d64c0a7fd63c725dd62cfa77d5da2d02d5d849b9d5cd3068d5c6639cd5b4d3bbd587dd91d55324bed54c9a81d5215881d4e6db63d481eeaad40cb338d3fc43b7
  | 6, 22 => 0xe75fcc35e6f910cae6f299dae69d3e2ae65a51fae65392e9e6484d4fe633820fe6261a72e5fdb24ee5c2fc74e59a4bdce599c35fe580f6c7e55a7303e53bc2dee53adf08e513dfb5e4e004dee4d0262ae4ceb050e4cca1b0e4c6ae8ce4b9580ee480fb28e464afa2e444dc35e3f7ece8e3d40551e39955eee3963e6de3592adce309b34ee2c3b4e5e22032ebe2164050e1e45cd1e1e13e57e1b8bf47e17ac4dce14aec65e12b67e9e10ed7f2e10d16ace0a9ccc6e073aa66e04dc40ce0233aeddfed5a42dfdfcc3edfd67f4fdfc26d5edfb97914df3a5626df140b43def5075fdee9c967de94fcc8de8c0f1ade6d1dd1de6b4fc7de4beef0de3bccebde38dacb
  | 6, 23 => 0xf1c12ee1f1b8a16ef145765ff11fa822f113d177f0e8e450f0986daff08c0475f087dc11f085e7c9f04017e2efde2bb5efb15abdef2de1d9ef1206daeee56f35eeb73f32ee8b407eee839dc7ee655f30ee359665edbd4449ed9ff9fced055d2decfac2aaecf05516ec8faf72ec5c465aec3bac37ec3306f5ec227727ec10bf53ec02b0d9ebdcd774ebd2e762ebbc5c4febb1ca7aebb11d6beb9e1ad9eb7f08eaeb4beae4eb3f22ebeb220e88eb01a236eaf1029bea8d40fdea8142f2e9bc24cae9b4e3c7e96e976ee9623ff8e9531576e938eb04e9141054e8e0fa4de8dddd19e880f709e87487cde84ec59de83ba842e80c953ee80a176fe8017973e766e2a3
  | 6, 24 => 0xfc28a425fc1506acfc0b60dafc02cecffbe63620fbd93b0afbd78d93fbb7674dfb449515fb1e759bfb079d72fad3ffe0fa8fabc2fa31b051fa0a9ec2f9cda749f9b896f1f9b3000af96fa2eff92c97fdf9104e1bf90dcc07f8c9e15bf88ec2eef828deddf7d73ad2f790e489f781ec89f7340bb8f6f0178af6eaf213f6e568f1f69d1762f60fd2ddf5a67af9f5a2c985f56a71faf5258c34f524d58ef512781cf4c724f9f4b71039f47ae687f46d7b23f4526f57f42c8a9bf425087ff3bcae95f3803ce8f353e2dff334dedcf32a7d12f3190e73f3167298f30184faf2e5cb03f2bc0c90f2b71531f2aa959bf27df1cdf2764c7cf275fa9cf260ea44f25b3195
  | 6, 25 => 0xfff0e45effb23e23ff9192a1ff52d6abff10e480ff0d80a2feeb5f80fed47da8fec4a205feb5ed12feae66dcfea970dcfea4145afe909fc7fe6b7671fe4ae920fe206f27fdf9659afdf4a2a0fd765139fd75ab3dfccdb276fcb18230fc813e75fc781e55fc4d0d9c
  | 7, 0 => 0x5dba0bf05d62b2705c6c8a205b2eac505ab6a77056ee17105555b1f0554505405411f1e0533fba60533590b04fa6d9d04f6544a04f49b1c04e70ca904ddb57304d064d104bf18d304be8b60049baffb0499b2c104670a8d04100dba0402805803f53a5403e0152903afd08103a7a7ad039a82b70331cac6032a86ae0312e37b031029e102fdb79c02e42d5302c4fbd30294dda5028e48480285f2df027b432e02714fc402463e47023de7c8022eafa3022760e602213183021cc56901bb2cb6018e690b018c5de90183aeef015f40100129179e0118105d00ed938300ed4cdb00d64fc300c62e1f008123be006a567d0045ce3a00252651001528ba0010041b
  | 7, 1 => 0xa3a77c00a3643350a200d4a0a1c88f40a0eeb570a0778440a01adfb09ff5a9a09e350fe09d94c0b09ca1cde09bad191099deaf409915552098a3f7e098a34cd097f4255097bb79909772b5909646595095537f9094b9571094b711c0931d263093090f108bf884308bd92c0089e50d00895d519088ec9d508461754083591010815db4b07fc058607cb813407c8d1c207c6446507a1618d07983db6078c515207793dee076d5b7e0760cacd075ebb900756b2e1074e33b2073325e007318e47071ebcc60719ce82070b6e2707040e3606fac60006d1977a06d133fa0694c2350674bcee0662434d064fcace063acd750635b73c062c153d0620bd3c060a4b72
  | 7, 2 => 0xedaafd50ed4fd100ed48efb0ec8bd320ea7c1f50e86711a0e79731a0e75a5650e68f5ce0e61175a0e499dbe0e4468b30e41de8b0e2944270e28e0a70df69f850de050250dcca99c0db766cd0daeef0b0dad92050dabd4840d9643d60d6ecdfe0d52fdb80d2f75e70d24a1b80d1a20270d17b2ad0d16ec7b0d0b1a7e0d0317240cfdf2310ce1239a0cbf98d00cb2e1170c98f7a20c8ba8530c66ed320c58bb520c521a4a0c3025590c2d1daa0c28117e0c1f09b30be81d540bd38b9f0bd00f4f0bcb627f0bb4968f0ba4168e0b70e1e80b2d9dd90b24a2690b077d2e0af1588d0ae4e73e0adb1bc30acc9fe20a9cd3050a7bfb9f0a75aa570a726b810a642092
  | 7, 3 => 0x12fc500312ed65f812e6d71512e220cf12d8171712d6319e128091f112376158122391de12235b8f1221b4591218bd9511f47fb211e861ff11c9fc5911b4999e11ac345011a6867c119a20571194d57e118defe2118ab44a11881a5e1182c6e91177b9f711595aa8114d5ad81142a669113c00b611331586112ba9511117f30010f65d2a10f31c5810d6ef0210ace4a6109959ad10987933108cbea2108857e2107f4f4a106a4d39105c4fa7104dd56b1045aef0104494741029482b10293962101cf3100fed81c60fcf05c80fb89c5c0fb172a50fa110ce0f8d3dae0f886e6d0f4d50c40f44efe30f4449ac0f232de10ef98ba80ef2837c0ee1c3c60edabba7
  | 7, 4 => 0x17c5c23717b2ae1217919cb61783d36c17749fbd1769b970176707ad1764c20c1760c7b517340f39172babbb172a9f781728990217104909170706f516ca4d9416c7550716c4ecbb16bdefe116aa88a4169bf6591682538b167ebc1d167b9a00167616ca16515e04163d204d16202697161b6076161a947e160e528215b76b3315b4c0a7159b56a6159668061586e4e01585bdc91576c63c1568e175155737d015459a961537fcd2153407d01515e26114b7c4bd148f3e3a1483e2f61462c72b145ef76c145be6f1141f8fdd1419704e14157e5113fb839113e889c513e34d8013ad7a4213ab2e5f138d8775138bc72e138401fd1357233a133fca0113164bbc
  | 7, 5 => 0x1bf318101be6eae71bdc203c1bdb8fa31bd07d241bb8628c1bb3f4791ba123781b9b06e31b8f4bc21b8240731b67bfdb1b6588df1b5aa7ce1b2f67c21b18804f1b0c122d1b01564c1ae373db1adb9ef91ac426e21aaecfe71aaa63a81aa51f3a1aa4d6b21a939d131a8dde0a1a82a1991a76b50e1a506ed41a28899f1a0fd8341a0397ba19f1274919ed676819b9c86819729319196c97d4196926bf19657ed5194a9f6819324a89191ed2bc191c88071907eea119006e1d18f4e10a18da7e6718bc18ae18bab78118b26e22189eabce18917f94187b6f9f185e1bcc185ae160183e4131181b9df3181b6ec81815829317f9093917e4f71b17e17fa417e0543f
  | 7, 6 => 0x21677a51216485282163001621546758214d3e85214514152126b515211250652110166e20eba2fb20e8a09620e3556c20dc7ec920d83d9920c4448120b14afe20ada89020814bc42070a08e2059c65c204bf7582038101b202b40b22003aca51fd4e8051fcef5c61fcadddc1f11e3181f0fd3db1ebc9cbe1eb906901eabde4b1e9a33da1e8358681e2935d41e1f01b41e1c99681e0d80ac1e0c3dd11e0ab7b81df5c4f81dda00381dce567e1db9edd31d9ebe2f1d7550671d6c46091d6994791d29ee631d1ff9bc1d134ea11d1011b41d0839f91d05f3ec1cf35bee1c9f7e3f1c9476741c857ee71c8277381c6b45051c54452b1c3444581c06ee511c037711
  | 7, 7 => 0x269d04852676229b26654ab1266403ed2651e9af25fd7cc625f197ff25db175725d1910e25c7bf3b25c5d19325c57f8825c5621425a4c1fc25975850257d279f2579079a25613c15255eaa5025492096252abaeb2525ce5d25171e0724ecb71b24d5ba0324cde72424bc32c924a4de902485e17f24719a2f246a0b8a2465f4e2245dbecd24427dee242a74e0240a406323d61f6823c2f1b223aa133923a7d0b823a12dde238bb7f9238685eb235e9afe231e048e22ef294222e5baf622b12ef02278eb6c225902f92254b62c225227cd22516e3e22272e9b222383cc21fcd0dd21da3c2021d8207721cd2b2721c1edf721b44af3219c09a2218a645621701c68
  | 7, 8 => 0x2c05dd8b2bfc8b3d2b93415e2b8ad2742b75cd092b5e9cb32b3e9fc02b351a482b32a9b92b3290202b0c54332b08aee72b0758852b031b7f2ae3339f2ad101ba2ac377a92abfb8822abf74ef2abcc0e92a9e670e2a79b9202a75b13b2a660cc12a410c032a389bcb2a20277c2a1cd3222a0d806e29e09a2c29dfd22b29c9501129bfe79b299d5817298f96e729836bb1297d7839297cc0d429579ec7293e105d2935e746292f52cf291f14fd28f2496d28d581f5289b697328997e9b2898a3ce2885da4d287632fc286eb3dd2846f408283bdc1f282ec36b282e0aca27c003a927bc613b2726dd472726a27326f3c2d426c65b7f26c1450426be4e0926a52c45
  | 7, 9 => 0x3107d3ae3106a48c30fab30230fa96d830ec4ec230da716d30b6d8d530ac10c23092a0e2308ead5a3071a99930640fb2303e0b7a303247ff302c87ea2ff39f242fef7fd32fe8cc2c2fd90f922fcef3112fb4080e2faa7f832fa75c792fa0d4092f9ebac62f8670182f52df4e2f4cd03b2f3d7c162f2664432f244e602f0e601e2ee6a1a12ea07b222e80ed852e7b65df2e6a76532e46958b2e2cb24b2e1d68462e11824d2de25a1b2ddbe4da2ddb02bd2db5cc462daa23242d9804762d8a763e2d81375d2d7454d32d4ca52a2d365a682d19f9c02d0b08af2cf45da32ced6a8a2cd48a3e2cbfb75d2ca409f32ca0cd432c85fe972c724fad2c60eef42c13df76
  | 7, 10 => 0x355f5546354c0f9d3545db6c353dab283537df6e3535d36d35093937350001c734ff8d1634ea9d8534e9bb6834e6f5c334d143a234cfa5e034c7ce2534b3dda734b3185b34aeaf2434a2d8da348ee9a3347d1560346f1f54346473883462b55c3457b942345414243450e508344d90dc3434cfff340c055d3403b3df33f6876c33e033d933df102933d3bf6c33b89ba133b8069c33b3dc6c33a9acd5338c9ad23357f35b333fecef3334f23b33102a5c32f5b1f632dfb21b32c1423a32a1551e32998b1f327c8829327951d13278a3aa3276ea7c3228ae67322057b6322004c13217679232008a2931ef11e031e20a5631747fcf316e3c8731673d07313770bc
  | 7, 11 => 0x3a046aa139f2b1a539d0505739ce972939bb472c39b2b8723984ac5d397b55ce3977cb6c394b9ea73947cee8391f6c3e38f9f1d038f9c94538f0c30138edfd5c38e99df938c12eb938ab9cc1389e3ae43899b8e138978ca538879a07387cf5323872f208386b714538650d423839e43038168c59380febd5380acf4537f131a537a336f5378ac532376a4f69375700dc374b4bd1374100aa373e7ec637318594372231663720ad3f371be02136fc90e8369528c336727dff363a4c4c3631463d362b0c5d3622fc1e3620a030361b2b2135d968a535c4726635ac22d83597574d3592eb5735907712358f846f358231293578c84e3574f6883572de9c3564cd08
  | 7, 12 => 0x3e305c4b3e2a98cc3e066e433dc8296e3dbc8e7c3da22b0c3d964f053d784cdd3d71fd593d68e4823d51cce33d35d18c3d26cab53d1ea07c3d1bf2473d1a06643cfa499c3cf963813cdcff4f3cd565433cc98e253c9c966e3c85ffc03c83af333c7ea6153c7bdb083c771e663c5fea2a3c54033b3c4e2a8a3c0b8a543bfbc27a3bed0cbb3be89f973be696503be02c023bd4c20d3bd23dc43bd1ee373bbb8b303baf1fbf3b7827f33b769f903b6671ed3b388d2d3b2c7fe23b22fa393b1512103b0fb3493af2d57a3ae4477f3ab865803aaf31163aa128873aa0418d3a9e17353a87e35f3a8574b63a7c283e3a75749a3a6372fa3a5731083a2e61823a1fbb53
  | 7, 13 => 0x43a5743a4396665b437f917b436a321643665c3643536f27434b0b844310269142f9159c42dd4d4942b870d042a5c7fd429c804b429bb670426442044258c7cf424092b3420c355541ffcce741e6977c41df900c41be98b941bbd4fa41bb1fa741b769044197cdb141953c0c41942d6141842d45415d2d3c412564124111d70e40eb971d40e406e840e06b1a40cfc26340c8eea340b638da4090bf74408a059640811af0407d36464062938340557fc2400c1e223ff7feca3fe0c39e3fd129013fcfecc43faa646c3fa229c93f51c0663f4db27f3f36e8fe3f05743d3ef2c9303ee60e733ec4f5c93eba6e693eadf8b13e829a033e51fe3b3e4480d63e398b1a
  | 7, 14 => 0x495faea748ef7a5e48dcf39548c6f342486b9cc548699d504860daab485e935b4859eb604852601f4804f0f947ef23c547c2ddf347a3798547a0981e4758bef7474faf68473a6d9246f5e80846f3f1d646da15bd46c3c68f46b0993046a5aa934669fc124646e00c463514bc462ec233462698db4623f1104621c469462101e5461ca2764605a55e460067fd45ee74d145d2253d45ca501645c9271445bd00e645b5f49745b2ffb8459ded534595190c457ce1024566e4914538b299451526ee44e3171544d8eb5a44b0b53e44ad12d0448b58424488eff644699b1c44549336444e189143ff470e43f9671443f8662a43f4158c43e12dec43d387b543a70ae5
  | 7, 15 => 0x4f69f5e04f5c9da64f5a6fd74f47ef4c4f419c344f2b9f3e4f25ad804f1c75a54f0a1a614f03a1c94ee29ddf4ee03f6d4ebf22c24ebdb7684ea7c3e84ea719c44e99c4a74e93accb4e5a8cf94e2ff7f04e240b844e1a56484deb64974de119ad4dae62e54d5415874d2885244cf59a004cc3be474cb2d9fd4ca53e9f4ca150a44ca0b7c64c3ac3c24c2e2dab4c2af8504bf1bf454be543dd4bb6a0f34bafb81c4ba992f14b9c124d4b9779ef4b6d7f204b634be14b550f714b5012d74b45bfcc4b4480574b08c05e4aee95694acc8af24acace284aacdde34aac3dc34a8e4a264a50c2494a1cb0914a1548c34a07ce474a04c69849d080d4499b524549678662
  | 7, 16 => 0x54b29c7754b1c86a548e179a547db4535456a21a5438ec195431b23f542a337e53ed427d53e6534d53ae9375539e2506538a35da5385da5853763c0d5364dc76535d66b75359b3fb5332a6d7532867b2530dd69552fe543752f7c33152f219fd52d861ad52b8d9aa52ae215d52996d675288c9f2528577355246421652368d01521c23165219d9bf52084b2c5203ea70520357915200f47051fcaad251e1ba9751cea8ce51c993fb51bb968e51affe5e51aadc6b5198541e515f7af4515c73455149494c5135c4a850fcb6f250fc577850f4e59f50b00b3f508168075048a4f05047ce895037a9b2500c243c4ffb3acc4fc4320d4f968dac4f8a3cb44f84e441
  | 7, 17 => 0x59d3587659d2e09259cc5eff599470e7594545ac5943b1655930ab5b59166efa58fc5c9c58d6963f58cc54a758c2ef5958b5a95e58acce9758a0143c58994d455874c9ef5867512558612ef15830905d58304ff0582edf4d580aba2257f295f257e6abf057a917155792d24c5790cf04578258d05752e7795745e0fb57106ce856ffc79956f51c3656b21c8456abf8c1569ced4156951586567f93a3565e118d56590b9556572be556355e7e56143ff656125a7455eaa36555e3586255ca845455c1015155b239a65587a49d55825803557f5c9155784b9c557784d6556115e6553eb09b5539a68b553778d35535def755300829550f9dbf550d954954d626f6
  | 7, 18 => 0x5f76b4e55f6459b65f16df6a5ede3a695ebaaa545e9230975e88f3ec5e7bcc6d5e74deda5e656a0e5e5774465e54362c5e3f5ca45e35d72c5e2d20ca5e2767d55e1f89135e1161035e0044cb5ddfad865dd47c0b5dd366985dd275755d5ec7d35d4a536c5d4631575d4337945d3edab75d0c7e285d03b9ec5d017f515cc821375cc1f21a5c965d485c90af7e5c8704475c7c04cf5c5f8e3d5c2756425bcfc4475b9966485b6d297d5b3dfffa5b3983f85b2ea5385b212d615b1a53d65b10def85b0237715aef23a75aeb2e685abecab35ab8a9c85ab513645a96d7c95a757c235a5fdbb45a5f46385a24f22f5a24817b5a1effc559f11a1459d8d2e559d88ff4
  | 7, 19 => 0x6438425e6435c48a6422ed1363f9a45b63e85c2b63ccff8763b72ebb639d7a8163965c28636cba14635d433a6354dce7632c3492632405df631b9b4d62e1216e62ce0a6862bc2e5c62b9d8a962adb27b62a89ff7628c736e627200836260b049624c17726245d479623567bb622d0e096224af8a621056756204ad4761b0ce8d61a590746184e4f56178d6cc615f64c061597ca7614a3f2d6142791d61316fe8610ca9786104a3fe60fd5a8260e5b79460dca17c60dc6d6f60db17aa60d6c19560c1d5e0609ba710608f820d608a602b605ea918605c2bfe60399b3d6013f4556006ceba5ffed7895ff8b2ac5fe54eea5fc3552a5f8be16a5f83829a5f7c77c8
  | 7, 20 => 0x688509b668832f496853fd76683ff35c683c236c68377a7467d6a2c867bd3c87679e3ab86796709167750105676ae4a96756ee6f675684366722ad006718af686706fbbd67068df5670425a966f41fba66e529be66e4cb6d66dcb78966c490a266c47e3f66c18c7966c0728d66bc066366adcb03667cc29c6678e44966759eef6673126166704cbc665c40e96658320f664bccff664606fd663ee750662be98c66165adf65ed81a465e0a09965cda52a65ccde64658fd573658d8575656cb2106564da556562eed7655c4e5a654e154f65448fd76539ae466511f95e650c780064ef0a7e64ce772864c31be464ba2fd8649fdc3464861f766473bef56457a1db
  | 7, 21 => 0x6c6b07056c62464a6c46273f6c453e1d6c24c4ee6bee9c076bcf10026bc738476bb2abab6bad69396ba8875c6ba70ca76ba58db06b8b66496b7a5d706b78b4ba6b73aeec6b58ac7e6b5844706b447d356b408f3a6b3dd0486b0a9be56af5272e6aefe1a56ad97ffd6accd4e26ac0491a6ab49fc66a8dae996a8429216a7bb2e16a238fa96a21b88d6a161b426a13ecfc6a08220869e643d869de091c69cae70769c1909169be6e3d69bc6b2669b46fdc6993f4676991695b69904ec9698d146869800097697efa2a697c5b60697c392f6977dba869627b6269548d2468ff83c268f56dca68e6746468ddca6368d0837968ca237d68bee2ec68badc8d68976170
  | 7, 22 => 0x70ac39d17099cb96707dcbb870694de3704b1802704a659070397887701c39857012893a700580b06fef0e1d6fef05cc6fec830e6fd9346f6fc2e2136fbc3fd26f9d17036f93c2616f8b10406f7dd52e6f7c69036f7696206f67bb426f658ee36f4eac076f43ea976f2bae836edf7c9c6eccadb26eb6d5ab6e9fdaee6e94266e6e8c9f706e804f296e6656486e5ea86a6e3507146e2ca2d66e0c2cba6df384186de554006dde73c06dcabf0e6dc7f9696dbaf8ef6db9340f6d9996936d939a626d7ee3416d72199c6d4f0de56d2c3dfb6d2479296cfbca986cf10f6b6cee2f236ce8cffe6cddd4026cd1684b6cd001df6caa7df36c9372ab6c936a8c6c873f41
  | 7, 23 => 0x763a672e76372949762aa09e75f001ec75ebd31b75cd4c1f75cc0e2b75c58e5675be02f5759cbbe57590c5d1755f4484753b12947527fdbd74fb6bb774f44fdf74ed2c6b74e4177e74d35bab74cc570674bf559d747d87ae747c25d674730a6574653a0474391d8f7438a3987427ae8c741f2269741ed0f27419a07b740c88497404923d73b11193739f2b3973722950736b23c9735d3d7c735b37157357c994734c9f767349ef8b7334bc72731e2384731187ea730a585873030c0972dc8f7572bc21e47244f1a1722f623071fe46de71ebea7c71d73eb571d35f8e71afb552717d774a71541dde70e8ab9670e4db9b70cd5ae470ba280f70b84e0470b1858c
  | 7, 24 => 0x7b8acdea7b7a00787b75fa407b5f89e47b38ee6a7b1dd25f7b103aa87b08be407b0527a07afcd7057afac6a87ad6d7587ac3e1087abd97ab7aade3e47aa44c237a591e0f7a5239a57a5120837a451b037a3f234f7a2c53b07a2be2bb7a2ac3cd7a2269da79fd2fbd79c06b9179870edd7956335e79461e9e7943972979125abc790cff8978f708f978cad257789e7b0c788c2ff5786dfc597862d689785ddb12784d1d8878405843782bfc567825079177f91bf477eaf89977c708b57791cd22773a24fb772c349e771a8ec076e48b8376e3013076d220ec76d0c1e376b13fc476abcfae76a6eed2768b9554766667f9765f42f576521676763e9c90763e2c2f
  | 7, 25 => 0x812d517a8128f3f3810ac0a180f9bccb80d3e75480b8c97c80b4f63780b185228086b7e6807df7fe8077f719806c43f7806943d18050a21c80355c7f8032d812803070bd802e8dfd7ff270917ff196777fde1dbc7fd996ed7fca39d47fb845d27fb81bdb7fa4ca357f96b0297f940ce67f6c93bd7f4abd9a7f295a5c7f1dbf9e7f18940b7ee133647ed822957ec9c7b37eb814087e9642097e4c27237e33cd4e7de5e2f37dc7732a7db6efa27da26fd37d5b202e7d4a419d7d42df457d2dc3587d15cdf37cbd2ffa7ca027e27c98098d7c94136b7c85f1297c4862047c26f8bd7c2395e47c15fc2b7beb68f87bdb22907bd8a2127bac4d1a7ba3efb57b9c82b7
  | 7, 26 => 0x880ca2e487f2185f87e5a18a87cae1a587b698fb87ad23a387881d6a8782d64e874f8de9873c288b8737715887276c6e86c32c0786a568d4868b04e4865fd91e86453eb98617afb1860fc0b585fefde185e61f5f85ae8a638574e552855f328085437c8084b6cf28847d00f28428a1a984135e9583f73f8a83dd9dd683cbd3c083caa13d83bb53a483b3418683b31a7d8394a9d48392ebcb838bc06d836da8d883609b3a833c7e948339f19c83079e2782f7c97582e92c2782e3654682b7dc9882b6236a82b2a860828b485b828ac9e382686d6e82641cb98253a06c823ec6e48236f38f8235416c81df17c681dbb5a881d2d0d8819c32b281975c238188cf1f
  | 7, 27 => 0x8db99b488da5d4788d9ceb668d8425078d7e646a8d7869e68d5b2b568d2b33818d2239498ce6acb38cd297818ccc91ff8cbb13f68c8473f68c7cbb378c78ef728c5fd6378c491a168c3f5d9c8bf949438bd6858c8bd60d088ba1dbf28b7e116a8b55b5f88b52631d8b51c3df8b3b80918b33bd8c8b2f2b7f8b226ac38aec56818ae435ad8adb25dc8ac1d3288aac706d8aa2abe88a9de2f18a7a9db88a224c288a1656d289fea0b789f3be1789c21aea8997b887898c341e897726198952d79489274b7789148cd388d6051288c355e788b87acb88ada85088a97277889d2f59888486d18880453c8869664f885f34ee885bec338856635b8844fe92880cdd5b
  | 7, 28 => 0x93384e8a932e3239932b18c393241b2a931fe424931cfb5692fb6e8992f9349292e53e3792d1beba92ce46f592bb609592ad62a592332bdb921230cb91f2313691ecb7d991e2062b91d7069f91b901cf91b813ea91aa7544919509529180cfe59173b812915ee210913b811e910d5962910a122a90dc1174908d554b9084abc19061903f901c386b8ff880668ff3586c8fdc337e8fa1464a8f95f2698f8b65ae8f6ded998f55f01c8f533e868f2f8aec8f295bc48f042eb78ecc8e8d8ecbd7548ec7b0ec8eb6bf638eaa8e168e8545848e5910f58e4637628e3d634f8e29d7d78e26e5f78e1d627c8e032ec18de90bc18de28cee8ddbb8e98dbfde868dbf6733
  | 7, 29 => 0x97e8ce8197d861f897a407ed97956ff497820f81977bae51977abe1e9773f442974a5a399747c874973e3696972c5123972228ab971329b99705120b96fce5c696d0132196ac7d51967edfc8967c8c2e9677bd2a965c9589964c72dd96305e1096243b3a95f2f05495f132f495ec69ca95dd264195c7433b95c31af895b162b895b0bda29553881e95522fc3954d6df6954c1bfa954a07bc9540ad16952c1b2795297723952250039507779f94f20c5594cc631c94c1a782949410e39492ddb294901383948722919475b1e3946f24369466acaa94574e729408740b93ff390693c13e9b93a98caf9398aa3f938b73e293593a8c9353153f934ff48a934f2dc4
  | 7, 30 => 0x9cba57689ca6bdbc9c9c72169c98618a9c14133a9c13384c9c0945a09c029e899bb756749b9703f59b89171a9b65def89b5a8a139b52b2589b3cd8b89b2dce579b27740c9b045d659b0132a19af3a5179af056ec9ad9e68b9acff7469ab8455a9aa7a1379aa6da719aa006b19a9a44729a91b62d9a8bb5449a759f419a6bb4719a67f3379a6618f39a5e5fd59a56ee569a4707359a43ff869a3d99a19a3d974f9a3ceae49a31aaa69a1e8be49a07ed3d99e0776599d276fc99a83122993863759937be1a9929f731990ffb6b990fc097990e95b2990b8d2698f5fe4c98e3b7e998c6cc9598762bcf985f40bf984429e7983b07d39836ef26980f33cf980de03f
  | 7, 31 => 0xa1c9ba37a1c22db6a1b60c82a19e83e6a18ed7a9a1745b98a1441178a1423b89a12be8f4a0fdb8f1a0cfbfc5a0cf4f11a0a58af5a093d74aa091e7eea0855b69a06bbb55a06a0ba9a04daaf9a03a73baa01eb416a01e79429ff7dea49fa9b2ac9f8e9bd39f7bf9f09f7703d79f5e252e9f49c07e9f2debc79f1dec7a9f1b26d59efbb49a9edb5df39ed629319ecf60d39e9987a39e98d0a69e8cf9ac9e8137289e7b41be9e72bc0a9e6a3a109e672afb9e5912e49e56811f9e4e2efc9e33d4ec9e28c73d9e210ad89e0ef4d69dfb72369deb9d439dcf69d79dcdc3749dac32009daa7bcd9da41f8a9d5eeb2d9d3f16bb9d3e8f329d0666d29cd5fbe69cd214c5
  | 7, 32 => 0xa73369e3a7153f15a715035ca7147ac5a7070867a6e8ab3aa697cd48a685b79ea6365dcfa621827ba61c9cc9a5f1ecc4a5bed7a8a5ae4bb6a59d934ca59a5c9ea59a240ca58b8199a57de989a570f6d1a54714f0a54349f0a53cfe2da5276714a50738fda4d35194a4c46b8ca4bc745ba4bc2e99a4a067c7a497a2f7a4963bdfa4923716a46da3d8a4626ff5a43a675ba3d38329a3cc6213a3b74bbea3ae941aa3a12717a39c9fa5a38da818a375a935a374cbb4a3731f65a35a4b36a34e8e20a33be304a3271848a317fe4ba30f0321a307e057a3045da6a293f09fa27eb005a27497a3a26ac316a25c45d6a258df4ea241a4fda21667e8a2159530a1e53f60
  | 7, 33 => 0xadaecb3cada685f3ad8a2a40ad74bff1ad444677ad1e11baad09eef0ad08763cad05f863acb85d9eac5e9f2eac203c81ac142108ac08d977ac08012babe46121abcfdc4aabbb3886abb8bae8abb61caeaba0f324ab9bd696ab49c28aab1e8c8bab1cd5c8aaf7e2b6aaaa4cddaa82d705aa820f7faa6baa8ba9f95003a9c34916a9ad3d22a99951aaa9925c3da974f4a6a9536d8da8f6e508a8e68456a8e0c061a8d0e661a8b49a4da8869285a87f486ea8781201a86f31f2a8648d5da862bd1da84a90f6a84315e6a80fe5eca7eb83f7a7de7870a7dd0816a7db6d6fa7b5d4dca7b430eda79fb3c7a78974f5a778c454a76b4f4da765494ba76199bca7352dc1
  | 7, 34 => 0xb2a16f37b29c2d66b27d87b3b275c1e6b274a0a9b26a3914b25c76edb23ccd8fb21cccbcb2178744b1b90588b1b80fbab1b52618b1918fb0b19131d9b1838f47b177d426b165fce9b15dc9c3b156003fb1514e89b1479a75b1251953b1200722b107f7bdb1074598b0e12fb9b0c810ccb08e6291b08687b5b066e8e6b03e1077b03b1c5fb03a9b5bb02a9b38afd780a7afd5efccafbef88aafbbda67afb77c2baf7e5c2daf6a54ceaf5a27acaf552038af331a1caef7fbefaee9412baedd696eaeacd1bbaea90596ae7a07f8ae6f1de4ae49084eadf95653adf763e5adf62d26adf473f8adee8371adda0e1badcfb474adcd7a96adbb5be8adbb0c5badb0dd5d
  | 7, 35 => 0xb78a874fb77fb9f7b7794bf6b75215e4b749d50ab74634abb7401fceb73ff736b72d9c79b72bfc32b7141b79b70f3d79b70e3c8bb6f89ed2b6ed26d6b6e2d1dcb6b24b4fb6af85aab6accce5b68c76a3b65b783fb6547e81b645a547b63e8ff7b62871f1b5e1844eb5dd57e7b5ca4c10b5af91d3b5a3a78fb5a1bf82b5902909b58d74c5b574c2ceb554a760b53b688ab52283fab5088a0ab4de6d1fb4cc6c9eb4b7c983b46b6fb3b46a988ab467ab42b464b532b457cd60b43f01dbb3d6fdccb3d5df57b3d1d119b3842a74b3686ebfb34d471eb34b2de9b338ef9db336fd2fb320141eb313de72b30dc95bb30d13e0b2faf532b2d2fa2bb2aa8f41b2a3c3bd
  | 7, 36 => 0xbbbb418cbbbb2494bbaadf54bba81d9ebba3605bbb9554cdbb6d41a5bb6bf353bb4d3c44bb49c479bb386982bb0e1738bb067030baffa66bbade97aebada0a70bad83093bac15411bac01b6cbabaebcfbab76194ba975a43ba9440aaba6ddb7aba47a138ba3e134fba395bbeba1e0669ba1aaad3ba179f59ba09adddba042ecbb9fb3ed2b9f6f76eb9dd9279b9cdd598b9c476c0b9a8c71bb9a1b450b98d4c4eb985498cb97b98a3b941dd1bb9238bb6b91f90c3b91232bfb8fa157bb8f8b8d4b8db78a7b8d69a5eb8b4c543b8b0f5b1b88ec8b7b87ba2bdb877b3cfb82ebfcdb7fafb32b7ea4c53b7c51bbdb7c0a8dbb7b439f3b7a8f6efb79c1ddcb79bd4de
  | 7, 37 => 0xc05095c6c0324461c02871dec0222c96c0147495bfad74c4bfad3a07bfa4fd38bf9201d8bf866c7abf851e63bf74493ebf52f044bf1361a9bef59e9abeb8ab0abead66f1beaad687be9f0fa5be9e61dcbe9640e2be937088be6e7b3dbe672923be5e60d4be5c7363be543455be4929dbbe381453be22d424be16890ebe14a030be053f1bbdf45e8dbdce6201bdb59ca2bd63b217bd603f2ebd5c6ceabd569d44bd3930fbbd2dda18bd16353ebcfe4169bcf80b4bbcf03cf9bce8c5d2bce0ee17bcd904bbbc8cd216bc896e54bc885194bc878051bc7fb918bc5eaaffbc5e3305bc5ae0bebc57fc22bc4e049dbc1d1430bbf2c6b6bbf1e499bbe6e79bbbc2fc4f
  | 7, 38 => 0xc69e7be3c686c8f2c673f56fc66c1ee5c661e568c62c8e1bc62abf24c629c73fc625d8dcc5f87b2fc5eca12ac5e58297c5d82793c5b60d81c5884a76c576664ec5545aadc53eb494c53b428bc5360fb0c532c1fdc52094e9c4fcc791c4f17c22c4c80a68c46975e9c447e9a6c43bc065c406c3f6c3f04a81c3b8384fc38bd864c3827a75c3626d6ec35cbd48c3101f35c2bf92a2c29ee904c26e9b1ec22b236ac2238e8ec2189e05c2136405c2052f8ec1fd94bec1ce592cc18b69a2c18ac36bc186b0a2c15e556dc158b17ac152eb7fc14db770c1438dfbc124aa0ac1212994c10c93d2c0d34550c0a7fd53c0a23384c091d8acc09075edc07802ccc06f00ec
  | 7, 39 => 0xcc0378cbcbf50b6acbb38eb9cb9f62becb914436cb87cac1cb7d8f0bcb7d4e04cb7c3922cb50d9e6cb5012d4cafc3a61caf5ba38caea07e8cac93eebcabe2c2bcaac0d7dca9f525dca867fc3ca6441cbca54dc08ca546425ca011952c9f3d846c9e8e892c9bf7fa3c9791836c973ba56c96eb512c94cbee9c93615f1c92eff1fc92ea6d1c92a100cc90b667ac8f98b0cc8f8b2c0c8e5c16bc8e42245c8e27018c89f3d84c89c5692c89b3aa8c8964421c88c5676c8833829c87d6749c861da35c85735bcc85246a6c836f3c2c8144c74c8051cecc7f9e031c7f1776ac7e4a5b2c7b58e37c75c52b8c72a8082c722c4afc7049024c701f6d2c6d9a3e1c6af14d6
  | 7, 40 => 0xd130e37ad10ff778d0fc2f1ad0f86a60d0d0dd80d0a967a8d06fa9abd0631327d05e1095d0412371d03db7cad02c02fdd01d5aded008a737d00843b7d000bef7cff609b7cfe51cc6cfb83305cfa9f353cf9b40d6cf7ec82acf73c5f6cf6ae6fbcf47fcefcf337190cf2aecf3cef74cf6ce822d2fce7e9b12ce75af3bce6b0b63ce5b4dccce4ad0efce23bb8fce1ba506ce107466ce07748ecdefb0f9cde07ff1cdc18071cdbd0093cdabf6d2cd721b3acd6d5593cd53e5becd52d7cdcd5027dccd4d64d9cd356dbacd083060cd029b64ccffafb3cce6e03eccd7f3f0ccd70c5dccd15045ccc52a17ccbd92f6cc6e980bcc5e9a47cc438458cc2a050dcc26775c
  | 7, 41 => 0xd636e9add62d8121d61e2c4fd61a4d78d5e6dcbdd5cf0959d5ba5b61d5b41e40d5a576d8d57fac65d57f7a4cd57d5114d55aa58fd52c7513d5220327d51f2d11d51552b6d4f0f799d4dfb9a3d4c3eee7d4696e43d462308dd44f5a7ad43a869fd430d163d422137ed40806fed3fcff7dd3f88ffed3e45aa5d3d3e2c2d3bc9f88d39eec29d388e184d379caa8d36d52f2d35d4250d34cb817d33b83f8d338bdb8d32eacd9d32c3680d31e59f0d2f50777d2e8f0e3d2d200f6d2cd9548d2a7bf81d2a6e32cd28c47b6d281ea23d2818fffd27cb6d4d26b7512d24558f5d227a095d2267988d207a687d1cf1eb4d1bac628d1ac10d2d1967357d16ca0bed148bc41
  | 7, 42 => 0xdab341a1daaa069cda9132ebda4931d4da34e9b4da1f52edd9f26c37d9e0ee8ed9c9b650d9b5441ad9b44a16d9a14ef6d98f9349d98d4285d95bb36bd95b6233d95402cdd94f481ad94ee49ad94644ced9400c93d93d87e6d9287fbcd91c549ed9176245d8efac19d8ed43cdd8c87aced8c624d8d8c3bfbfd8b7b395d8ac13ecd89cdb9ad8889027d87cbccad867a425d8513566d8291b17d8288a2dd81cf93fd80e38fad8011455d7b1ac46d7ad4458d78489b0d7781e3dd75e8d0fd74e1571d73f0427d71e836ad719f753d71464f1d71460e3d70c7e20d7076ef5d6e2b88bd6e1497fd6d828a2d6b7954cd6ac3a08d6951e9fd687bc3ad6827ea1d66d61e3
  | 7, 43 => 0xe02e78d6e02d5405dffb16f0dfe4abf0dfb96348df99d6a4df88cb1edf85cadedf6ad04adf21d78fdf138139df130c3cdf0bc77bdea768b3de9849e3de939c17de65cdf4de62cc22de4dbcd2de2f4563de165839ddfe7185ddf7daf6ddf1f4bcddbaf2b3ddafdfa1dd926bb2dd8e965add41475bdd3e896add29ad5edd1a83a5dd06e3d7dcf6ae21dceb956adcdbb855dcc9e4eedcc510c9dcb3f3d5dc9dbdeadc7f5e9bdc79afd4dc717c0adc56894adc508e93dc3aed60dc15be7adbff3966dbfcf2f5dbd66279dbd2e899dbc5bda8dbaaaeb5db9b881cdb94eee6db6fd9b3db5fb3abdb3dab48db27b5cbdb24685edb1385b9daf698d6daf13c0cdabc24d6
  | 7, 44 => 0xe5f93c5de5f37bbee5f2c308e5d66b20e5d4d3dae5a254c2e5a0141de59d96b3e59a4bdce58e5e88e579f3cee5465ba0e542f83be53dfe0ee53b95c2e50cd6afe4f8fc92e4db98e8e4a63fcce4966ad9e46f7636e4370962e42f31a7e3d7e32de3963e6de38f2d78e38d561ce35d3fd8e3267a97e3247725e3106e12e30df211e2f9a903e2f28a81e2d89e1be2d452cfe2b96760e29aa3b0e29557f5e27552aee2744767e2515cefe24c8d19e244b55ee23a18e3e2364cfce21a7e4be211186ce1fa81cde1f74cd8e1cdcc41e1c1fa4ce1c1513be147827be1389b3be0e89392e0e4ad7be0953493e07d4492e06f8279e05e00c5e057fc0ce04ec53ee04d6edd
  | 7, 45 => 0xeb3d04aceb331508eb1a9bc8eadd2ffdeaa78c21ea5edef2ea5d0618ea4bc40bea33ef28e9e17778e9e08265e9d791d3e9cf9874e9c4d5cfe9a95c5be991c590e9840b59e977ff53e960ef63e94505a7e9429d5be93d90ece935373ae9265622e918fde8e9060583e900042be8cf8ba4e8cb42f1e8bab8e2e8a202a5e881f5cbe87b8304e85a7ff3e818f2fae7f71fe2e7f44a52e7e340dbe7d4f13fe7bc1e00e7baf5ffe7a5e8dde78bfd3de76d1024e74840b9e7303527e72b167be70ceedae7019396e6f18351e6ed781be6e489dbe6cd35a2e6c57e21e6ba44dde6b6f618e6a487dde67125ffe66b2de6e6334511e626c786e60e1965e60977cee5ff1560
  | 7, 46 => 0xf015cc17f012658ff01156c3efe7256befe2f964efd9a278efb22ca0ef95be8def8bcdfbef335fc1ef16e17cef015542eee8f5a5eee3a9eaeec3e4faeeb4623aeea663e9ee894606ee849ef1ee82c328ee8127b1ee33f0d4ee12c54dedfa522cedf00c4cedde2550eddbee4ded8af1beed7f06eced6973f8ed62bae4ed2e695fed105b43ed03d35fecfead04ecf958ccecf6989eece2a26cece05157eccb1c68ecaefd5dec9aa4e8ec9a138bec6e369fec6b1808ec64835cec563e80ec55144bec5256e7ec452a34ec41d777ec2e8d50ec20b13cec15bfe8ebf68f62ebee1786ebea4874ebc722e3ebbb66bdebaed3bfeba52384eb9e1840eb7e1f2aeb406b8f
  | 7, 47 => 0xf573c6caf56e4c46f56a71faf5651698f551fed9f517e2e5f4fbad49f4c9d0acf4a423e9f49f418ef4782ca3f469dc77f460b5d7f44e454bf4081177f4051686f4037e44f4037259f3dc3983f3bfc99df3a8a818f3a77070f39639ddf3785de9f3754450f3738a1ef3733036f367d1f7f332dbd0f32a4c71f2ffbee4f2fcd031f2d7cacef280ddebf25261f5f24ca666f245a6a0f22bae07f21bf636f1d1c126f1ce1097f195bf85f17f78a6f1784439f1382f12f12fcfd1f127f201f0f8695ff0f73096f0e4bccef0d31038f0c49457f0be3d76f0953d99f085995ef0857a5ff0799319f075dfa9f04f03a7f04df3e5f041e202f02d76b9f0296f4df0273851
  | 7, 48 => 0xfacf948dfacf79a6fabf7ea4fab6ff8cfa9321d7fa57e76cfa4e962dfa37f49ffa33bf6dfa094766fa0187f4f9f779d9f9f5fb7ff9e3bd33f9da0e89f9c44b15f9b7c5edf992dd4af9611aa0f959f594f9554771f9552142f938d80af92dd199f9208f7cf8937c29f848f742f83c697bf82e5cddf8272205f82530ccf8245b74f821a1bdf81aa65df7c6d136f7c46fa3f7a149c7f79cbb55f7998eaff795dc06f79096fdf764c7eaf757876cf739e369f7228f30f6f4ac3ff6b7dd83f6a9cb55f66671a5f65b0865f656d538f651af0df642186cf64018c6f635a2a4f626349af6259a27f5ed84a4f5e05daef5dbf51af5b4f1e4f59c783ef59bb52ef58fe05c
  | 7, 49 => 0xffd2bb21ffb3f673ff945926ff88b94fff86098aff794e6aff57afedff3d1588ff27bc33fef2921bfede9f94fea4321afe7e7e7afe770e46fe69f639fe236c5afdfce37afdf0164bfdeaed64fdeac4ccfde47348fdbe1e52fdb3f8dffdaefc54fda350fbfd8afa16fd87d69ffd682a30fd67af72fd676c26fd64ca16fd4eb25afd42905ffd285ee8fd03f230fcff4c17fcef1659fccdb787fccb7377fcc3aa8ffcb34f47fc9a83c2fc962091fc8bca0cfc327fb3fbf5559cfbc7ad2efbc1bc8dfba60aeffb88fb78fb6f852efb668744fb653371fb50f6a5fb3e6e67fb31eed1fb2e4632fb2abd33fb138c2ffb10699bfae88672fad792e2fad3ffe0facfb439
  | 7, 50 => 0xffff0634ffdc7f40ffd54ae7
  | 8, 0 => 0x116093e11106cdc710eee49c10bcd6ce10af5719109989db108a8de810739a89106602d20f52f7e70edcd7070ecd7e060eb2ba8a0e9187990e62c7b30db3a33c0d4c5b2b0d359d660d31a8270d2e3d660d2c2e290cda57470cd4669f0cc838990c5bdf350c041eab0bedd9ed0b8daa5b0b8bbf6b0b15b6280af1fed60aeb16150ae68dfb0a9f6c030a5133e109efeca509c8d28f0907828d08cb2a350858d43307f0d02407e6419707a389060790ca2a07852a5a07695452075d3abb07540f0806940e5505c078cc05a02dba0544cdf604be9b5d0499b2c10402104d03e5727603a5f4b302c7e1c6020fff7e01dd076b01c0cf2f01737d8800f8abef002f4827
  | 8, 1 => 0x1d22f2e51c91f0b51c8d2d2f1c3bd1d81c1160c61c02e4e51bd38e271b9b06e31b54b30e1b3be7891b36540e1ad3e37a1a52295d1a4426601a3039c419edd2a919e4b47719b15e6819959b0d196926bf194d07b41917953718bc18ae18b98c20189246be180f157b1803566017c0281517a96896179ba56817948f0e178b0996178028051773f9151742223f1741648716c885cc169f5cd9168319a4167ebc1d167506e11658ec56159b56a614f312d414c25be7147be17a147387c8144456111439cce413ec0a3313cb5eb4133606d913219169131d3b5412fd05a512d88d1712c7ac7e12b5374512a036a6126f593f126ac74e122bc8a911c9fc5911b6e00f
  | 8, 2 => 0x30a6803d3092a0e2307f0a6530797d6f3069bd2d2ffd69612ff1212a2ff00c9c2f21b87a2f1583e82dbb214e2cf45da32ceb381e2c8995d12c33b3742b5379482ad2a9b42aa950482a9cb8fe2a5066c52a339e29292e66d9292c0d972900b4f728f2496d28a5bcb42880e0ed280c081527a4a9782733a62a259565192572009525029ba324ba3ed6249d63ef2492319723fc0e4423d4986c23937e852358f6eb22f2b390226d9e5f2232fccd220a9a9b21da3c2021d460ea21b44742219525c62136416c212bd5322085ba6f2039fdd7201138cd1feab86f1fbe639e1f96edc61f505e561f28e87e1eb180c41dbf2e791da0f8bb1d8af6f41d43fbd41d291e51
  | 8, 3 => 0x42ed440f42a809fe41b4675841a234a6417604ab414c6349412582f0411da5b740f62fdf409f8ab4409e34a4400015073ff1a89f3fd242ec3f643da43f521ef63f1911403e0800243da3a9703da141243d9f9c853d9cd9ed3d41059b3d32d0403d0bb5b13d084ce73cf2ea2c3ce7d84a3cc117773c8ae61d3c79d3023c5cd0913bbd9fd83b8c25f93b6b92a33aefec363ac6befb3aa5adab3a9cdd1a3a4a87f938ebe293387f886f386dc6753860df7e382614fb380b1a5e37fc88ca37a1d1e436fa74a836209e1535db239335a833393578c84e34f9221f34d1c21a34bca48e33e83ed833c0c9003354954533513a6032db8bcc3265f79931b30d7c315f0dca
  | 8, 4 => 0x51a2f1b551903a3d516466395123e0195111b38450c1bb7d50ba5f8b509f8ca3509cfade506e3a1a5059609250556e955046c4425015e3964fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34dcff4e94d476b1d4d2e4be94d1671054cfebf194cae6cf64c8d80f44c8364a34c6505a34c50a0f34c26f1244be20cd84b550f714b0d46544a93910d4a258bc54a0c99e049c137dd48be36e948a30f4847f73761479295b94749554c470ecdb246d9577146cd9c5045d1eda1458b6160455fb1d04541e848452bb7f64514c0b44488eff644333198440fed9243ee7c4343cfd02243cc419643cb072843a4cbbe436b49e54353d321434d7441
  | 8, 5 => 0x655be55d64f1090064bb1a6863e020e463d8096f630363cc62a89ff761b0ce8d619f6a456131850560f5b64260c081b760965ffb603fd012603ddda460364b426013f4556001d5a75fecffb25faaa4325ebd6c475e4f53365e4e7aea5e471a635dfdbd4f5db7a25f5c5597f65bf8a09c5b8a9b545b7badac5b1760205ab5abb15a9a33625a910ab55a4482815a24f22f59bf3e13595bb8d459428c4e58652e3d57c4634856cff38d56cdce4e56b41d9756a65876564fc878562852a05619d07f55fdc57d55e7a0d6555e780a552f3dc754bb11625400b90d53fc1e2653ad13b6533d435d5325690852d41b9452c6dafb52b2351452652dd55264f30151bfab72
  | 8, 6 => 0x759045d87584e27374e1c74f742c1b037414985b740279ad73f742fa73be14ec73793d2472970f857278be20724ff73c71cce639712a2db970f1504670e422b07082196870694de370227bd6700149d46fef2b266f36b6b86f321f156f1f7e7a6ee55b736ea4acc46ea16f056e3ca8b56d97aec66d7ee3416d16df326ce0bd3b6cd46e566cb455396c50279c6bf5ec266bf2d3266be3cd786bbf6b7e6b3d020a6afb3f026af4746f6aeac5db6ad542766a866f276a75398c6a314b076a20792e6a0e5a806999900369904ec96986998d690b818468f8c50e6874221a685bd80f67c4504e679e3ab8679b211f67360e8c6724e6de6716b47367108e52655e0be1
  | 8, 7 => 0x86bb27768646d6de861a5c8185db428985cf5b4385b3ccb185a3bc0f857f3777852f6aa284d2c1758402ce3784013fe783b31a7d838f9fac836a9b7e828431898260f229824f20f6824ebd7681f06d1281a2fbbd8124f5e781127705810644fc80b18522804dee4d80067e947f2d59fd7f1e4fa97ed5e67c7e67abc27dd7bdf57dc3c7c37d57e2b57c3a52057c1b05047bdc910e7b9abeb87b7c8fb07b4367897b2a9c047af98ef17ac3e1087ac297f57ab727867a98c0657a7938dc7a5ac6337a51c3047a076bf279fc07f67985c0977937382478e4f5a278ba6f2e76e1ad9c76b73a47768e63657673e45e7663a7c6764d3db5764401fc75b7bbb075a33707
  | 8, 8 => 0x95cb9afe95b97c5095a70165959b5dd2956af0e495546bd09542aab194ffe11f94dbd1b49492ddb29452b81d9408740b9406f9df93a06ffc93080b4c92e1305c92a9353792a47a8492953efd928a05769244de8392427637923c767591ffdd07917f8e9790dec3a290943691903af60b902d5b0c900cc7b690016c728f9730f68f95124e8f0252678ef8c9ee8e6a85208e5c135a8e349d828e3118c78dbf9f568d8425078d4f66ca8d29a2818ca877188c8fab938c5ba5cf8c53b6888c27a7848b9a7c8c8b659dc48b3625d88ac1d3288a7a9a9d89941c668969c355895dd9a18911bc2488f2ca4188c8f860881c49d687abe57287a846248765a6d087263362
  | 8, 9 => 0xa648124ca643b4c5a5ef21d7a57263d1a54e664ba54349f0a4c9dd97a4c92733a3dc3944a3bebdf8a37ea8d1a304b735a258df4ea203df1fa185d949a184c90da156df12a12a23a9a10a5eb9a0bdc985a08ce91fa07a6a93a022680c9f9b20929f36c9de9ee8568d9e9b8e0a9deb9d439de491ff9ddb52d89dc6e8679d717a869d3b975e9cee05e09c6b500d9c4dfd449c26fc249befd61a9bed4a379bea8a5f9bca85189ba44aeb9b8b7f669b87d20b9b4c7f429b237b579b0132a19a8d182a99f9d8c399d276fc999e3acc99661cd898fd6fd79839f57d97e8ce8197b3be8397a2ad88979476b89790a9e0977c745d97181da9967edfc8964fc4fc960bbbd9
  | 8, 10 => 0xb981579cb96ac126b9653685b93140c9b8db3bf4b806c79fb800f691b7f96484b7acf0edb750509fb6e02c80b6b375dab5f481dbb5e0fc76b5c668b8b5611d4db536f93db51da5ecb467ab42b41a71fab401a675b3ef6d88b35ff266b275c1e6b1f1f8aeb19f34c8b19e29acb1838f47b0bd8805b0b06ff8b0316723b0049811aff87daeaf8e44b8af0a244eae6ff2a8ae08364cadf473f8ad7136f2ad70b361ad1f9a1cacd99b96aba7945fab8e1314ab858806ab7128a0aa70fe3daa6baa8ba92e1f67a91c00b9a8fdcabba8f48ae1a8dc75baa8aceb64a888922ba86c13e6a7d65a1ba7787976a7697e48a7420870a70cc526a6ea9da8a6bea662a64e8b36
  | 8, 11 => 0xcc3c097fcb78c448cb694c08cb41d630cad7f953cab0ad57ca965058ca93785dca5896e9ca1e5d15c9ad816cc972257ac92fe007c9123a57c90dcec6c8e27018c88323f1c77e7691c77d5d96c753aa54c6dc9e7ac6579413c6457565c638f60bc629c73fc5af49adc58557c3c5742e9cc5547d17c492f2f4c3d12e09c3827a75c33bcbb0c26fc1eac2157f87c1ad5ec7c18ac36bc169a7a0c1522335c11b76cfc0edcc81c09467eac08ae272c088584ac060a091c026c9e4c02126d4c016ba9bbfd6d0e9bfa320febf75efa6bead66f1be769f18bd880469bd4946fdbc41653bba7a062eba427f45ba322c81ba2b822dba11faf3b9fc0058b9c192a0b9a45e1d
  | 8, 12 => 0xe183f5d5e0b0bd65e03fa7b4df1b03fdde2570bcddf5fcc6ddce86eeddb2f137ddae2572dc06615adb7c6105dae1e332dabcacbbda067d68da02dafada025fd3d9e2caf7d99ad6ebd992242bd963f390d80e38fad7cf11d9d7c3a15ed7a6873cd753c3f4d749a837d71460e3d6a4388cd69e5019d676da41d6494dafd5be2d13d58f793dd5053b33d4b4a79ed48d31c6d45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d358ca24d304bc80d2c7c583d277431ed271ba71d23eabb7d118e234d111535ad0c9d227d0bc3a17d0657b73cf7791e2cedaf033cecbf8a6ceb7c1d8ce63f497ce16f6e3cddc3d11cdc8ba32cd9702facccd458fcca5cfb7
  | 8, 13 => 0xef2e9b0feee28738eecba126eeca28f2eeb98278ee9b0dd6ee18b783edbd194fedacebaced6973f8ed070007ed03ec8becfedf3fece124ddecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebebe13684eb7d2b56eb406b8feb373cc0eacf38b1eace13c6eac36ef1eaa4dc92ea36d74ae9f6ba3be9e3dfc4e9877a69e9430aa7e8f3ed30e8dba282e892c0b4e78c552be7311744e7303527e6f9921ae6c3db03e6a45857e6918e0be6527f1ce62388c3e5f93c5de59e6d1ae5685c65e5563db7e4ee680be4e004dee45de151e4386609e3cc9162e3a3bb46e3412cc1e2f28a81e286305de2848539e27df1c3e2182b15e1f09bdde1edd638e1c02f6e
  | 8, 14 => 0xfffdfc59ff89d50dff652815ff33d146ff257e59ff123350ff0a3806fee73185feceb7ccfe87aae0fe09dc14fda9c5a0fd1304b1fcd4c3e5fc4e4806fbadfa39fba0a51cfb8cf931fb25dc2ffb236d54fb1f7172fabb6945fab21684fa359d84f98cef47f8ec2452f8437cc5f80fa0d3f8037aa5f7af6be0f7a272fef78cfa2ef779aaaaf75ba0adf6b22f67f6b00b97f63e7977f4da989ff4c886ecf4643038f452118af42e45c1f3daa720f3c7c4c5f36e4cfcf29f8f19f29bf981f26d989ff24622c7f2084b3af1de1c4af1dccc71f198da04f179c596f0715766f071128bf029aa86efb5a3de
  | 9, 0 => 0xfe971ab2f61649e1eab44034c708d5a6c68acfd0c0a94172b40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec94e31041e46d9577144efaef63d084ce73ba453601957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1aa400146020000000000014004c082201808014150085301ec8800b08280200214c9104c0800000000308300158104c93020013020a006020026041048c0400000000288300084058c8301000aa421006020000000000020008c12a20980800152000a301001024a01c6020026041400c10000000001083801954000e304001b04a0826020026055200c040064108011808008425012301e293020a008020000000014400aa4220040200a1558104c94024e0aa8a10080200000001044000000000428819548445080401
  | 1 => 0x60035094104c04000001409101755000180e4010022a420146020063109210c04008619042180f64c4058c540100000000000020015500200c100086108401808008532006301000826490a60400000c9048808004290003180800981040230142b28648828040036041400c10000000c091010015832441302001084001c6020000140214814004092801180800c82504130100210641086020016540324c0800ca908401808011825041301002104210060200614c8210c04008a128209808018525041301
  | 2 => 0x1302080c6020036095104c04004012807182000c821080301001302081c6020000000324418008c19042180865151500e401002104a082602d9400161050040040908401808005545080304001004a01c6020051514204c04002aa2840180800d535085301000000010a20e0032084400c04000022a07102800845010930100108801006039510500039004006410809180c01941040e401000006a10a40a0021080048c07aa800140720080000000021030010a421006020000000000000004202c401808000010412202
  | 3 => 0x6a0044080000000214414002088005180800004300a2010008242a0060200000842008040000000800820010c0180a301000000000c20e000000000001000002a0649010000025006201000000000001200000d4048810000022a0710200000450c920200000209924040000084048804000001c0910080000000c0104000008a19240800614c9018c04000010007100801190080a30100230628146020060485008c0400002000310200000500c9202000000000000e0021114200c040086128209808000000006103
  | 4 => 0x84100408000180e048c04008002c2098080000514c9202002180301c6020046041028c04008c8a8011808000032505202000006a082408003550c214c040000082801020000020006204000000001420c0065500038c04000010880100800000180e20400000000000040000000000018000000c091008000005012204000006490a4040006454038c04000002c6490100189314c43010000064a00404000008001880400001924090100119058c53010022a0501c6020031402018c040086014071808000041406202
  | 5 => 0x8080c4040000100038810006c82c20980800004000a2010000c0501c6020000002028810000008205101000004300620400014070246020046041018c04000000403101000000081220400000421004080051514324c040060980031808000032402202000004090040200000410388100020a000518080000420c8204002000301c602000000e048810000001409100800d810500301000008a80440800000000384140000218071008000032006204000008610040200000c0018810002c980051808004102812301
  | 6 => 0x6499040800650c9008c04008a80c07180800002000e204000000020020a000010c104810000022a0510080000450c8201000000100c40800000c504881000ca192091808000045081201002320b1926020000114300810000002a05100800c50080a30100000828144040000000104418000019203101000003250120200000a099240400000552008040000200031010000602812301000006490040800000812108040000200011020000032084204000000b08240400254d4104c04006c882801808000000041102
  | 7 => 0x4a00440200001143148100000192209010000043080204001b02080c60200000020288080000210051008000035012205000004290840200304c0028c04000000c051020000045041204002000501c6020000041018808000022842900800000540e20400000628044080000108018810000028242900800003540a2010000064108402000000004840800000000108280000214c92020000040a1040200000c54008100000228409020009910500301000320b19260200000000000280000210011020000005006202
  | 8 => 0x4a8824020052514314c040000082829010000001802204000004001440200001142008040000082801010000001812204000008001c40200001143048100000102071008000040080201000828000c6020000012018808002080403180800000080e204000004a01c40800460c0018c04006c90a80180800000000000b0000040992402000014c424810000021864102000002001220100000800144040010500038c04000000c05101000004040a20200200030146020000000018414006c90a091808000020406202
  | 9 => 0x6402440800614c1018c04008a082601808018540406301002304080c602000000a018808006202c62980800000080a201000004002440800460c1018c04000000007083800002100a20100082010146020000806038c04000000a03101001183000a301000008601c40800000c5310810000012820902000000588020400000861024020000006028804000008209102000d81040a3010000042004402000010c0088100000190051008019431412301002320b102602000000a0388040000082601020000021441202
  | 10 => 0x4030246020065041048c04006c90a01180800c543006301000006a1024080010016104c04006c88205180800003508520100232208146020000806028c04004aa1820980801183040a301003006480c6020000140214804000019009100800001540a2010000020880408000080a038c04000019040100801852040630100000408244020000085210810006280c07180800004508520400000a418a40800000c8400810004c882071808000050109204002180100c60200001153248080000082031020000040080204
  | 11 => 0x8410840200000161048040000000600828000a050123010032840824602000080a048c040062a1805180801183240630100000208044080040002018c04000018a07102000c53100a30100000641004080000094008810006280c0518080000058c02040000084908402000010803881000002806290200006350123010018a0501c602000004121480800001826010200000450c82040000042900402000000204880400c01aa4298080000424062020000c0a02460200000552008100000102801008010c0080a301
  | 12 => 0x1322088060200000c0038810000010a031008000035085204002306280c6020000145204804000002c629008018543406301000004201c40200000813248080020a1803180800002048020400000a010a4080000081320804000010a64100801000080a3010018a8000c6020046402018c0400001900110200000500c9204000004a0244080031406048c0400051a8091808000010509202000008a1004080010406038c04000018a861020000000006104002000a00c6020026441048c04008c8a8071808011905841301
  | 13 => 0x1c20800000050108100000000208820000031406204001b24281c60200000c920080400ca19220981000593000630100082030246020051540324c04008a8a8071808000035485201000008401c40200460d5214c04000021040100800413150030100232628146020000094104804000010a091008010c1040a301000008a08240400000d42048040062a00051808009545041301000820301460200000163208100000000010820000043084201003282081c6020000081008804006281409180800410280e301
  | 14 => 0x1022040000006038804000028a64900800003148120100000628144020000014048804000000005080800000010c104000008681440200000c50188040000000050810000000105104000000019220400000002004100000004071008000005885201000006480c4020000115008804000000082881000000010c10500000629884020000100008804000002803100800001040620100000a0192402000010c0188040000000090820000000040104000006a0244020000000018408000018a07100800001500e201
  | 15 => 0x8081440200000c402880400000008088200000000121050000086004402000005400880400002000310080000104122010000020880404000010541080800001a82090080000414412010000064a084040000000434410000022a2090080000215002010000062a18402000000042041000002020310080000104c020100000000042040000141414804000019286100800003000a201000000010a2020000095310804000022a0710080000000c8104000000100c402000000030041c000022a629008000000085102
  | 16 => 0x8281c4080000002048808000000060882000000008110100000609804020000000000030000021a031020000000004104000004a9804020000000008418000018a0910080000154c0201000000010020200000003144100000082071008000032402201000002a0044040000000014410000020a0310080000000c4104000008a90a40200001141048040000082201008000000109102000002080440200000c10288040000000050820000040500202000008a19240200001050388040000082801008000000081104
  | 17 => 0x8480c402000005404880800002120110080000058812010000040882402000004102880400002184290080000104022020000064a0040200001090388040000282629008000045481201000008281440200000c904880400000800510080000324c5201000008a18a40200000c0018804000018a20900800002140e201000000010020c00000d401880400000008688280000454c920100000860824020000105018810000020a011010000020412202000000b21240200000c54008040000208051010000021441201
  | 18 => 0x8488240200000000484040000228031010000005006204000008680c40200000400288080000000840808000032441201000000019220800000c5008804000018a4290080000324402020000000108208000014d4148040000000010808000042412202000004080c40200000850088080000000070808000000085104000008498a402000005403881000000a8011020000021402201000000b20a40200001404248080000000848820000035441201000006080c4020000000210404000029262900800003240e201
  | 19 => 0x18a2020000000304404000000060080800000010510100000002182020000000324404000000020080800000010110100000001882020000000434404000000080080800000004110100000002022040000109008808000010a0310100000000491020000042824404000010531480400002020310200000510c9202000000b19240200000c10188100000102011010000041402204000006a00c40800000951008040000000030808000035481201000008280440200000001444080000000640808000041412202
  | 20 => 0x20820400000001004080000000800810000000109101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c01018050100400c0200400
  | 5, 0 => 0x7c1e0741c06c010680d064010601705815004010041404c12044100040f0380d0300b0280102408
  | 5, 1 => 0xd0330c8310c02f0b82d0b01f0302b0a81806c29048260a02603427004260942408c010042208420
  | 5, 2 => 0x1102610c1905c420dc41004400e0190fc0d0f81707c190f43c0ec220b8260e8390e00e0dc3600435
  | 5, 3 => 0x1101311457158551505314833004511400113c4e1344c11c4b128491142a00448004471184509801
  | 5, 4 => 0x128620044416061004261805f1785d1705b06044168261104a0981e004011640100458
  | 6, 0 => 0x1dc640fc761d474048731c8711c03d1686f1b86d1b06b1a844048151a4680c80d19c661943719063
  | 6, 1 => 0x22c8a0048922087218852105a13c701cc832088118c012007f13c7e13c681f4011f07b13c7a1e478
  | 6, 2 => 0x26c3713c1216801268192640104801238981c097258602545a0049424c71248372449023c8e2348c
  | 6, 3 => 0x485a1684f29c01004a616812294a4168a3168a2248120047e0040d284a027c9e274681f44f1009c
  | 6, 4 => 0x23cb42cc73034850f4952c8b100444004b02bc2d2b8ad0a8a713cac16872268ab23caa048a92a076
  | 6, 5 => 0x11c5a13c3f1dc63300bf2f8bd2f08e0484f0c88e13c442ec5a1d8892e8012e4b8054b725c502d8b5
  | 6, 6 => 0x3304432cca3147e324c81d4c731801314013103f2383f30c370a8642c0c213c4f304600648519c4f
  | 6, 7 => 0x4d513cd434cd2344832384422c8118c012245a34080168cf3384f108642384413ccd004010484f
  | 6, 8 => 0x11032004442604f3808e0488e254df3783f374dc21cdb004d936847364d81103f22cd713cd61dc8f
  | 6, 9 => 0x390891c0e3048681dc7d004782dc7e0fc122045a3883713cd130c7a3448c004e20044f0049313ce1
  | 6, 10 => 0x238ef3b8ed3b0eb13c7e1340d004760048f1f4ea3a44400465250013a0e72b80129c9d13cc1398e5
  | 6, 11 => 0x13c8a290f72483f19042168012dc63004f62a0600489a3d43d35c473d0a9134f33c8f13c0c81104f
  | 6, 12 => 0x2c10429d034084435c8e405000fcff3f87a034601f8fd3f073268f93ecfa3e4703e07e110010042a
  | 6, 13 => 0x4310b42892180eb4250841cda1010613c5a11c0d3d84413c73168f318c010fc9327801414bc16877
  | 6, 14 => 0xfc8344c5a13c01365101811218c732ac3713d1111001440191688943c60438010043d238cf4346d
  | 6, 15 => 0x21490468444647f168d70fc3f004b4460d145c4245864111152547211071180652e914180d1288f2
  | 6, 16 => 0x195213b06013c8e480760c8861dc831f89013c013340147d1e004600040113d1d23c4f4711b1bc95
  | 6, 17 => 0x4a01924c6049c190340113c42498892dc6449412004743c0520052413c5a4088e48923190b9488cd
  | 6, 18 => 0x168f31345a3204d1684f004324b0b713cc313cfe29d2b1112a1112a0fc443347704801065264a463
  | 6, 19 => 0x4cc4f4c9314c044004011c4443c12f190a24b8b54a0630040d005002542a4b4f6004632e0750fc77
  | 6, 20 => 0x4d4600040111c0d168b9004b01688e2b4754904f13c76110fb4d1030647c1f04f22cf33345a00463
  | 6, 21 => 0x4184f13d304e921034e11685a00539329102d4444e0014dca713d022c10523c7e4d8600fcff344fd
  | 6, 22 => 0x3d0605008e23d3f2e0e013d291686420cb00053e418ce0053d1693c0dc013a11b048012fd3b04876
  | 6, 23 => 0x2546313c9213d4524c2622d4424c8c2306311125298192254344d42504e2264cc1103f0053510812
  | 6, 24 => 0x13c771e94a5241218c6400539004441cc4f1784406548420ef004f032c0151c64180735188b18001
  | 6, 25 => 0x24c4d1812810951238121c8015408f13cf453c1213c7e5394d168b918001181284b8013e84f5314b
  | 6, 26 => 0x1dc011685a4e1563e819554600a8b418d540dc4f13c010345a2d0d44407754cee1107e0dc4418d52
  | 6, 27 => 0x56c320fcad13c7e231185685a5644f0346f3140c418cd35d5855c92049041693052c8e538012e001
  | 6, 28 => 0x4ed64108a92a4421816358876585600b4ad57d5e2a8640dc0113c4f5503f2d43f11d5d570c503476
  | 6, 29 => 0x4be19064004012141a13c015a03259c015981223801498cd1944f030641c0b0595353a51a0044f
  | 6, 30 => 0x5908e004cd240a73ac0113ce31cc4f0fc7013d6b4b064005422f019580bc004603d16a169694f47a
  | 6, 31 => 0xdcc35c46446d5f29970180425bc3f1684f5b81924c8f1684f0dceb18cdb13c5a2396d13d6c168e0
  | 6, 32 => 0xc83f13c445d0013b8ce2394e5cc372548e288a7168012144f2cc120445a2a45a415720b48f2bcf8
  | 6, 33 => 0x5e80d034b80040155015048fd1684d3e8c413d795e0121dc632415313c4d2d4715dc705d86318d75
  | 6, 34 => 0x13c4f600441680d5fc325f8930351a110ad13c015f4445f17b004b03b0ec0fc12558cc004440f43f
  | 6, 35 => 0x5f13d580013c95a3444d24cd713c6418c4f13c0d0dd8241476168630044200476004126041936401
  | 6, 36 => 0x13cf262c4f3f4b0390896283f109890044f6204f2e15e239876188b381855d08e1698425d8344c93
  | 6, 37 => 0x63c943f58e2d04f6353904977004b8004890f4901684f2a8af59c266317a2545a22c8f23cf000493
  | 6, 38 => 0x5e9932549213c64649183e895645901c48f1104f048601818913c0113c7a3e4930dc8e3f8d236c4f
  | 6, 39 => 0x24cb83b198180012381500460048121dc3765c89291963147118d954bd941684f25c010051b46c4f
  | 6, 40 => 0x6781c00489004d9674a753c645e0b824c4f299254959c1f8441d9900059b1dc121c0776680118d99
  | 6, 41 => 0x1681218c8f1c16213c2a2d4956804f24d9f5f0ce3dd682387729cd1005842e4fa18c0d0fc3f24842
  | 6, 42 => 0x11cd76a06469d2e00522699800c80113c7e339a54604f049a5691a3034b96888e0fc3f4b44f684f4
  | 6, 43 => 0x19065624853e4b00496a3fcd71ec5a441811cc976a8cd6a41266c4218c4f5d0631a04f2383f23d83
  | 6, 44 => 0x46c3f110896b0d63749b45801048125e9ab168422387e2387113c901692a0306329c0113d3800538
  | 6, 45 => 0x4b019c2d6c0f513c4f30c0113c1e1348e30c011c0010dc01005af275ae13c4200412005181a1ad
  | 6, 46 => 0x168326ac4213c8f298f8004a81694f195b36c918004951cca73998e195b14bd751d87c13ce96408a
  | 6, 47 => 0x4685a6d9b51945a2d82a380921080c110441fc19111470fc010480d13c3713c12389b41c87749871
  | 6, 48 => 0x13c3f3f92223c4f2ec013f87b2240113d2f1684f24ca2005050fdae2f4010fc7718db823db72a88e
  | 6, 49 => 0xb5bc248e96ec012146361d696e81e635b9271132f8374602e1689c6147019c014087a0fc8422c3f
  | 6, 50 => 0x68c126587318063004f80fceb6f8831ec3f205bd3c877278120052e4a8601908b
  | 7, 0 => 0x720011806371d840343f719c5079c41e41970dc20783f3d03f4088e1f9c1298372145a1b1c04e1bf
  | 7, 1 => 0x7411718dcf24c7e708e930063739cd0fdcc079cb715ca300707086c1d8631e41e18c77611c9169c7
  | 7, 2 => 0x74dd67081e6fda5755cb239c3168794d5d41b48e6108e6fdce74c6d2a5054e001239d21dc3f7452b
  | 7, 3 => 0xfdad239bd4088e598a70fccd23da21e4630dc760fc017641e715c40781e6f4011d9d81ddd718caa
  | 7, 4 => 0x785d8780631f863035df735de23879078a9774191c5d5749c51d87718dd4389dc76d6610184751da
  | 7, 5 => 0x7098418c8b23de8781e724c8f750c9235172f0632341e79922695e5169e4301e31f83f7883f74c93
  | 7, 6 => 0x7b9690fc794e1841d9ee3143f0fdeb7686c035cd2a8777b535239ec2f9eb7a81e461c27a48e13c63
  | 7, 7 => 0x5f223876791f1755d37057d7805a728764e1eb77c4f1d8937c0f2239d1239ca301ef1101e731bd
  | 7, 8 => 0x795fa74c636fca513df223df97b877381f8715d3695f76f5f62383f7d41e239f47cc6321c602f1d5
  | 7, 9 => 0xddd9709d52f938779d3761f1461fe761357f4fd7f1fc70cc01948e488017edd3238634a86323cea
  | 7, 10 => 0x4403f598638083f4e08e3a5d68046d0fc6c7ad69712007fd0278df27ac3f18dd824cb0339e57c5cd
  | 7, 11 => 0xfe010dc793a48e32db459a07779381e6068144f1b1fc18c938106022e03751a572c8e0fc631d9cb
  | 7, 12 => 0x18c65738db36c01301df82c8e23a0a18c370fc0138902079ce8248e18dc3611c6821c57ac6313cea
  | 7, 13 => 0x3a84f18c7983dca7acd7005e5695bd839c20fdd12960d180e2611e52360c23966780931e4630fdd5
  | 7, 14 => 0x2405a818638507969613238012384f6b6120fe027bcdb1d87679e117506c079fb13c8e8047141610
  | 7, 15 => 0x86c4f1f8646961a7e9d8338446fdc913c3f2261986207695c523e17859db408197561518c637408f
  | 7, 16 => 0x835bf13c71215771dde2721bf0fdc9388900797523dc21d9ce0fcea821e3719a57286384a1c71c01
  | 7, 17 => 0xde220fdc17adce885071d8a98821f049d3298a97385a878760fc127c0a70fc634e0631688e0fe1d
  | 7, 18 => 0xfd69894b98148e1821607871891bf74c011c0ce18c3f88c3f1ddad70001611ff0fdd51b063065d5
  | 7, 19 => 0xfdfb2fc8e18c7625d840793573863612027c88d1b08e688630348f6f0193a8ea7d48e708e977c63
  | 7, 20 => 0x18dc2814191dc633a94b8a62804a16704768488e75a2778c3f7f0bc71c718983f6ad2f18caa1d801
  | 7, 21 => 0x8ac630b4a71b14f23c4f7ad00610760786318c8e2e13877deb74dda8a9f04892200463299c25f863
  | 7, 22 => 0x7962f78c767e60d4e07e6648e3aa2e7083f330c0465db715d87788e23a2d18c8f7fd388322c4b837
  | 7, 23 => 0x759d80fcdb7b5ca760a7239d36948e110762e18518c606f4976945a779184880172d7d3a4635f863
  | 7, 24 => 0x74c8e7adef74cb518e3118e305f52a730122405a1dde0585c27386c848636ac327d48e715d50fde3
  | 7, 25 => 0x761c24d48e7148f388798cc3f740e9736012a5d30346313e0a710377ad9d16a32780d718c19239e0
  | 7, 26 => 0x350636fe0170c5a7388f694a66fc1e71dd3701da72e3418c7674deb18e1518e153a9fc255661d801
  | 7, 27 => 0x18c8f8d9c57ede07bc8e1b43f1821d13c7674ca6859e58183f6ac938d4790fc8e238cd078637b8b0
  | 7, 28 => 0x888db3385a3aa39709de13e077147e6fdd513c0d715b44e07c8c5844bd177d60b0dd66882388dde3
  | 7, 29 => 0x8248e718c0778970fe3e2388f239842388e1b1fb07a3d0fc7629a0c8cc442563c8edc68e88e3001e
  | 7, 30 => 0x90c79755c30fc0186e12908a60780d7e5bf72a410b5d30fc1e23a4038a3f45dd37488d8200172dce
  | 7, 31 => 0x2388e5981e7946c4b9a5238a54084f791d18207e1d8897086d2388e4122018c8e1d8791101e5a463
  | 7, 32 => 0x4ba018a0e20059a748190dd8473c638bc4f7e608791d8754ea0fc8e064936106313e1518c0d76de1
  | 7, 33 => 0x74c4f1dc8e7943f8cdda7a06471dd51b1d5781ff715c20fc7e3a5e39164423dcb732168ada50fc3d
  | 7, 34 => 0x215db729ff73a09762476957d2545a7186018dc2169c245c1e0fd220fe462343f7b9d3881a57784f
  | 7, 35 => 0x3503f6fda5416097903f23dbf004fa18dfd065d3440930dc3f0fc8e0343f735d53348e036227ad38
  | 7, 36 => 0x13df918d2a6d1e54e03f18dde191bd18deb1c2497a5de0783f0fc794d6488c43f8a88e7f6164a81e
  | 7, 37 => 0x168aa6103f1d9e5598c083063214a53a8ea1117e78c8e0785a0fc8e18c7613d027f48e0b48e91ddb
  | 7, 38 => 0x34a218dda18ddf92c8e9187e9281e389d3611c277d84240c086910239d10ddf818d8418c6335c8e
  | 7, 39 => 0x778a536c0118c8e0fdc5180015f41e18c6325e2f6ad1575522235d41c2310ca1e461de2383f3006c
  | 7, 40 => 0x460d683102035e074e4c74dce7287c18dcd18c3f0fdc6489c270984270767ae07695ce7d47679463
  | 7, 41 => 0x29a472f0a5079bd77877611e5714d749a0178dbd714e93a4db13e111b08e1b216868be80da52381e
  | 7, 42 => 0x22dd88f4c0079a57fa4f939d44a8600de060dc6518c8e85c5a936152d5bf034376fc634983f7f05a
  | 7, 43 => 0x4aa5113e090fdc573a09716500fc630044f7d4192941e035c63a61c300796f502078760fdd374c63
  | 7, 44 => 0x79d818c7913e4423dc818dbf194e61f9c394e52294936fc5a18c632383f16876239d3695f123877
  | 7, 45 => 0x2d4c00ddfb239d5695ce36e1d16938611bf858e20fc1e9506318c6382184719053a8631e4ea848b0
  | 7, 46 => 0xfc8d299f223e480fe1a6b6010fc7e4ac791f08e591d92a5222a80118deb6fe1e598b88562216926
  | 7, 47 => 0x70863849e02c1d87adc218e5724c1e74e141ddfd612561fa0423a5518c7718dc5239d30fc7e8303f
  | 7, 48 => 0x4a9cb1c4ea6103f2d522239ca71a22709bd86c7689e12858637ea58239f507863821c32345a1e44f
  | 7, 49 => 0x1d9d318ce9238604e1f91e43f876336941e079f02385a9108e23a05761ee0dc3d7c8bc3fa012f86c
  | 7, 50 => 0x778630ddbd71477079d8849d57e4b023e485f9eb9111f111eb18c6d8bc6323889049f50de16455c2
  | 7, 51 => 0x24d227786c6fe090fc6c3392a7360c695e6381e37f1d818cd41c0632384f0fc8e6fe594a9ce07922
  | 7, 52 => 0x1b1f58bd22234e21f88913c770fd351c8019183f3a64f1101e2fa171f1d53a9d51b08f761c469463
  | 7, 53 => 0xfe1b25c12875e036ce20de5a3a4c023184239a53e8631e41e1dc760fdda86c018048e4e07745da2
  | 7, 54 => 0x8e87e4a9c269641779e003432078a618c631952218c8e239eb71c3f035e58c9c224ca59725b82863
  | 7, 55 => 0x29a143e86d76211168c06fc1e7083f841026fc8e7f60c1f12b1b52a2d4c02387118c1e29863111f9
  | 7, 56 => 0x4a9fe739c58dc6318d4b7184f18c0d72e5677dcd84879231d3708633a8e26943f24c4f3a61274ddf
  | 7, 57 => 0x745177546322c722405a235bf1108f2381e74c3f708010fdc31b5ce53dbf25608764cd784634b83f
  | 7, 58 => 0x708fa974637096623c1e761a523a0913c5a86c8d6adc88104f0fc631f1e5294ea74d84900762a463
  | 7, 59 => 0x9081e716316105a07837845bf239d382076238a68d063079bd0365b2d13577dcd84de56951084895
  | 7, 60 => 0x73c4f7d83f78c3f8a43f7e4767087e6125e1f1e6238376fd17064631b4ea234630043f6fc3f6fc01
  | 7, 61 => 0x1688f97dd27081e489c513e23730ae73a094083f1e4721b61b74c1e719c22f06318c601b1d386dc4
  | 7, 62 => 0x1e43f23c6c0fc8f23e558b86307918721846fcb4004c0731225980d89cc00fcc53a80d389d235dd8
  | 7, 63 => 0x1d9157d88e0fc8e84c01238632388e47d4b708a990e6045e56611f974deb0fc60765d36107661076
  | 7, 64 => 0x239c277a6153de40b5e92d5a57ec8e1923c1e45a785d84a84f0fc8e821a55046c5f5172387669463
  | 7, 65 => 0x59819988441dcea488637545a499c21948d8046c1dcc578dd575dca794017d5bf0ddf823837238e2
  | 7, 66 => 0x74c8e9908e778320fcb093c4f18ddf790a2761c21108e48161078bc239f51da2798c80488633a43f
  | 7, 67 => 0x1d92a004637d8426d1d97e4981f077805de0645a734da0ddc51f917755e50fc3f24dbf078638a5d5
  | 7, 68 => 0x1b4631fa202a46086a557ac4480dc5238370fdd518c8f4a8ea24019709f5078645f4ea1102d0fdc5
  | 7, 69 => 0x755cd611c235dbf795d57112b4086313d8418ca98ea0c254632385a238ea214c318e631d81e30207
  | 7, 70 => 0x7948e034371c07970863718930fde518df52388e71dd40dc7775c8f169d824c761e4010ca017e44f
  | 7, 71 => 0x301ab7503f235a5064ea2f2044d5d529e0c1f06335cef1e5d30fc8e7aca677c6d230403020c995de
  | 7, 72 => 0x239fc18c6c0fdc69591f23d4b296369a01e3a43f99c011108e110c03a9c223de29987c695d5845c2
  | 7, 73 => 0x4983f0788e3b4631f9e818e3a0648f23c93036137608e1dc637d58413c0d7e08e7d5d30fc7e335c4
  | 7, 74 => 0x7b801005eb18c8e8184445e1b23c636fc8d73a093c8630dc8f3885a749c68f06c879d79a5a54d43f
  | 7, 75 => 0x71a3f8c9fa1084f23c8f71dc22d1cc1dc6329c8e739c886cb81c1f723e1418e081fa630dc0d2381e
  | 7, 76 => 0x2384f2d48f760c04e110804fd238c018df7078a9769d52988e1106d709c2959610f48b3e8a51688e
  | 7, 77 => 0x78c639a83f7b0767160c108637b9c64d46313e0938876182057ac7133a64814cf7e5e8611e31b248
  | 7, 78 => 0x74c017f12224dda110bc954b045df50fc1e0352a9b08d7acd78048b89d847783f2a48e6f5cd47e6b
  | 7, 79 => 0x1b0631d88f7f2386fd841d9cb7e21d2389347c600f48e239e01ddc586c44610637520518c4f110ea
  | 7, 80 => 0x238630043f4898418dc30fda5035cd238764a863761d223a0a7140d74dc77add1769c08b00174463
  | 7, 81 => 0x8c9662961a169c53a4db1686c708767e9de4a863849fb1d9f92f1e07441e794017d5a52f03f00444
  | 7, 82 => 0x2d0441699d03463301e37ac3f4083f36e1b36e016f5845a4634d5ca1de0913c63755051e63d2404f
  | 7, 83 => 0x13c632248e7141e18c3f181f2181d39181e7e12a238e99b5d87904f484a924dbf18c8e998d478c63
  | 7, 84 => 0x13e37169ca9b89316a3a18c7918c1e239cd1ddd83a8370347e239a518c6318cea845bf47dcb78c8f
  | 7, 85 => 0x4bde5805c218c7675ca92e4632308e4a9e51d8b5240a51f0634bd2923a0870ca629801696100dc63
  | 7, 86 => 0x716019188e23cc08e48e7ee011f8c02383f746360fc89761ce9be3a0fc3f18c2d1d8371dcc51c479
  | 7, 87 => 0x725c71da120654b74e127086318e2a18c8e111bf1f1f5708019c1d38a88c6108e7884f1f079299fb
  | 7, 88 => 0x762611c66b9c52f0b5d10fdd329d4f2353513de818dd1874b8239d22f1ce300950c9d87181e2e0fa
  | 7, 89 => 0x7101e88ca6181840fd84079d823e2c2a47e610c06fc8f489352a43f0780118d3874c6374de30fe3f
  | 7, 90 => 0x791c56fe291d9a50c92e1d837334c00de132362776161694607060818c0d18ce218c8e1807218c8e
  | 7, 91 => 0x2380118d8470a1a3a47229c1e2347718df52e1f978c7e191cc730b47448e239e3238636641918c93
  | 7, 92 => 0x7c57d1d9227f21299863078bc74da57ecc07ad9d7083f69601461f713d350fcbc239a50365b6fdd1
  | 7, 93 => 0x5f41971dd318c931e64423e2c3a88e760cd7098435c1913df93a80d1b45a23dda7588e731bf71dd5
  | 7, 94 => 0x8d6166fdfb25c3f779ce0fe2e6f4197e542709e50fc4f68938778c57b1fe1808e714777141e4e063
  | 7, 95 => 0x7e08e45e051683781c63064a62408f29cdb4aa5374dc718dc578dcb828657ac4f4e08d7f41e7480d
  | 7, 96 => 0x23a16755bf13c8f1e43f80463215d57bda51688e111d37ec636740d0fc4f709e3182094562d8e5c2
  | 7, 97 => 0x36dd37e63a70a596fdc3791d96654f0fc5a07a721d8896108e7f8e9239ad2986c6fc4f0f463034c0
  | 7, 98 => 0x7ad847088e409eb8064f71c63849bf71da5785ed004600fc8e74c3f755df034197683f0fdd5079c5
  | 7, 99 => 0x74c8f696390f48e6110529c8f066401b5e390c760fda5064ea9844418da513c2d23a0a1916613c7c
  | 7, 100 => 0x13573063
  | 8, 0 => 0x23a7a18c8e18dfd9ce7b9ea799e277979e718e4d9d9eb23e519d1c20de769d48e9d0639967323c1e
  | 8, 1 => 0x9d27f7f6658707618c3f9448f9d5d99f67a9964d9fa4d0788e77c630fc8f1da7d1d81e7567c0fc1e
  | 8, 2 => 0x1d8639d27a18e7923a4d2388f07863995c5936650fc631b2761d88f6108f9dc8e79dc28487669680
  | 8, 3 => 0x9e88f18dcd871d91e5eb9f463a048e84a6523c1e1d9a59da5118e76079c518c8e712749ec3f23c8f
  | 8, 4 => 0x23e4d78076830767348e7ac1e1d81e07a829f67b9f437a00371e5c4830760fc767648e9ea7b23e1a
  | 8, 5 => 0xa0c1e781d4a02759343f7367ca001e9e4639d1d91d9eb18df269476a088f18e5e23c8f944760fe77
  | 8, 6 => 0x1e48f9d06323c1e9d88f1d88f995d479c1e0786318d849786323a1c18e659dde7874379467e7664d
  | 8, 7 => 0xa01d99ec8f18e7a6fe7779c8f18c8e709a518ddf23d840781e8727e9da75a01d923dbf934760fc63
  | 8, 8 => 0x2388e97a1d0fc1e078639d88f23dc207a5e9d07607a7d6fe5e0fc1e23da59f6659de7879e8074c63
  | 8, 9 => 0x18c761d9f29367d7ae741da77a0c8e79c632387618dbd69678874ea18e7f9ec8f9ea519d48f61076
  | 8, 10 => 0x9e83f18c8e23c8e1b27f946659dc8f79e7779c1e3a88f764761d88e945bf079fd0fe799f8769d48e
  | 8, 11 => 0x84a75696511d8769948e87251935d99448e23dfd0fcea764639fa4d23a4d9e66518dfd18e7387076
  | 8, 12 => 0x77c6374c639f88f1da7c0fdc41d83f18c8f9d863302120dc8e239a507a7423d8418c3f23e8070a65
  | 8, 13 => 0x1da7f0fddf18e81934639367ba027d23c8e9d265944639e03f8225e7108f9967b9fa7a9348e2388f
  | 8, 14 => 0x1da780fe65a0a080fe7e0fc7618c3f9365e9dc7679e789367fa02511da5123a759f2511d9cd239eb
  | 8, 15 => 0x9fc6394677239e718e5123876239d56fc1e7508f07a4d766759fa7e8703f18c769e0639e46379c8e
  | 8, 16 => 0x7ca799dc8f830769d9bd3a9849da7823e749e43f6fe0c0fd8423e1a9fe656101e9448f0fdd476476
  | 8, 17 => 0x18c8f6f463946800788f3a9c223dd8a00769e08e6127b762780781e9e88e2383f23c6323e741d81e
  | 8, 18 => 0x9948f9fc8e979d89fdc29467918c769443f23a51709d32388f18c1e1d86c9367c301f218c1e9f67f
  | 8, 19 => 0x788e945bd9f8639f2080dc8e9d64d23a799e6819d1d323c8f0fc630dc6c18cc079c630de7387208
  | 8, 20 => 0x7088f0dda59e01e2383f9948f1d81e6fe65994630fe83871e0a043f79c8f23e7c9dde70788e1d9d9
  | 8, 21 => 0x9f8761da1d756809e27a18e1223e781d8760fc6c9de5123a7c23c8e0781e23c1e1d9d50de7e2383f
  | 8, 22 => 0x23c639e27f7148f1d87618c8f23e5e1da5e9967f30265944639348e388ea9f27f1d81e23e7c9943f
  | 8, 23 => 0x23e7f9dde7946797f48f9da1c935c57ac6318c799d275945c477c3f3aa7c07a799946323a4d3008e
  | 8, 24 => 0x9da1c830760781e18e129ce746948e9f27d97a7e23a791e66518e7c1da7b07a7a0fc639341e83076
  | 8, 25 => 0x23dbd934769f283781849f4370ddbf23e519ee1c23a7a7108f18dd41d83f8703f239bfa0de018c8e
  | 8, 26 => 0x9f48f23e4d3a88f1d9d87ca1c1d88f1d8632386323dbd0dc7607a659e08f1d9f21d88e0fd841d88e
  | 8, 27 => 0x9946c0fc37735c27ac8e765bf9fe1c23da507a1c944769fc3723a510fdd81da4d7146c18dbf18e7c
  | 8, 28 => 0x2388f9358487682820637ae769fa7469463a0a8074cea23e790781e079d46fe653003f9d88f18c37
  | 8, 29 => 0x23a1da003718e650fc379f67d7ae75078379781e1da8118e7b3aa7a934760fc3f
  | 9, 0 => 0x1d8370dc370dc370dc370dc8f1d8760dc370dc8f23c761d83723c37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 6 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 7 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 8 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 9 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 10 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 11 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 12 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 162 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 835 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 835 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 728 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 213 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 213 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (6078751313766387740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128743__k11_aux

theorem PEqualNP.Outside.V_meta_128743__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6078751313766387740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6078751313766387740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128743__k11_aux.upper, PEqualNP.Outside.V_meta_128743__k11_aux.lower⟩
