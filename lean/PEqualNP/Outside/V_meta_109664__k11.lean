import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109664__k11_aux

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

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffc0ffc0f0c0f0c0c000c00000000000ffc0ffc0f0c0f0c0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffc0ffc0fac0fac0c000c00000000000ffc0ffc0fac0fac0c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00faf0fa00ffff000000000000ffffff00faf0fa00ffff000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffc0f0f0f0c0ffffc00000000000ffffffc0f0f0f0c0ffffc00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffc0faf0fac0ffffc00000000000ffffffc0faf0fac0ffffc00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 46), (14, 78), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (66, 70), (68, 70), (68, 76), (72, 76), (72, 104), (74, 78), (74, 106), (96, 104), (98, 102), (98, 106), (100, 102), (100, 108)]
def r1sG : List Nat := [6, 12, 14, 14, 38, 38, 40, 42, 42, 44, 44, 66, 68, 68, 72, 72, 74, 74, 96, 98, 98, 100, 100]
def r2sG : List Nat := [70, 76, 46, 78, 46, 102, 104, 46, 106, 46, 108, 70, 70, 76, 76, 104, 78, 106, 104, 102, 106, 102, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [110012033551430]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07f0078f9d80d8fcd84defff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e87f4afcfbda5fafdd8ddefffd6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 73), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (38, 46), (38, 102), (39, 47), (39, 103), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (65, 73), (66, 70), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77), (72, 73), (72, 76), (72, 104), (74, 75), (74, 78), (74, 106), (96, 104), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (100, 102), (100, 108), (101, 103), (101, 109)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 14, 14, 15, 15, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 65, 66, 67, 67, 68, 68, 69, 69, 72, 72, 72, 74, 74, 74, 96, 97, 98, 98, 99, 99, 100, 100, 101, 101]
def r2sG : List Nat := [70, 71, 73, 75, 76, 77, 46, 78, 47, 79, 46, 102, 47, 103, 104, 105, 46, 106, 47, 107, 46, 108, 47, 109, 73, 70, 71, 75, 70, 76, 71, 77, 73, 76, 104, 75, 78, 106, 104, 105, 102, 106, 103, 107, 102, 108, 103, 109]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [111115856923718, 47448169465390, 81548798740840, 47344672851502, 81424714516806]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x238fe200
  | 6, 0 => 0xb1606fc2a3f1d6578db902a285fa10ad855ac9dc6bd4974151c7c01e2c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fffff000000000000ffff00000000ff000000ff000000ff000000ff00fafa0000fafa0000fafa0000fafac0c00000c0c00000c0c00000c0c0ffff0000ffff0000000000000000
  | 0, 1 => 0x33330000333300003333000033330000000000000000ffff0000ffffff00000000000000ff0000000000ffff0000aaaa0000ffff0000aaaa00000000ffff000000000000fffff0f00000f0f00000f0f00000f0f000ff000000ff000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4396e06d43976643916063c97606b4397063976a06432970649768064376506
  | 7, 0, 0 => 0x4397606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf380e0f3fcbcc80cdccb32e0fff0f0fc00cffc000fffc00003f00ffc3fcfc80fdfcbfff000000003fc3ffffff000000
  | 0, 1 => 0xf0c7f1f0c034000000ffffff000000ffc000ffc0cdffff2e003fff0003fff000f0f03ff3ffc0ff003c03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f385e5f3fcbcc89cdccb32e0aed090ac00cffe400fffd40aaffa9ffd7fcfd9bfffdbfff551056553fc3ffffffaaeabf
  | 0, 1 => 0xa0c7a1a0c034000000551540aae400ffd540ffedcdffff6e001bff0002bff512f6f53ff3550056002803
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb00286749bd582708166842f39d473da
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 73), (12, 76), (13, 77), (16, 48), (17, 49), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (33, 49), (36, 52), (37, 53), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (65, 73), (68, 76), (68, 84), (69, 77), (69, 85), (72, 73), (72, 76), (72, 104), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (88, 89), (88, 92), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [9, 12, 13, 16, 17, 20, 20, 21, 21, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 65, 68, 68, 69, 69, 72, 72, 72, 80, 80, 81, 81, 81, 88, 88, 88, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [73, 76, 77, 48, 49, 52, 84, 53, 85, 56, 57, 89, 60, 92, 61, 93, 48, 49, 52, 53, 56, 104, 57, 105, 60, 108, 61, 109, 73, 76, 84, 77, 85, 73, 76, 104, 84, 112, 85, 89, 113, 89, 92, 120, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [97192179419468, 111175988228180]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000fff000000ff00000fff800e0e0ff0fe07f0001ef0cf1e6cc1c19ccacd95ffffff0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff9280fff56b8aaff1455ffff855e8ebff0fe07f0455ef0cf1e6cc3c39ccacd95ffffffaa0a947
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 50), (36, 52), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (66, 70), (68, 70), (68, 76), (68, 84), (72, 76), (72, 104), (74, 78), (74, 106), (80, 84), (80, 112), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 26, 28, 28, 30, 30, 32, 34, 36, 38, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 66, 68, 68, 68, 72, 72, 74, 74, 80, 80, 82, 82, 88, 88, 90, 90, 96, 96, 98, 98, 98, 100, 100, 100]
def r2sG : List Nat := [70, 76, 46, 78, 48, 50, 52, 84, 54, 86, 56, 58, 60, 92, 62, 94, 48, 50, 52, 46, 54, 102, 56, 104, 46, 58, 106, 46, 60, 108, 70, 70, 76, 84, 76, 104, 78, 106, 84, 112, 86, 114, 92, 120, 94, 122, 104, 112, 102, 106, 114, 102, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [110115112766534, 46309851934766, 110080653930580, 48543403099694, 110080754987092, 110080652363340, 110339358601300, 74896380946502, 107916055956550, 90255150442566, 81424697681990]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 79
  | 7 => 40
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeb01fc49ad6000368c61d06a638c565459e27c0e4caf8ab3
  | 6, 0 => 0xb9965a73b82a80b4b6958f96affe837bae5a0ed7adb1ba19ac59e2bfac45e05aabe7c392abe60cd3a83d884ca419e321a1ad701997485f959466a005922f7b7b90a725958eac80a88ea3d2b88870eb76870511b78329b9df78a8109f77c76deb74da41bc7220ee196806fd8b659ff4e564803cb063a15aab5de93095569c1d0c556cd20e5204903b4f1910f24d2160bd4900c2cb47d0e34d45a37942449e8a5c427ffe9d36b6673e365b989035b9919034efbed1321fc6b12f395dc42f2285752cc3c1982c0bc92f29bc494725ff5e98233de51b1fd30ae51f376cbd1e1952e61d8a736a1d37a65c199158640794ed70062913b104f3b3ee017a20cc0114de3f
  | 6, 1 => 0xfdfd1678fb022fcef013c9e3eea7f024e7bafe93e67bf2ebe399ed5fe0379701dac49cd7d53f521ed37497c9d208be0acf097fc5cbfa0de6c9dcc0d1
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9d208be0ace5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f99f0900429ea5623e9629d1cc8ed503768a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed160b05f565f4485974900c2cb45cf79b544996c483b20f4e134e3af23317f9f3e2faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf7701993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8080aaaa8080aaaa8080aaaa808141414141414141414141414141414142aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002222222222222222222222222222222255505550555055500000000000000000
  | 0, 1 => 0xaaaaaaaaa0a0a0a0aaaaaaaa0000000154015401540154015401540154015402020202020202020202020202020202050505050505050505000500050005000aa00aa00aa00aa00000000000000000154015401540154014001400140014002828282828282828000000000000000055555500555555005555550055555500
  | 0, 2 => 0xaaaa2222aaaa2222aaaa2222aaaa222200004444000044440000444400004444888888888888888888888888888888880000000000000005555555555555555aaaaaa0000000000aaaaaa000000000155555555555555555555555400000002aaaaaaa80000000000000000000000055555555505050500000000000000000
  | 0, 3 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000015555555400000001555555562202220222022202220222022202220444444444040404044444444404040400000aaaa0000aaaa0000aaaa0000aaab54015401540154011001100110011002aa82aa82aa82aa82aa82aa82aa82aa855555555505050505555555550505050
  | 0, 4 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b54015401400140015401540140014002222202022222020222220202222202000000055000000550000005500000055aaaa8888aaaa8888aaaa8888aaaa888954015401540154015401540000000002aaaaaaaaaaaaaaaaaaa80002aaa800000550055005500550055005500550055
  | 0, 5 => 0xaa88aa88aa88aa88888888888888888941414141414141414141414000000002aaa802aaaaa802aaaaa802aaaaa802ad54455445544554455445544554455448800880088008800880088008800880040404040404040404040404040404042828282828282828202020202020202055555555555555555500550055005500
  | 0, 6 => 0xaaaaaa00aaaaaa00aaaa0000aaaa000054545454545454545454545454545456222222222222222202020202020202044444444444444444400440044004400a0a0a0a000000000a0a0a0a00000000111111111111111111111111000000002aaaaaaaa22222222aaaaaaaa222222244444444000000004444444400000000
  | 0, 7 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555555555551111111111111112222222222222222000000000000000050504040505040405050404050504040aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a151515151515151515151515151515152aaaaaaaaa802a802aaaaaaaaa802a8055005500000000005500550000000000
  | 0, 8 => 0x55555555555500005555555555550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2031c34828f06386855080c60116a1018a022542080e182a8406080805
  | 6, 0, 0 => 0xc7013e782b00080c7063a158004063831c0ac007831c180856005020e0c04db00080c3013415800406641010ac004130618085600602031c342b00085c18e0c15800406383160ac00a040638315600502031c186b00080c70d0a25801306383010ac009031c180916
  | 6, 0, 1 => 0x101ac0cac2b001c1809b3c158004063832a0ac002031c05485600502031c180b00080d406022d8004063939f0ac002034c180856001018e0c942b00080c301481580031c18a9e0ac00a04460c7066000c7061a782b00080d1060215800410843010ac00a0406180a06
  | 6, 0, 2 => 0x1018e0c9c2b00080c706681580040e0c7060ac002031c54f856001018e1a7c2b00300c7330215800406383320ac0018e0c04f05600c418e0cc02b00080c7065e15800406397010ac00a04100c3016008c18e0c782b00080c706024180030c0501e0ac0022d06180856
  | 6, 0, 3 => 0x101862a802b00080c30d40158004460c71f0ac00203027d005600e41b80c042b0008383153615800406185010ac0020e0c34d856005018e0c04f30008dc7060215800406383360ac0020e027cd856001018e0c040300080c7066a158008061809e0ac1018e02342897
  | 6, 0, 4 => 0x281018e027d800406180a00ac002080618a85600104030c342b00088c18640158004100c09f0ac002031c300856001018e0cf9eb00080c706781580040c0501b0ac002031c18a856001018e0c342b00080c73b022580040639d0d0ac002031c04f856
  | 7, 0, 0 => 0x80c70602342b80281018e0c05823f06383010ae1018e74180857621018e0c042b92080c7060215c004100c3010ac1018e0c042bd7080c70602c02b8406383014015c2031c181010ae101ac1c180857080c73b0c042b80080c706021582031c180ab0ae0022306383056
  | 7, 0, 1 => 0x1018e027c2b14080c7060215c2031c1808522e1018e70180857080d40e0c042bb9080c7060215cc0406383010ae111831c180857080c70666042b8406383010a25c0031c1809e0ac101991c180857080c70602145b84420c7060215c20806383010ae1018e0c04a857
  | 7, 0, 2 => 0x80c706027c2b80080c301401580041c1809b0ad002031c180857001018e0c542b00080c7061a1582031c19f010ae1018e0c04f057
  | 8, 0, 0 => 0x2031c180856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000e3fff780003b83cf3cfffffff00000003fc0003fff000000ff000003ffc0000003800f00e1cccc11ceb2cb783c3f80000000
  | 0, 1 => 0xff000efffc000003c3c3fc0fc0e00000000e30c3780003b800f00e00f0f00000000003c3c3800f00ee0000e0000000003ffc3fc0fffe
  | 0, 2 => 0xe3ff3ee317ffcb8c00fb8c50002e3333ee314d348000003fffffff000000ff000003fffffffff0000ff000000000003fc00380000000
  | 0, 3 => 0x1ffff11f0c30c003fffc000ffff00c0c01ce32c3470000073ac30dff00fffffc003c03c3c0700c80ce0f0fefff3ff3ffc003bffff3cf
  | 0, 4 => 0x1ffff11fef3cf4000003fc0f00e00cc0000e32cb7fc003c03f00011cffc11cebfff403c3c3fc00000ffffff0003ffc3fc3c3c03f03f1
  | 0, 5 => 0x1cfcf11ceb2cb780003b83c0000ffff0f00ffffc473f3c7ffaff2f00c0c01c03203380003b80430c2e0000e00e30c37fffffffc0fc0e
  | 0, 6 => 0xfff00003ffc3fffffffc73cf21cccc100e30c34733304700c80ce00000e0f0000073330473a0000ffccc1ffff2cb470000073a0000
  | 0, 7 => 0xe0ff0ee0f3fffffffffc73acb2d1cccc100000000000000038f3cdffffffe0f3cf3ff3333ff3efbeffff0f0fffff038000003fc00000
  | 0, 8 => 0x3fffc03ffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6ff4b6dfffff791557f93cf3cfffffff92828a2ffeaa83fff5d7492ff08495fffc1014153908f00e3cccc33ceb2cb7b7d7fe4a0a28b
  | 0, 1 => 0xfffffffffffffd27c3d3fc8fc0e24444324e30c3791557f928f28f49f0f49202802927c3d3d88f00ee4555f80828a2f6ffff3fdffffe
  | 0, 2 => 0xd3ff3ccb5fffc90400d20800002c3333cc314d348000001b5f5d74dbaaa0ff7d75d3fffffffffffffffaaa092800003fffffe4a0a28b
  | 0, 3 => 0x1baaa01b0c30c001557c000a28b2cc4c33ce32c34f3330cf3acb2d6d00f7b6a0003d27c3d2f88e80eedf5fffff3ff3ffffffffffffff
  | 0, 4 => 0x3feee33fef3cf527c3d3fc8fc0e34cc432ceb2cb490000c0200001beffcb7dfffff527c3d3fc8fc0effffffdbdfffeed83c2c03703f1
  | 0, 5 => 0x7dfcf7beebacbf91557f93cf3cfb6ff0b49dfffc5f7f3dfffaff2f08c0c03c23203300447300430c2e4555fa4e38e3ffffffffe8fe8f
  | 0, 6 => 0xdbfffcdb5fffeb6eeef36c73cf23cccc334e30c34f3330cf28ca0de40000e4f14510f3330cf3acb2dffeee3ffff7df4f22200f3a4924
  | 0, 7 => 0xf6ff5fedfffffffffffefbaebaf3cccc31082082691552d93cf3cdfffffff6f3cf3ff3777ff3efbeffffaf4fffff5f9268283fc85c04
  | 0, 8 => 0x3fffea3ffffff4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 18
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74dbd65e39b6213bcd8be29df27829dace721a0e6b67b02c595e9aa0925d2c594e59c88df7317f9f3e2d45f5f920b6c2f51e386e0314e06d240bd32a630bbcc18e01993be9
  | 7, 0 => 0xce630649be7047f6a6db65159eb586be91edaff8407e1838
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 79 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 79 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 40 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 40 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 73), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (18, 50), (19, 51), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 50), (35, 51), (36, 52), (37, 53), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (65, 73), (66, 70), (67, 71), (67, 75), (68, 70), (68, 76), (68, 84), (69, 71), (69, 77), (69, 85), (72, 73), (72, 76), (72, 104), (74, 75), (74, 78), (74, 106), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 104), (96, 112), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 65, 66, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 81, 82, 82, 83, 83, 83, 88, 88, 88, 90, 90, 90, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [70, 71, 73, 75, 76, 77, 46, 78, 47, 79, 48, 49, 50, 51, 52, 84, 53, 85, 54, 86, 55, 87, 56, 57, 89, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 50, 51, 52, 53, 46, 54, 102, 47, 55, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 73, 70, 71, 75, 70, 76, 84, 71, 77, 85, 73, 76, 104, 75, 78, 106, 84, 112, 85, 89, 113, 86, 114, 87, 91, 115, 89, 92, 120, 91, 94, 122, 104, 112, 105, 113, 102, 106, 114, 103, 107, 115, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [49647226471982, 99141254983784, 111408822235220, 81799050515532, 47413541089326, 110080670773588, 75931484842054, 91393270099529, 109239595511912, 111175887368788, 75154734926156, 109019879328070, 43015494774830, 47413660763694, 97192212383308, 46566560313704, 34218529146416, 99085620037958, 47448169465390, 111438619494726, 99124075114566, 91393335438918, 110080769870150, 111407881138260]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 12
  | 6 => 186
  | 7 => 1051
  | 8 => 668
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe81234f5e1d61f8cb8c2b65f9c6faac69814a4e496124f9f7e1b54a83be669723459da0030260a0d216e108c2054d9d3
  | 6, 0 => 0x5827bf9d55c99a875204b99a5045ff404dfed65a4d3231df4d1bba1d4c4696d24a722e714a219f004877f9ed45dfce38434cc0194339d788423389603fda365d3c6d37a639299cc4386e5ce637e695cc373413d733dcda2533a84f0532588b0e322b2d5f2f40cafe2e6a66262dcd1b852dc8a4dd2ade3abd287c23c5272e7a4127219b93270776a4255462ca21735bec206e01051f4fa2111de258bd1c5dc9691ae8091f19b481a618e8d3af187d08ca17f6bf5a17575c6716c70bf114e6531a145c18c9136996ed13476bbd133958aa0f4f29900dc7dc8b0cd500610b550d550b336ed00b1f5cdd08e03ec203eb20ac03b4cf1902d317d80098d5e3004e1e20
  | 6, 1 => 0xb95fa36bb36cc8c7b35d0ba9b1c02771adf4fb33ada084bdad881adcacc924bca5785833a4e39258a447695aa2d7de40a1e23a5ba17ec199a09b24829e5410939e06df169c62a2319b3509fd9ae1b1769aae89d3991406c7989d504497d1c7b497a8c4fa96e0a606963917019493d5458fbd80028d3edd6c896a180986ab40ea8596156382eb176c825fd25981b82cff803e318b7ef885c97d8f92ad7c25f0887ba76f887ab705167a186714790245a6789ab80a782f60727761247376ea9a39768759c7762c856c748ff4166f9118e16e78d7746ca6a2a76b15369a6a73e51969efa3fe63cc8af9626f88f9624346825eca58fc5dc518ff594311d4591270ca
  | 6, 2 => 0xff4fde0afe9deb4afda3fbd3fc1e5390fbef4c6cfbbd806afaad3524fa09fe97fa038d7df761ff65f68a9f64f646d690f42767d3f3ff91d6f3a5fe6bf248ef08f12c9683f12b7a0def3cf654edecec57ecb57cdbea1b5f7de8e16477e7ac0757e62fe16ce4f684a5e131d703e0bae68fdfe4e05cdf4548b4df251f8fdd6cff99dd508f0fdaa165ecda40ab0ed97efaaad91d3878d7b1e144d769e0c8d74473b0d1c38146d12d4ba0cff5ec56cc992fd2cb229093cb028a1dc985f115c8ba0071c6260684c4c158e1c405e489c34a0c9cc1902c07c151598dc1229f1bb9f35471b993056db96108cf
  | 7, 0 => 0xe262e370e150fb00e02eb100dcbec5d0da73adf0d69f8b30d634f9d0d1c85c60cb169890c09eee00befe3130bb538790b37ca880b336ed00ac3c2f00ac27edd0a606dbb0a35e04f0990f8f60935c21c0891d3ec085d631f08188a68080ed28007f0224907c8a35407b3f6a5079bf5080758499e07392e7e06d5343206a7373d06702c4b06088b0005cb050505b5f86d057d9fd9052e909a04c274a2047e33be046c56c7046b9328044f8bc203b4ae7b037b8987036ac1880313303703037fac02d6b59702b5072002af72fa027938940247ab3101f65bcb01db182601d9bbc601844485015e94f701520e140104198300e3454100bd337000a6187500a4a32e
  | 7, 1 => 0x1e15127d1e0e2f5b1df8bd821d3f06c81cbc460c1cb72b1e1ca890f01c8be4b11c71e4881c60547b1c4519d01bf5e1041bd8fca61baa94c31ad303bf1a42a17d1a3cd7d119a3723619a027c1195e111b193ad3a71931313f18f6745818ee90b718b82046187ebe00187aa23a17e67a6017bbf6e5179f56e0175f864b174d9cd01735268417294bbb16aed34e161db57d15e1007b15c9631715a94cee159dd11215432df714e9bf2214d1eced14bc4ede14918ffc146ac20b13fbf5b413870ab2133f340b13007f4512468c3812373fbc11a83f7a1164664f11427efe112d10cb111ba5e110e841a410e54b2410c2f50510a7b39f107ee1450f6004aa0edc26a3
  | 7, 2 => 0x2cc663a72cbf2b5e2c7c665d2c6000622bd1ffa62b9c88de2b30777a2b2ee6b12adb17f52aafe87f2a838c252a695e602a23f4e029ecf39b29e3487529c92c4f29bb7521295b6156293a71f92904cf2528e7344628a985ec2831dca6282aaa3b27e6ad5c27af3d69274327e327081a1826e44d47265d7657264359e62604191425615580251ff9a024a356ad246cacb823f9ae8823daaaca2378220f2372d72e236cd5f9236c03ce233d998e22ee679722c0e18222776461226f8be6222e29c821607633213c928e20f2b3e120bfad6f20ae5540208e22142086e9f0207c9ad72024fee32014f6c6200418631ffdbfd21fb56d7a1fa8382e1e2849d61e22fe39
  | 7, 3 => 0x3d1524cf3ced208a3cab25403ca515ab3c6ac7813c4aac9b3c338dad3c3132a73c1464d73c0b4e913c09677a3bf571b33b48865e3a8e268839ac2e7f395d73d2393e297539319ee83901eade38dddf4338a5bb7e388b9820376fefa536c9134d36c2c610365c1b0335ad2d6435182b3f34fd8f9434b1ebf2348dc0ab347ab70e33c8214233a2557d33754981332632b2328181fc32385ea931db9e163146bc5e3127751930f34d8830ea050630e893b330c187482fa77c282fa68c182f9746aa2f8cd8d72f8cbdb42f8b44352f40cafe2f3496002f0fa6db2ea2529b2e62bb862e50538c2e44bd4a2dd1e7c02d46e0c92d4018832d25b5b72d121e5d2cfe0c6a
  | 7, 4 => 0x4cbe08404c83a5fa4c30b8a94bf834c04be803844b7e2cae4b4d97c54a77870c4a5ad3524a4b7af34a256f2949f3b1cf498c6bec49509259493c1125485b9b8f484b38dc48471d164846a5004842a79c47dec64c478b049c4776b23b472c79c246ec3db946eb99b446e3fac846dbfe3246d9299546c0e4b846168c2a45cce87f4575c7ca44b6d06644589164442856a043c39038436df6ca434e2aa44345535f42d04324428bfec1427d6d00427afdc5426384a3424d1e51422a4e4241551bd7413a5ccf412de94d4128b858405c40e33f8ec7693f3f760b3f3928bc3f0028873ec585cf3eb17d2b3e9e3d9f3e96e1f93e53053f3e4b1ee13e08039e3d30a39d
  | 7, 5 => 0x5beec3b25bd03aab5bc1c96e5b2f385c5a9269665a87a3155a1e2c7e5a0cd1305a0910cb59ed6ff659e4753359d8766e59b96e775982fb38594ce299592b8b195907a1d558712b4358542b185843081a580bbd9557efe95c57973c49578f333a57542c3156d087e556b3e7e056351a4054c5c3a154ac18085476faa3543b8d5a5410e65d53fe502253e5121853da855c53d021ab53be1ef953ba1c82539de95c52f73cc452b2bba452b0354c5296af3e5230629b51bceae651bb169f50dcb163505c8c79505711a45053c1a24fdeef984fdc9dd44fabcb124f9b58fd4f6337d84f4f623a4ebf7f264deb255e4d7ce0cc4d6c88044d5c95d24d3e1ed84cc6422d
  | 7, 6 => 0x6cf2899a6cae4af66c30ddd46bd7c96d6bc734426b34f9f16b12ba756af45aa56a7750716a4db41f6983ba1369700417689eea76685310e868196025680b800c679e9220679d2e7c6788b51967828600674794956733971466fc8cd366e948406683e52d665c3713661cab186566451d6501cb2c64e4a61b64900777646933cc64271bc16401096263686534630a18df62f2ad8e629bae85628166f96227006461e772176181971b60171ebd5ff72cc25fd8ab745fce97245fb94ce95fa1511e5f57bf115ed23b835e3f459e5e21f32a5e0842b65d81b6995d78e3785d4a518f5d378f395d343a3d5ccf3d1d5cc422255c79e6b45c6f06355c38ab025c071ca9
  | 7, 7 => 0x7e014e3d7d0d2faf7cff4c067cc9d9287c09507f7bfd909a7b9f24317b643d287b3cfa317b35cfc17b22aca07b205a2c7ab75ba97a82de5e7a5cce307a33cbf279fe75a079f31e1879a807f87945febf7907e916790245a678756459786ac26e78632f64783dceec77a84a147713c9a1770b5dba76eaa69076ea53cb76abe47e767e664a76547652761865427613468f7610b796754e146e746f70fc744c28c0742d5f6d73e68f5273cf13187378819a7294d837728b6a44727fd6507170b811713c407e708c04e070833a4e70509656703d20ac6fc629b76ed607c66ecd3cef6eabc5f96e93a4626e36c65d6e25465f6df680d76dd47e7a6d463c936cf31dd5
  | 7, 8 => 0x8d8ed3618d3c171e8cf3e6278cd964bb8cb041aa8c85d2718c4661908c24ff4b8bd8e1a98b02c9b08ab1aaa88a891d648a36db3189f3052f89a4f14a898c180c8951777288f805f588d88a2d88c72f6c88816c498850a225884a06e7883da61f880cee8687c77d85877072c3876543ae875bae1686edd94586a4b7d68698f625868b433b861c2e0f85ab3a8684b54a5f847892e4845e76be840328a083fff40483e9d2f583b3d1098395fa12833ce7a0828287ca82483f6781a401858168d1ec8159c9f08150ff1981039ef480fa3ff280a90889803e318b7fefb15a7f1aac2e7f19fcc57ebd748f7ea358697e86ee8c7e738c597e36f1407e1cc0b37e091308
  | 7, 9 => 0x9f7181e09f3780289f3403d49eeddbd39ecddde99eb763869e7462ac9e5a14da9e57715f9e0341399dede79d9dbfc3e49d6834e89d1cd3b69d16fe069d12b76f9cc227399cbd756f9cb2a2349c9822559b92527f9b890ca29b78c7539b4af1969b14c1819b0d9c679a71029c9a1f044199a96ef6998905879932bd7e984822e49757991a97457b0a97047a5c970011f096e4dc7b966ea3a395e60261957a449894a40e8993da54a193b70d16928f3749922dcc259210642891e919b991d10b0191c74ca491bbdcff91b217d39144f39b910cf41090faa97290e847ba9063591e8f6852a28f4736618ebddac68eb62a0d8e8552348e0bc07a8deb1aab8dc931fe
  | 7, 10 => 0xb1108cb0b0eb5c7fb010d0e0afbc9eafafa095e0af153b88aedcd46baec5fbf8aec19b9faeb1f0d4ae86b496ae5f719fadf88a58ade1cdefadcaebecadbbb5eead4b575dad29ffa9acbd1471ac82173dac65e7a8ac574cb8ac523555ab8d39dcab71d81caaf7b587aa4dffc0aa3945d7aa1d5a1caa0d11a7a9c19100a93fb1fca8b0567ea8984b13a889f077a868787fa8564541a7c9973aa7a959eca7596435a71f4004a6eefa16a6b7216ca6971700a66ecf14a5fb676fa5ecd2b1a5b7b460a56f79faa5577d20a51e3323a4e4364da488fc3ea3f275a7a3db9fefa30fcab5a2d7f20ba2c9a55ca1d49452a1bba7cca1b458e3a1af4b50a0fc0317a03c146b
  | 7, 11 => 0xbe5da3e2be455becbe106f4dbd9f2fcabd816734bd13b98abcf52ed7bcb8b0f6bcb49530bc8cd5b6bc83d1adbc7cbc86bc464da1bc346a2ebc315068bc21c0afbbe8989fbbc864ccbbc40b66bbc3745abb907953bb70eca8bb3418a8bb119da2bae25455bace1b3bba0d184dba0287efb9877487b9279b05b918c9e5b8f1c043b846c6edb8326cf4b817c68eb7a1f54db78e6097b754e947b73dbb3eb710088cb6c19e31b6a0808bb633bef0b5e996d6b5b165e7b5a4d64fb5663557b55e57c8b55bb435b54488cab5371cfab51290e2b50b2473b3d4c4eeb35d4953b35499ecb32dd002b30c7f63b30675b2b2b65ccfb21d5ff9b20a6775b1a96937b11cd10c
  | 7, 12 => 0xcd5ae5fbcd2dcdf1cd1e72efcc9c318dcc864a19cc669e25cc446739cbedf5bbcbc5e90bcbc4d2aacbaf31f0cb37e1d1cb214f4fcb03894ccaf61bb6caf4f3c1caed72a9ca3a5173c9911ba5c96a27d9c952a32ec9505111c945605bc8c84686c8844109c85e1addc831047bc819e380c813aa97c61e73d1c5f8d7a5c5d810bac5d78b1bc5687563c56630fac522a6e1c4c92326c490a242c4843f77c47d0c9cc403ad38c3d0f86dc37cf984c35d7126c33a5035c3246cf4c2cf61aec2a30e25c24e5a2fc23c49c4c21e179cc1ef4465c1dcdf04c1ae50e5c1894602c17e92afc1609695c0f11e14c0c99b53c0659019c02dd430bff34b80bf9b2b24bf40bc43
  | 7, 13 => 0xdb357291db322c43db2e107ddb234179dae8fa02da222d67d9c529f5d9521e35d8fdc39bd8c55910d8b3a6c1d79fc674d769e0c8d72631afd7221c99d71006a7d6cee20ad654ba97d633f60ad62b2b33d615db83d5fe0f03d5b7f70fd5b7368bd58334a3d5669d3bd41d58d6d40d082cd3c5372bd39f0defd2dea27dd2b9af9bd2b1965ad295f810d25c038fd25b286bd24e403bd1b7c9a9d1a91410d17ff0ffd0f9b3c2d0f91e54d0dc7e4fd0a890fed0a2f2ecd0563805d045cd86d02cc86ad008803ecff07d63cfd519a2cf765337cf64d7cccf1008b0cf007eb0ceb75b5dce9ae0cdce46616dce26e691ce143b7dcdbd0c68cd955fcccd88a925cd679067
  | 7, 14 => 0xe8773174e83af8b5e8314373e811a6d8e7014dfae603d098e5fce83be5ba54d6e5ae792ee5abbc3ae5a4353ce4d7559fe4d20265e4a4eb30e485ba91e47fdda4e43165f4e4205b86e403b329e4002b32e3f14ce3e3d9d697e3ba8fd6e35afae6e3342eb0e331f3dee329c42fe25d25b7e24be533e241f56be1e899f6e1d46842e0b26669e08e32fbe02fe6a6e02ea024e01c9ac7dfdf8bdfdfdd4bbcdfc005fcdf6a9961df58acbddf56673fdf4ebc90dedfcd84de62d2f5de562c78de50faa1de4894d4de096a95dda7b50cdd6ea5dadd2b985edd17d239dca9fd68dca64ce1dc198727dc16dd87dbef145fdbcdf797dbbe72bfdb78bcafdb57c61adb3e52f8
  | 7, 15 => 0xf9c94e43f992519bf9573119f905cab7f8e60afef8b68fc1f87c35dcf85763bff7fd7f57f7cb9982f7c64833f7ae3510f6ccd831f6ba9977f6819ca5f5fd26dcf5ef30d3f5e03c05f55cc17ef55b6da7f4c4b163f48dc47df4694b06f44badfaf40e2feef30616abf26ec657f2426102f23eb278f1ee5b8bf19ff405f111f5d6f05a6807f03144f6ef7299a1ef59e4f5ef55f99ceefdf988ee9f484bee67cfafee587d50ee0f2c2aedb5ee6dedb1d2a7ed8889f2ed145c1aecb57cdbeca061deec7bd2e2ec296628ec1a55b1ebadf43beb477ce2eae07d5bead28c38eab89a10ea72a264ea3aecf0e9d6bf0ce9d2a346e9608915e954da0ae8b96856e87e4c4e
  | 7, 16 => 0xff0e5f39feff169ffef68ba2fed42663fe932c9efe8e9fb3fe172c6afe126964fe0093cffca4eae2fc792c06fc6a6169fbc92630fb914d86fb5e3d05fb48fb2efb44f4a7fb2378b5fb0e9d19fafbe805faa06856fa9bb945fa979d7ffa2ef952fa157eacfa06cc4ff9f3480a
  | 8, 0 => 0x1dedaf2f1d6cc1251d29cf891cf51ab41c21cf931b5837d81b23c1681ac0a6871a80a4a91a69146e194af0fa19056fde17f479d317beeb92179e9253166078f415ecdf7b15c9f8f41526407d14e4c638144d75e4143b447a13e03d4013b0aa6913525e141203cd3d12034bf411a74fbc1134d98b10fb98ac10cf47f710bf0189100673930ea43b7c0e5087eb0e1ba54d0e0815b50dadfa5a0d0d0f390c5d09e50bfe0a830b006cfe0af4c63f0a1fa6d609de22d1093852f109362f25091c8009090539cd07db97c8072f7f9a0681adb405dedabf0570b7a904da41170449746d039fa6b502c61e3b0207384501203cb5011ae94c0067243900274461002734cd
  | 8, 1 => 0x38b59803379bce51377c809f3758d8c136703f8936650291360b263135d77e8e35ca05f634fd8f9434f2412834a6bbf3348ca9593415ef4932c6f13132c3fab13271372f31b11721316461b03158e5f73157935130ef0df930290db42eeb9d9e2ecb0af82e5ad0f42de250752dc2dfc42dba14ed2d9c2f0a2d85324f2d4e2c012d137bb42d121e5d2b61d0852b1fd4852af013f42a68cb1328e43b1e28e371b927dc96a0278bc27426516308263c19f42617efd52603f20d25eb3ab625cf8ed225050bbd24582c8423c8f7f1237cdf752353bc6422a83ace227c5c6320e76f1520d53b2f20d44a15209f67772073dbac1f233dd11f1de2f31ee09f861e4a28f4
  | 8, 2 => 0x528778155259d3f652307e3351b693ab5193eedc5169f3c25148bef54fd860234fd261444f47666b4ef8d9b44d7b386b4d6518eb4d625a1e4d2c78994d1f0d0a4bda97b44b9d19a84b8cf7014b7de2204a3e124249d14abc48c49ed0485d335647e83f4847b4076a479eb2bf4747e7a84729fcca4719203d467d24f3465611ed455186bb454ab35b451c491b43ce3f7143007ac44210a9cf41a5e610416b83fa4129e34b40fbaa5140bb73743ff68f7c3fb6052e3f6bf1183ea9d6383e95daab3e8e344a3e70b6583d5b38783cc3a4413c82caf53c72e43a3c47a3c83c1a0eb13bec44403b6409d33b20111c3ab903833a9b4ae03a5d6d8d392c4c5d38fa1ff6
  | 8, 3 => 0x66a00faf6633c4bb65c297b665bf9eef65a9e55465a3f96a6589e6d0657e3cb1655ad61765386bc5650d0185648b31c7640b0b216342d33f62e4a8246256236e6252acaa61c4ca0961ba2ea661aab76f619d587e61437d3a6123ef4760de9ed75ffebdc45fe8db155fdbcaf95f42f66a5e76f40d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd15ccd19515c2d31435c09abb45b104e755aec5f875abc8ed05ab1743c5a659f515a3189ca5a04d7e259ad0f6d595bcad858d9d41758afec955863acf856f6dacc56d70d6f56bc14ea5628883b54faa4b65464510053ad0ab153580fea53203740530624a652f4ce4052da947052d9dbb352d7e4e852c74340
  | 8, 4 => 0x7c493b477bf5a68f7b6994847b560a617b4f81ea7b34b1e67a915ed17a7d51517a55ec897a4a86af79fe75a0796de2c778ef5fed78bbf1df789c2ad6781bbe8877d5462577a9b5ef7761408c775fe21d76ce82737656ba3b7646b1b375ae762f757c98e975799391755088bc7546e97a74755ecb744b2fc67432ac4a73d65445739aba4d72ddcc4d72b23c17728000f8726fb1a87261ed7971d18b37712e11c7709f29e070253891701382ee700d6a296ffb47d66fe334a96fc23a426f3bee466e9f6f316def14606ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccea5ed6ccba2d86ba5f3e66aad1ab569f7689d6990f250698745fb686b79bd679d2e7c
  | 8, 5 => 0x924c0e449247594f92251e76913ca0a8913b183990bb5efa906cc8fd9052b6639016997d8fb8059a8f76f72b8f2bc7448e9eb3de8e158a828d7050208d2ca4e58d1ef3018cf9d90f8ca08ee28c2c63ac8bf8ef468b313f378ab1aaa88a59084f8a31c075898adeb088d988be887fc3178870e3ea8836d17687d44ae6873a781287229b29869920c38679d8ee863e8dca85618e7785096e7584a4eb0984554d61843c130383a2a3aa8379858d8335bccb8324efd282bdd06b82912c538245fc6c81825f16815e91d780761e00805cdfa18033a9f37f4e6f717f1aac2e7eb1fcf27e66cd0b7e5546467e439ce07e29b6107dbe67387caee35a7c6652a27c5cd0ed
  | 8, 6 => 0xa8836763a87d0737a7da70eca7b45779a787170ba7451c10a69ea38aa6132c8fa5979a20a54897d8a477a994a4219285a3a5a005a2dc573ea22ad984a1f93924a1227608a0580e3aa01ea3699fdffdca9f9d36f59f665d639e80c2f39e7fde839e57715f9ddc40279dbed3489d99e6009d7dd3be9d74f3089d4346a79c8471599b35b8879b2729919af4a6149a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd999d40fd99563c299953801d988a940b9856c76d9838f144980b978697a08bf09749932f973ed5bb973ed327971b78fa971576b396bfd52d95f6170294ba15be94a40e899422854893ef512a936e5d7d92e0a5cc92b76c1d925f47ca
  | 8, 7 => 0xc15b53dbc1162fb5c01f313fbffa6377bfa849dfbf604b5fbe9151c1bdadf2e6bdab94d2bd29a123bcfa3e40bceb6dddbca76cc7bc493651bba1d803bac7e909ba7e2584ba6412eaba1050b3b94a71c2b91526ddb873dd03b816bc4ab7f3667ab77b7096b7304f88b6e81122b6b87180b6ad522db521d7e2b4c678f3b3a73663b36f1e86b359fd8cb2fefee4b2eae545b2de2e72b270e6dfb1b9b89cb1835a13b12b8a76b0ba412eb02a5e0aafdf0f0daf1e1cf4ae5f719fae42d19aae13f666adeac070adb40031ad59fbe6ad0ecbffacd12ef0ac857047aba938e9ab8d39dcab8343f3ab5143c1aaf8f363aaab0016aaa5def9aa2928b5a9dcb0daa8f285a3
  | 8, 8 => 0xdacbd15ada67937eda3bba91da117184d980a4dad92f797bd909a4cbd8a058a1d76b586dd7575791d744e4e4d7202886d64c5e49d6324223d5a17579d5785759d56e1b5dd513ef94d4f48d21d4950c5cd46d5c29d33a43c5d303e22ad2ef3c3dd220727dd18f0176d157a9bfd134612bd0a04b2ccfd519a2cf7e006acf2a06eacee4c0d7ce88a557cdfdc547cd1d64afccaea0ebcbeb459bcb9ed109cb29cfb9caa8a944ca30b375ca0f6bfbc9a9074bc95ae30ec93813c2c89dcc01c88e04d1c8056c20c7ca2bc0c78ef939c74fc98cc6fce2b0c6d9260ec665ab70c5d12534c5bd75a7c4fea445c4c3a943c3c94e1ec397ce49c24a4dcbc2054b3fc188a4c0
  | 8, 9 => 0xf43ab31cf2d80fa1f2301733f1551f9cf0ca0198f0c1a738f0c136c1efd70c9eefced22eefa22a00ef8f5aa1ef463ff4eee682d4ee4e9137eda38237ed4cb68ceb9a0147eb96dffceb6e52dfeb693e5be98d012ee956365ee945017fe8d3dd55e8083267e7f270b6e7919837e715d5c7e6f73c5ce6c9add1e6b6c017e6666fb2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2699555e1b418c1e1424fc0e11b01c6e0d994a5e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df333469df3041e7deea97d0ded08536de1a2cf5dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db78bcafdb22e5a3
  | 8, 10 => 0xff42f187ff1600c5fea82cddfe2600bafe1aa226fdcbb131fcfd74c7fc481500fbd7cab9fba678c4fb8c9ad2fa46cffdfa3b72c5fa15893bf9305a69f88aecd1f7e6fda7f7705476f6ba45b7f65cc7a3f5fca222f5d284e5f589f083f50052a3f4e5aef1f4d26aa8f4abbd70f4985f28
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe2409462ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c45d8fa7b777c4cfb398956eac905a35aa83b7faa4f402a5904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000fff0fff0faf0faf00000000000000000fffffffff0f0f0f0ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffffafafafa0000000000000000
  | 0, 1 => 0xffff0000f0f00000ffff0000f0f00000ff00ff00fa00fa00f000f000f000f000ccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f00000000000000000ff00ff00fa00fa00ff00ff00aa00aa00ff00ff00fa00fa00ff00ff00fa00fa00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffffffff0000000000000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0c000c000c000c000f000f000f000f000f000f000f000f000fa00fa00fa00fa00fa00fa00fa00fa00fff0fff0fff0fff00000000000000000ffffc0c0ffffc0c0ffffc000ffffc000f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff000000000000000000
  | 0, 3 => 0xfff0fff0faf0faf0fff0fff0faf0faf0fafafafafafafafafafafafafafafafa0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fcc33cc33cc33cc33cc33cc33cc33cc33f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffccffccffccffcccccccccccccccccccacacacacacacacacacacacacacacaca0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 4 => 0xcccccccccccccccc0000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c00000000000000000ffffffffffffffffccccccccc0c0c0c0ccccccccc0c0c0c00ff00ff00ff00ff00ff00ff00ff00ff0ffffffffaaaaaaaaffffffffaaaaaaaafff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0ffc0fff0ffc0f0f0c0c0f0f0c0c0
  | 0, 5 => 0xffffccccffffcccc0000000000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00f000f000f000f000ff00ff0000ff00ffff00ff0000ff00ff000000000f0f0f0f00000000ffffffffff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 6 => 0x333333333333333333333333333333330fff0fff0fff0fff0fff0fff0fff0fffffffccccffffccccff00cc00ff00cc00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffffff0f0fffff0f0ffff0000ffff00000f0f0f0f0f0f0f0f0fff0fff0fff0fffff00ff00ff00ff00ff00cc00ff00cc00
  | 0, 7 => 0xffffff00ffffff00ffff0000ffff0000ffff0000fafa0000ffff0000fafa00000f0f0f0f0f0f0f0fffffffffffffffffffffff0000000000ffffff0000000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffffa00fa00ffffffff00000000fffffffffafafafafffffffffafafafa0000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0xfffff000fffff000fffff000fffff00000000000ffffffff00000000ffffffff000f000f000f000fffffffffffffffffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f0000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffccccffffccccffffccccffffcccc
  | 0, 9 => 0xfafafafafafafafa000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ff00ff00aa00aa00ff00ff00aa00aa0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 10 => 0xfffafffafafafafa0000000000000000ffccffccffccffcc0000000000000000fafafafafafafafafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaacccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffffff00000000fffffffff0f0f0f00000000000000000fafafafafafafafaaaaaaaaaaaaaaaaa
  | 0, 11 => 0xf0f0f0c0f0f0f0c0f0f0c0c0f0f0c0c0ffffffffff00ff00ffffffff00000000ff00cc00ff00cc00ff00cc00ff00cc00ffffffccffffffcc0000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0c0f0f0f0c0c0c0c0c0c0c0c0c0ccccccccc8c8c8c8ccccccccc8c8c8c8ff00ff00fa00fa00fa00fa00fa00fa00
  | 0, 12 => 0xff00ff00ff00ff00fa00fa00fa00fa00f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000f0f00000ffff000000000000f0f0f000f0f0f000f0f0f000f0f0f0000000000005050505fffffffffffffffffffffffffafafafaffffffffaaaaaaaaff00ff00ff00ff00c000c000c000c000fffafffafffafffa0000000000000000
  | 0, 13 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fff0fff0faf0faf0f0f0f0f0f0f0f0f0ffffff00ffffff00ffffff00ffffff00fffffffffafafafaffffffff00000000ffffffff000000000000000000000000c0c0c0c0c0c0c0c0c000c000c000c00005050505050505050505050505050505c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5
  | 0, 14 => 0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3acccccccc33333333cccccccc33333333f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f00000000000cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 0, 15 => 0xff00ffff00ff0000ff00ffff00ff0000ff00ff00ff00ff0fff0fff0fff0fffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffff0000000000000000fffffffffafafafafafafafafa00fa00fa00fa00fac8fac8fac8fac8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 1, 0 => 0xff00ff00fa00fa00ff00ff0000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffffafafafaf0f0f0f0f0f0f0f0ff00ff00ff00ff00f000f00000000000fffffffffa00fa00fffffffffa00fa00ff00ff0000000000ff00ff000000000000ff00ff05ff05ff00ff00ff05ff05fffff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 1 => 0xcccccccccccccccccccccccc00000000fafaeaeafafaeaeafafaeaeafafaeaeaffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff000000000000fafffafffafffafffafffafffafffaff
  | 1, 2 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffcccccccccccccccc00000000550055000000000055005500fafafafa00000000fafafafa00000000ff00ff00aa00aa00aa00aa00aa00aa00cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff00ffffffccffffffccffffccccffffcccc
  | 1, 3 => 0xfffffafaaaaaaaaafffffafaaaaaaaaaffffeeeeaaaaaaaaffffeeeeaaaaaaaaeeeeeeeeaaaaaaaa0000000000000000fffffffffafafafafafafafafafafafaffaaffaafaaafaaaffaaffaafaaafaaaffffffffaaffaaffffffffffaaffaaffc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0fafafafaaaaaaaaa0000000000000000
  | 1, 4 => 0xff00ff00ff00ff00ff00ff00000000000000333300003333000033330000333305ff05ff05ff05ff05ff05ff05ff05ffccccccccccccccccccccccccffffffff0000000055555555000000005555555500ff00ff55ff55ff00ff00ff55ff55ffffffffffff00ff00ffffffffff00ff00ffffffccffffffccffffffccffffffcc
  | 1, 5 => 0xfafafaaafafafaaafafafaaafafafaaafefefefefefefefefefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff00ff000000ff000000ffffcfcfffffcfcfffffcfcfffffcfcf0000000055555555ffffffffffffffffffff3333ffff3333ffff3333ffff3333fafafafafafafafafafafafa00000000
  | 1, 6 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffccffccffccffccffccffccffccffccfafafafaaaaaaaaafafafafaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000ffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fa00fa00fa00fa000000000000000000
  | 1, 7 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c050505050505050500000000000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffcc00000000ffffffcc00000000
  | 1, 8 => 0xf0f0f0f00000000ffffffff00000000babababababababababababababababa30303030303030303030303030303030cc00cc00cc00cc00cc00cc00cc00cc00fafafafaeaeaeaeafafafafaeaeaeaea00000000ffffffffffffffffffffffffffffffff00000000ffffcccc000000000505050505050505ffffffffffffffff
  | 1, 9 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaac0c0c0c0c0c0c0c0ccccccccccccccccfffffffff0f0f0f0f0f0f0f0f0f0f0f0cccccccc00000000cccccccc00000000fff0ccc0fff0ccc0fff0ccc0fff0ccc0ffffffff00000000ffffff0000000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
  | 1, 10 => 0xffffffffffffffffcc00cc00cc00cc0033333030333330303333303033333030cfcfcfcfcfcfcfcfccccccccccccccccfffafffafafafafafffafffafafafafaffffccccffffc0c0ffffccccffffc0c0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafafafafafafafafa
  | 1, 11 => 0x33333333333333333030303030303030ccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fafafafafafafafaffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaafffaaafaaafaaafaaa0000000000000000ea00ea00ea00ea00ea00ea00ea00ea0005050505555555550505050555555555
  | 1, 12 => 0xfafafafafafafafafafafafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0afffff000fffff000ffff0000ffff0000fffffffffafafafaaaaaaaaaaaaaaaaaffffff00ffff0000ffff0000ffff0000ffff0000ffffffffffff0000ffffffff000000000000000000ff00ff00ff00ff
  | 1, 13 => 0xffccffccccccccccccccccccccccccccffff0000ffff0f0fffff0000ffff0f0ffafafafafafafafafafa0000fafa0000faeafaeafaeafaeafaeafaeafaeafaeaffffffffeaeaeaeaffffffffeaeaeaeaffffffffffffffffffff0000ffff0000eaeaeaeaeaeaeaea000000000000000003030303030303030303030303030303
  | 1, 14 => 0xaaffaaffaaffaaff0000000000000000aaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaffffffffffffffffc0c0c0c0c0c0c0c0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffccc0ffffccc0ffffccc0ffffccc0aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 15 => 0xffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaafa00fa00aa00aa00fa00fa00aa00aa00ffffffffffffffff000f000f000f000ffffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa1515151515151515151515151515151500000000555555555555555555555555
  | 2, 0 => 0xfafafafafafaaaaafafafafafafaaaaa0500050005000500050005000500050000ff00ffffffffff00ff00ffffffffffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffc0ffc0ffc0ffc00000000000000000ffffff00aaaaaa00ffffff00aaaaaa00ffffffff0f0f0f0fffffffff0f0f0f0fffffffffffaaffaaffffffffffaaffaa
  | 2, 1 => 0xff00ff00aa00aa000000000000000000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffccccffffccccffffcccc00000000fafafafafafafafaeaeaeaeaeaeaeaeafff0fff0f0f0f0f0ff00ff000000000000000000000000003333333333333333faaafaaafaaafaaaaaaaaaaaaaaaaaaafafafafafafafafafafaaaaafafaaaaa
  | 2, 2 => 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f03030f0f03030f0f03030f0f03030f0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffff000f000f000f000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff00
  | 2, 3 => 0xfffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffff00000000ffff000000000000000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaafffffffffffffffff0f0f0f000000000ccccccccccccccccccffccffccffccffffff0000ffff0000ffff0000aaaa0000
  | 2, 4 => 0xffffccccffffccccffffcc00ffffcc00fffff0f0fffff0f0fffff0f0fffff0f0ffffffffaaaaaaaacccccccc8888888800ff00ff00ff00ff00ff00ffffffffffcccccccccccccccccccccccc88888888ffccffccffccffccffccccccffccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00
  | 2, 5 => 0xee00ee00aa00aa00ee00ee00aa00aa00ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc000000ffff0000f0f00000ffff0000f0f0fffafffaaaaaaaaafffafffaaaaaaaaa11111111555555551111111155555555ffffff00ffffff000000000000000000
  | 2, 6 => 0xccccccccccccccccc8c8c8c8c8c8c8c8ffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33ffffffffaaaaaaaaff00ff00aa00aa00fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f000000000fafafafa00000000fafafafa
  | 2, 7 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccff00ff00ff00ff00cc00cc000000000000330033003300333333333333333333ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc
  | 2, 8 => 0xffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd000000000f0f0f0f000000000f0f0f0fffccffccaa88aa88ffccffccaa88aa88f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fac8fac8fac8fac8fac8fac8fac8fac8
  | 2, 9 => 0xf0f0f0f0f0f0f0f000000000000000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffffffffffffccccffffffffffffccccfffffffffff0fff00000000000000000ffffccccffffccccf0f0c0c0f0f0c0c00f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaa
  | 2, 10 => 0xfafafafafafafafac8c8c8c8c8c8c8c8fa00fa00fa00fa00aa00aa00aa00aa00aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcf00000000555555550000000000000000fefefefeaaaaaaaafefefefeaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000
  | 2, 11 => 0xaaaaaaaafafafafaaaaaaaaafafafafafefefefefafafafafefefefefafafafaffffccccffffccccffffccccffff0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fafafafafaaafaaafafafafafaaafaaa00003030000030300000303000003030
  | 2, 12 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfffff0f000000000fffff0f000000000fcfcfcfcfcfcfcfc0000000000000000fafac8c8fafac8c8fafac8c8fafac8c800000000ffffff0000000000ffffff000000000000000000fff0fff0fff0fff0
  | 2, 13 => 0xfffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0000000ff000000ff0000ffff0000ffffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 14 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000fffffffffeeeeeeeeffffffffeeeeeeeecccccccc88888888cccccccc88888888ff00ff00ff00ff00ff00ff00ffffffffffff0000ffffccccffff0000ffffccccfafafafafa00fa00fafafafafa00fa00ffffffccffffffcccccccccccccccccc
  | 2, 15 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc000000ffffffffff000000ffffffffffccccc8c8ccccc8c8ccccc8c8ccccc8c8fff0fff0fff0fff0ff00ff00ff00ff0005550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00003f3f00003f3f00003f3f00003f3f
  | 3, 0 => 0xff00ff00ff00ff00ff0fff0fff0fff0f00550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000fafafa00fafafa00fafafa00fafafa0037373737373737373737373737373737ffffffff05050505ffffffff050505050f0f0f0f000000000f0f0f0f00000000fffffffff000f000ffffffff00000000
  | 3, 1 => 0xffffccccf0f0c0c0ffffccccf0f0c0c0ffffffffaaaaaaaaffffaaaaaaaaaaaa00000000050505050000000005050505aabbaabbaabbaabbaabbaabbaabbaabbfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 3, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500000000000000000f0f0f0f0f0f0f0f00ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffff00ff0000000000fffcfffcfffcfffc0000000000000000
  | 3, 3 => 0xffff3030ffff3030ffff3030ffff30303232323232323232323232323232323200000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffffffff000000ff0000ffff000000ff00000f0f0f0fffffffff0f0f0f0fffffffff
  | 3, 4 => 0xffffccccffffccccffffc0c0ffffc0c0f0f0f0f0ffffffff00000000fffffffffffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0c0c0c0c000000000aaaaaaaaaaaaaaaaafafafafafafafaffaaafaaaaaaaaaaafaaafaaaaaaaaaaa0000000000ff00ff0000000000ff00ffffffc8c8ffffc8c8ffffc8c8ffffc8c8
  | 3, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000333033303330333033303330333033300000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00cc
  | 3, 6 => 0xffffffffffffffff0f0f0f0f0f0f0f0f33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0c0c0c0c0ccccccccc0c0c0c0ccccccccfcccfcccfcccfccccccccccccccccccccccfcccfcccfcccfcccfcccfcccfcccf
  | 3, 7 => 0xf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ff00ff00ff00ff00ff00ff00aa00aa00ccccccccc0c0c0c0cccccccc00000000fafafafaaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 3, 8 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffffffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccffffffff00000000ff00ff000000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33ff
  | 3, 9 => 0xffffffffccccccccffffffff00000000ffff0000ffff0000ffffffffffffffffffffffffffff0000ffffffffffff000033333333000000003333333300000000ffffffffccccccccccccccccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff00ffffffffffff00000000000000000000
  | 3, 10 => 0xffffccccffffccccffff0000ffff0000f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f
  | 3, 11 => 0xffffffff00000000f0f0f0f000000000fcfcfcfcccccccccfcfcfcfcccccccccff00f000ff00f000ff00f000ff00f000ffffffffff00ff000000000000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000ffff
  | 3, 12 => 0x33333333333333330000000000000000fff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0f0fffff0f0fffff0f0fffff0f0f000000ff000000ff000000ff000000ffffff00ffffff00ffffff00ffffff00fffffff0f0ffff0000fffff0f0ffff0000
  | 3, 13 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaafffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffff00000000cccccccc00000000
  | 3, 14 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000
  | 3, 15 => 0xfffffafafffffafafffffafafffffafaffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00f000f000ff00ff00f000f000ffffccccffff0000ffffccccffff0000
  | 4, 0 => 0xffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0
  | 4, 1 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18030580d01540603c02004005018030540105140604c120441050180f0280102140600c0e0340c5018030080900140400c0b004085018030280902140400c02004075018030080101540400c02004005
  | 6, 0, 0 => 0x400c02098110218000940600c020780960000600c0206c24001800018030341108c08600022018030480d0418000180f0081e0040860000600c150840d02180600c0206c200440870000400c02004110218000180307c020040860000600c020781d0218000180306c1c0440860000603c0206c0d001800018030481a0441060000600c02064180218000180303417044106
  | 6, 0, 1 => 0x600c2c0443703180001803034110d81460000600c3506c11041800018030080d0600060000600c020d00d01d80001003008110cc086000060c8020241102180001803034110c41060000600c3006c110bd800010030082e0040860002d018030480d045800018030782c0340c6000030ac1b03411021800018130081204408600003008010442a021800018030a428044276
  | 6, 0, 2 => 0x600c120443704180010c0302842034086000030080d044410218000184000c2c0440c6000060fc12034110418000183e0081b0340060003d018030b00d0458000f03b0081b0440860000400c0202411021800018030281b034086000060580d044380518000880400c020040860000600c1e0480d0418000e8030081b034086000390180f008010218000180206c0d0e0006
  | 6, 0, 3 => 0x600c0206c19021800018030b0010440c60000400c0206c0d01d80600c0212c110200c70000600c4a06c1a0218000184000c12044106000030580d04446051800010030081e0040860000600c4906c0d04580000c021200d0440860000611c020241102180000c0206c0d1180060000600c0206c0d0158001140600c160341160000400c0206c0d0018000180305844044146
  | 6, 0, 4 => 0x600c5806c0d021800018030081b03457600025010030080104580001803008280445660000600c550480d041800018030080101c0c60000600c120041104180001803008540240860000600c1214c1104180014803008010445160000600c2c034500318000183f0081b0344f60000400c010444e0218000100302c1b0340860004d00c0206c0d045800018031300d044086
  | 6, 0, 5 => 0x60b00d0443803180010c0300842034006000060fc4a06c0d02180001803150160341460000600c1603411051800018030281b0dc0860000600c0d18411031800018030541b0346060000600c0217c11021800178031281b0340860000600c5d06c11171800018030081b0340060000600c0216c0d001800018030085a0440860000600c0a06c5902180000c0207809118086
  | 6, 0, 6 => 0x600c121a81104180001803008091a408600043018030280102180001812034110e01060000600c0206c680218000180319c1b0344f600025018030281b0358000183b00866044086000041940200411021800018031900d0441460000400c02004500218000180302c1b03408600006100030281b021800018030084b0440c600063018030081b0358001880400c02004086
  | 6, 0, 7 => 0x4008010443802180001803008730341160000600c7203411041800018030081b0447160000600c021c011021800018030281b004086000060fc1506c0d021800018030281b1bc0860000600c021b80d0218061b43b06c11020107000030b00d044460318000880600c16034146000040ec030081102180600c02128010200c70000400c2c034110318001b0030081b0346b6
  | 6, 0, 8 => 0x600c16044370518000180306c0d1380060000400c021e011021800018030081b1dc0860000600c0a06c24021800018030081b0dc006000060fc0217c110218000e40600c02024086000030081b1d81102180001803008750340760000600c020840d13d80001803078160341460000600c0206c590018000180f0281b034086000030480d044460418000180306c0d044746
  | 6, 0, 9 => 0x600c021f40d0318000184000c160441460000600c020240813d80000c0206c0d0447c60000600c7b06c0d0418000180a06c0d0e00860000600c0206c7a021800018030541b0341460000600c1b0a4110bd8000184000c0206c006010030080104408041c00018030280d0600860000600c2c034110318000183b008640440860000600c1f0580d021800018030080d044796
  | 6, 0, 10 => 0x600c0206c6f001800018030b0860440c60000600c022140d03180001803008091400860000600c1b0380d021800018032100d0440c60008300c8206c0d0218000180306c0d2040860000600c800540102180001803008150240860000600c12034110418000183e0281b0340860000600c1b0b00d13d80000c1b034111fc0860000600c0d0447e03180010c0600c02004006
  | 6, 0, 11 => 0x3c00c1506c0d02180001803058010441460000600c1e0244e02180000c0a06c0d1180860000600c0118411031800018030281b0340060000600c02078010518000180321c1b03408600022018030b00d031800018030081b004006
  | 7, 0, 0 => 0x600c91034110601070000306c010444e1180870000600c4a06c16034087000220180306c0d0a408700006240030081b044087000060fc1b034111380870000306c2c034111180870000600c1b23c11138087000220081b034381180870000600c022381b0240870008d230030081b044087000060081b22c0d0e00870000600c02228110dc0c7000522240206c0d0446b700025018030081b0346970000600c022201b034087
  | 7, 0, 1 => 0x600c80058110dc0870000600c020580d0441470000600c4a06c0d0201070009a018030081b0340870000600c02034990440870000600c0206c0d0209870000600c8a034111380c70000600c970081b0dc0870000600c0206c960445670000600c820541b0340870000600c0206c0d25408700022018030081b14c08700025018030080d0a01170003900c022501b0340870000600c0206c0d24c0870000600c0224811060087
  | 7, 0, 2 => 0x600c0206c0d28808700006008110dc180e0087000a100c8206c0104408700022018030281b034087000062441b034110e01070000600c9706c0d13808700006280031741b0440870004300c02108240440870000627c030081b03408700039018030081b164087000250180300875034117000062784000c0206c0870000600c0206c0d0209d70000600c022701b03408700043018030081b0340070000600c9b0081b034087
  | 7, 0, 3 => 0xaa018030081b03408700006034110604e0e008700022018030081b0980870000600c021500d060087000062a40306c111380870003d018030088a0341170000600c021281b0dc0870000600c022a01b034087000062240206c01044087000061000329c1b04408700022018030081b2980870000600c0206c0d2940870000600c0206ca40440870000001003008010440860000600c020341828c087000a1018031281b034087
  | 7, 0, 4 => 0x390180306c0d1380870000600c022bc1b0340870000600c022b81b1bc08700006008ad004110e008700006100030088a0440c7000061b4ac06c0d0440870000600c4a06c0d138087000220180f0081b0340870000600c800541b03408700043018030081e0040870000400c02004110200c70005200c021d40d0446b7000062ac030081b044087000060081b0343828c08700039018030081b0dc087000061003f0081b044087
  | 7, 0, 5 => 0x610003200160440870000600cb61281b03408700003008b506c0d1180870000600c0d0a4280440870000600c02034112d00870000600812034110e00870000600c0206c011a40870180300801044080400c8000061000325c0206c087000250180329c1b0341170000600c0206c6f1a4087000b30081b034111180870000300801044460200c70000600cb2034112c40870000600c0206c0d020b07000060085406c0d0e0087
  | 7, 0, 6 => 0x600cbe0081b0340870000600c022f4112f00870000600c0206c0d020bb70000600c02034112e80870000600c16034110400c70000600c022e40d04408700022018030081b0cc0870000600c020486a044087000030081b034460200770000600c020a0010440870002500c0206c01044467000b800c0206c0d044087000250183f0081b03411700025018030081b23c1170005200c020781b0346b70000600cb700801044087
  | 7, 0, 7 => 0x220180300834034087000c700c0206c0d0440870005200ca706c0d0446b70000600c0206cc63140870000600cb6310110600870000600c021d4010440870000600c0230c1b0340870000600c020781b034147000c2148030081b034117000061b40306c0d04414700040304030081b0440870004300842034110e0087000c0018030081b0340870000600c1b034bf1380870000600c020b80d060087000030081e03418118087
  | 7, 0, 8 => 0x60ec03008110600870000600cca0081b0440870000600c1e06c0d0a408700022018030081b0900870005200c0206c8f0446b7000060081b0b80d0e00870000600c3006c0d0440870000600c1b0580d044147000390184000c0206c087000250180320016034117000c900c0206c0d044087000020781b03438118087000030081b22c0d1180870000600c02320110dc08700006100030084a06c087000250180325c0206c0d7
  | 7, 0, 9 => 0x600c023401b034087000cf0940600c020341870000400c0203401044087000ce018030081b03408700006100030081e02408700025018020341106038700025018030081b3341170000600c021900104408700025018a900c0206c1170004301803004111380870000600c02330010440870008d00c0232c11060087000220f0030081b034087000062d81b310110e00870000600c02068110600870000600c020781b14c087
  | 7, 0, 10 => 0x61b4030541b0340870000600c0206c960442f70000600c1b14c11020107000250e40600c0206c0d700003008110dc181180870008d0081b32c110e00870000600c0206cd5044087000060081b068110e00870000600cd40081b0340870000600c0a0781b034087000032441b0341111810700025018030084a06c0d70000634c030081b044087000d201803008d10341170000600c1e19c1b0340870005200c0206c110dc6b7
  | 7, 0, 11 => 0x3034110604e118087000060fc0206c010440870000600c020781b0980870000600c0206c0d36008700022018030081b0240870003910c0600c020040870000600c0206c110dc1470000600c0221811060087000cf094060081b0343870000600c1b034d70441070000600c0206c370204f70000600c020781b2980870000600c0206c113580870000600ca706c010440870005200c1b034111386b7000220180306c37138087
  | 7, 0, 12 => 0x600c0206cde0440870000610003008dd0440870000600c02228010440c700000018030281b034086000dc0940600c0206c0d70000600c1b034111381470000206c110dc381180870000600c1b0344e0204f70000600c800580d0441470000600c021c80d0440870000600c0206cdb0dc087000060081b2f4110e00870000600c0206c0d020da70000600c0206cd90040870000400c0206c0d0440870000600c1f0081b034087
  | 7, 0, 13 => 0x600c0202416044087000a100c82034110600870000600c0206c0d38c0870000600c970081b0040870001b0341113838118087000030085406c0d118087000063880206c0d044087000403840206c111180870000600c800081e0040870000600c1506c0d020107000060081b218110e008700003008ad004111180870000600c1b034113801070000600c0206c1137c0870000603c020781b0340870000600c1b0a4110dc087
  | 7, 0, 14 => 0x600cb61741b0440870002510c0600c020041170000600c0239c1b0340870000600801044180e0087000030081b034110a80870000600c020541b0dc0870000600c020781b0cc08700052100030081b0446b70000622402034110600870000600c0206c0d3980870000600c02034183940870000600c80058010440870000600c1b0b00d0440870000600c1b14c11138087000063900206c0d044087000030081203411118087
  | 7, 0, 15 => 0x600c02044c50600870000600c1b0444e298087000060ecea0081b0440870000600c0206c01020e970000600c1506c0d138087000221008c00c0206c0870000600c0206cc60dc0870000600c022280d1400c70000600c02004113a00870000600c021281b0040870000600c0206c0d02000700006100030081b04414700006100030081b0204f7000220184000c1b1380870004000c0204418118087000a12081b034110e0087
  | 7, 1, 0 => 0x3c00c020781b0340870000600c023b41b034087000032d81b31011118087000061000306c29044087000250880600c0206c377000030081b0b80d1180870000600c020781b0900870000600c1b098111380870000600c0206c7d0340870000600c023b01b0340870000600c0206c500dc08700006100030081b36c087000eb018030081b0040870000603c0206c110dc08700039018030081b00408700039018030081b1bc087
  | 7, 1, 1 => 0x60081b034690e0087000063c4030081b0440870000600c1b0b80113808700025018030081b0344f70000600c1b034111f8087000250880600c1b0344e70000600c0206c0d3c00870000600c1603411020147000060081b044c50e00870002500c02034110604670000600c1b034501380870000600c0206cef04408700039018030281b034087000063b80206c0d0440870000603c1b03411138087000220183e0081b034087
  | 7, 1, 2 => 0x60080d0a0110e0087000250081b034110e04670003c00c1b034110201070000600c1e06c37138087000062cc0206c0d044087000f6018030081b03408700025018030081b034db70000600c0206cf50440870000600c1b31011020567000063d0030081b0340870000600c023cc010440c7000030081b068111180870183b00c0206c110201080000600c020781b3c808700022018030081b1100870003b00c0206c11118087
  | 7, 1, 3 => 0x600c0206c0d044fc70000600875034110e0087000fb00c0206c0d044087000030081b2f4111180870000600cfa0081b0340870000600c0206c013e40870000600c0206c0d3e008700025018030081b14c117000390180f0081b0340870000600c020781b0240870002201803008bd0600870000600c1b04433138087000cf094030081b03446700006100030081506c087000250180306c0d0a41170000600c1b0344e020f77
  | 7, 1, 4 => 0x22018030081b2582770000600c020840d0440c70002508806100030081b70003c00c0206c110dc0870000600c1b2100d04408700022010030081b034087000030081b2181111808700006100030081b1400870004314803008010440870000600c020782103408700100018031281b034087000ff0940600c0206c0d70000600c023f81b0340870000600c023f41b034087000a10f00306c0d044087000062403f0081b044087
  | 7, 1, 5 => 0x25018030081b4100d70000600ca703411060087018030081b004110210380000600c1b0b08604408700006408030081b0340870003c00c1b034111380870004300c022d44203408700101018030080104408700022018030081b03400700025018030081b044a670000600c210580d0440870000600c02004110400c700025018030081506c0d70000600c1b090111380870000600c022141b0340870000600c02098110200c7
  | 7, 1, 6 => 0x6100030781b138087000220180306c011380870000600c0206c6f0204f700025018030081b0345070000600c0241c1b034087000250180f0081b034117000220180306c2c0340870000300801044181180870000600c0206c0d418087000060fc02034110600870000600c0223c110600870000600c020b8010200c700025018030081b0981170005200c0206c010446b7000a100c1b034114140870000600c8806c0d138087
  | 7, 1, 7 => 0x600c020a0110202770000600c02044330200c70000600c0206c11428277000890081b034111180870000600c0206c92044087000430180f0080104408700025018030081b0b80170000600c021ec1b0340870000600c0206c0d42408700039018030081b0900870000600c024201b0340870000600c0206c010441470000629c1b034110e00870000600c1b004610440870009a0180306c0d1380870000600c0206c010204f7
  | 7, 1, 8 => 0x60088a034110e00c700006434030081b0440870000600c1b0a4010440870000600c910480d04410700025018030081e06c3770000600c80034110d80870000600c0206d0c0340870000206c01044381180870000600c970080d0600870000600c020b00d0440c70000600c1b02411138087000061b43b0081b0440870000600c0206c0136c087000060081b23c110e0087018030090b06c0d0440880000600c022381b034087
  | 7, 1, 9 => 0x30081b034691180870000600c02258280442770000600c0206d130dc087000cf018030081b0dc0870000625c0206c0d0e00870000600c1b4480d044107000062a403008110600870000600c0206c0d44408700025018030781b0344e7000030081b044c511808700025018030091006c0d70000600cb6008280440870000600c0206c0d0210f7000060f8020781b03408700025018030081b0443370000600d0e0081b034087
  | 7, 1, 10 => 0x600c024540d0440870000600c020480d0440870000400c021d40d04408700025018030081b0901170000600c1b035131380870000600c020541b004087000030080d0a011118087000cf0180306c0d138087000430183b00c020440870000600c020541b1bc0870000600c021280d0600870000600c02035140600870004300c021d40d0440870000620016034110e00870000600c020781b11008700006100e10081b044087
  | 7, 1, 11 => 0x30081b034114706b70186d3a80206c010440880000600c0206c0d46c087000060084a06c0d0e00870000600c024680d0440c70000300875034111180870000600c0206d1904408700022019180081b0340870000600c1b035171380870002201803008010200c7000250f0030081b0341170000600c0206d160440870000600c02078bd060087000d20940600c0200411700039018030080d0600870000600c0206c11074087
  | 7, 1, 12 => 0x600c0206c0d484087000250180306c110dc4e70000600c9106c1a0441070000400c021080d0440870000600c02034114800870000647c03008090440870000600c020781b258277000250184000c020781b70000600c02024110200c70000600c0206c0d478087000250880600c0206c0170000400c020781b0340870005200d1d0081b034117000390180206c0d0e00870000600c0206c011400870000603c0206c01044087
  | 7, 1, 13 => 0x4498030080d0440870000600c8005844044087000062a40206c112980870000600c1e06c6f1380870000600c1e06c2c0340870000600c0206c0d4940870000600c1b0341149008700022018030081b48c08700006100030081b44c0870000600d220081b044087000cf0184000c0206c0870000600c0239c7503408700025018030081b0241170006c018030081b0340870000600c020480d0441070000600c020781b034007
  | 7, 1, 14 => 0x600c0206c1a0440870000600c0206c114b40870000600d2c06c0d04408700006100320081b044087000060081b034114ac08700000018030081b0340060000600d2a0081b0340870000329c1b03411118087000b8100030081b0440870000600c0206c0d4a40870000600c1b0b00d0440c70000600c1b11011138087000063a80206c0d0452870000600c1e06c011380870000649c030081b0440870000600c022f401044087
  | 7, 1, 15 => 0x4301802004110e008700025018030081b03513700022018032441b0341070000400c0206c110dc0870000600c024cc1b0340870000600c024c8010440870000300801044464c4087000030081b034464c00870003f0081b034111180870000600c02034170440870000600cbd04418138087000030081b23c111180870000600c0206d2f034087000390183e0081b0340870000400c022280d0440c70000600c0206c0d0212e7
  | 7, 2, 0 => 0x600c1b25811138277000250184000c1b0444e700006100030c01b044087000064e0030081b0442f70000400c1b0341113808700000018030580d0441460000600c024480d0440c70000600c0206cbd0440870000600c020781b4dc0870005200c02034110606b70002201803008370600870003c00c0206c010440870013600c0206c0d0440870000600c024d40d0440870000600d3406c0d044087000030088a034111180c7
  | 7, 2, 1 => 0x600c02034db0600870005200c0206c0d44c6b70005200c0206c0d0445170000600c1b0b0110dc087000520081b034110e06b7000220180206c370e00870000600c0206c0d0445c70000600c0206c114ec0870000600c02034110601470000600c1b4e8114e40870000320016034111180870000600c02034180204f70002201803034181380870000600c8a0b00d0440c70000325c0206c0d1180870000600c1b36c37138087
  | 7, 2, 2 => 0x600c025040d044087000060081b034380204f70000603c0206c240440870000600c02078010200c70000600c025001b0340870000600c0d0a4110600870000600c0206c0d4fc087000220181b0344e0e00870000600c024f80d0440870000600c024f411060087000060ec030081b0b80870000600c1b0353c044087000020341106038118087000a900c0206c111180870002201803008ad0040870002d018032441b034117
  | 7, 2, 3 => 0x4100030081b0440870000600c0206c0d3940870000600c1b0480d04410700025018030081b11011700025018030081e06c0170003900c0206c0d118087000060081b034db0e008700039018030081b03400700025018030081e06c6f70000600c022b4090440870000600c0200411060087000030084a06c0d1180870002201803008120340870000600c1b034e6138087000060081b034110e01470000600c0214c11060087
  | 7, 2, 4 => 0x600c02044182980870000600c0206c0d518087000cf018030081b0040870000600c020540d0600870000600c0206d451a40870000300842034115100870002501803008bd044187000430880300842034087000220184000c02060087000060081b14c110e00870002501803008d006c0d70000600d430081b0340870000600c0206c0d01c0c70000606c0d0a4110e00870000600c025080d044087000253380600c0206c0d7
  | 7, 2, 5 => 0x600c02034500600870000600c02034110c40870000603c0203411060087000060081506c0d0e008700022018032d81b31008700025010030081b0341170000600c0206d4a044087000061000306c2c0440870000600c0206c113140870000600c02098110600870000600c024300d0a00870000600c0203411524087000061000306cdb1380870000600c0206c0144c0870000600c0206d480340870000651c0206c0d044087
  | 7, 2, 6 => 0x14c230030081b04408700083018030081b0340870004300c020041111808700022018030081b0680870000600c0206c37020077000220183b00c0206c0870000600c910781b0341070000600c010444e0200c70000600c0206c44044147000250180306c0d36c4e70000600c2c034110200c70000600c02034280440870000600c0206c0d0454b70000600c022d41b0dc0870000600c020b801060087000250880600c02034187
  | 7, 2, 7 => 0x600c1b0344e0200770000600c02004110214f7000250180306c010444e7000060081b0b8010e00870000600c02044330600870000600c020781b51408700045018030081b034117000250180306c2c0341170000600c021d40d04408700025088060081b0343870000600c1b310115380870000600d4d06c0d0440870000600cb506c0d1380870000600c02078370600870008d088030081b32c087000060081b034500e0087
  | 7, 2, 8 => 0x600c0206c0d02153700022018030081b2180870000600c022b41e004087000060fc9106c0d044107000060081b044330e00870003d01803008010440870000611c400081b0440870002200c0206c37118087000060081e06c370e00870000600c025481b0340870000600c02034115440870015000c0206c0d04408700022018030081b2f40870000600c1b0a4110202770000600c1e034181380870000600c020d41b044087
  | 7, 2, 9 => 0x600c02078120340870003c00c020341106008700062010030081b0340870000600c0206c0d55c087000030081b034111181470000600c0206c0d558087000030081b034460204f70000600c020041102051700006278030081b0340870002200c1b0344e118087000060781b0344e0e00870000600c02090110600870000600c1b22c0d1380870000600c0206c0d5540870000600c0206d540440870000600cb606c29044087
  | 7, 2, 10 => 0x22018030080106008700006574030081b0440870000306c0d0a4111180870015c018030081b034077000030081b0341156d5a700006100030081b020077000060081b090110e00870000600ca706c0d0440870000400c0206c01044087000030081b034db1180870000610003008b506c0870000600c025641b0340870000600c9106c110dc10700000018030081e0240860000600c1b258290442770000600c0206c11560087
  | 7, 2, 11 => 0x2501803008010440c700022018890081b0340870000600c1b004db1380870000600c12034110201070000600c110dc181380870000600d600081b0341170004300c02078420340870000600c0206cd90340870000600c02004114c4087000030081b0355f1180870000600c0206c0d4c0087000060fc0206c0d044087000030081b14c1111808700006100030081e060087000a1088032081b0340870000600c025781b034087
  | 7, 2, 12 => 0x606c110dc4e0e008700025018033e80206c0d700025018030081b0340770000600c021501b0dc0870000600c020281b03408700022100030081b1180870000600c1b0b00104408700006100030081b22c0870002501803008b506c0d700043590030080d044087000220180206c010e00870000600c02004110216370000600c020796206c0870000600c0206c3728c0870000600c0202411060087000030081b03411584087
  | 7, 2, 13 => 0x30081b098111180870000600c80150160340870000400c0206c0d1400870000600cad004111380870000600d6a06c0d0440870000600c02048110dc08700022018030081b3140870000600c0206c0d04569700025018030081e0341870000600c0206d68044087000030081b044a61180870000600c1b0344e28c087000030081506c0d1180870000600c1b0341159d6670016501803008010440870000600cb60781b310087
  | 7, 2, 14 => 0x600c0206d1b0dc087000c100c0206c0d044087000030081b03450118087000cf018030080d0600870008d00c020781b32c0870000f0081b034111180870000600c12034111380870000600c020781b06808700006100032441b0441070016e018035b41b0341170000600d6c0081b034087000060ec030081e06c087000041940206c0d044087000060081b034115ac087000062ac03008110600870000600c5406c0d138087
  | 7, 2, 15 => 0x63a8030081b0344f70000600c0206c0d020e970000600c020781b034607000030081b0b8011180870004300c02108110dc08700043018030281b0340870000600c0206c0d45008700022018030080d0a008700025088030081b0344670000600c025c41b03408700006100030088e06c08700025018020781b0343870000600c0206d7004408700025018030081b22c0d70016f018030081b0340870000600c0203513060087
  | 7, 3, 0 => 0x5e00c8206c0d0440870000600c0206c115e00870000600c1b5dc111380870000600c16034115d8087000060081b035130e008700175018030081b5d0087000030081e06c37118087000cf0180206c0d0e00870004300c42034111380870002201803008750340870000600d7306c0d0440870000610003044181380870000600c020781b2f4087000eb018030081b034087001720081b0341111808700039018030085b034087
  | 7, 3, 1 => 0x6100030085406c087000030781b0344e1180870002501803008110dc187000030081b034115f40870000600c020781b5f00870000600c1b068c40440870000600d7b06c0d044107000060fc0206c1a0440870000600c0206c0d5e80870000600c020781b2180870000600c0207809034087018030084a06c0d0200c8000030081b044331180870000600c0206c0d5e408700006100030081b28c0870000600c022281b0344f7
  | 7, 3, 2 => 0x600c020786f0600870000600c0206c010200770003910c030084203408700182018030081b0340870010100c020341160408700022178030081b0340870002501803034110604e700006224021d40d0440870000600c02034f30440c70018000c0206c0d0440870000600c022d41b0040870000610003008120440870000600c0206c0d2fc087000030081b5fc115f80870000600c1b0b80d138087000dc018030081b034087
  | 7, 3, 3 => 0x600c801900d0440870000600c026200d0440870000600c0206c0d3e40870000600d8706c0d044087000060ec0306c11138087000cf0940600c0206c377000a100c820781b0340870000600c02110110600870000600c0206c0d6180870000600c020780106008700025018030081b034a370000600d850081b034087000250180206c110dc387000030081b090111180870000600c026101b0340870000600c020781b60c087
  | 7, 3, 4 => 0x600c02228860440c70000600c023200d04408700043018030080104408700052018030081b03407700006224020781b0340870000600c023740d044087000250181b0341113838700025018030085406c0d700022018030081b164087000431000300842044087000220180329c1b0340870008d00c1b32c111380870000600c0206c0d1ac4f70000600c1b068111380870000600d8a034116240870002501803008ad004117
  | 7, 3, 5 => 0x600c1b2f4111380870000600c0206c0d634087000040180300801044087000030080d264111180870004000c020781b1180870002200c0206c01118087000060081b110110e0087000060081e06c010e0087000250180300812034117000220183f0081b03408700022018030081b23c087000060081e06c6f0e00870000600c02354110600870000600c0206c0d630087000cf0940600c1b0344e70000600c0262c0d044087
  | 7, 3, 6 => 0x600d9106c0d0441070000600c1b218111380870000600c0225811060277000250184000c02044187000030081b0241111808700006224a706c0d04408700006008bd044180e00870000600c020781b3140870000400c02034110600870000600c0206c0d0459070000663c030081b0440870000306c110dc4e11808700022018030088a0340c700006638030081b03408700006100030081b0b80870000600c02004500200c7
  | 7, 3, 7 => 0x600c026501b0340870000600c020780d0a00870002500c020781b0344670000600c1b03461044087000a100c8206c110dc0870000600c0d36c181380870000600c020341164c0c70002201803200160340870004301803008260440870000600c9106c01044107000062240206c8f0440870000600c9106c5304410700000018030b00d0440c60002510c0300842034117018030081b024110201080000600c1b03411648087
  | 7, 3, 8 => 0x600c0104418138087000062240206c110dc08700025018032d81b3101170000600c2c03411060087000cf09406100030081b70002201802034180e008700022018a900c0206c0870000600c021d4780440870000600c0206c11658087000a100c972081b034087000060081b258110e027700022230030081b03408700025018030081b0b80d70000600c0206c0d0441470000600d9506c0d044087000040081b034110e0087
  | 7, 3, 9 => 0x600c0206c0128c087000030081b03513118087000cf00c0206c0d118087000030081b32c116740870019c018030081b66c1170000600c1b034290440870000606c0d36c4e0e0087000030099a034114c40870000600c020787503408700062018030081b0340870000600c0206d3d044087000066641b034111380870004300c0203411660087000060ec03008110200c700043018030082e0040870000600c0206c0d65c087
  | 7, 3, 10 => 0x600d7b0580d044087000ff018030081b0340870000606c010444e0e00870000600c02198010440870004301803008110cc08700025234030081b32c1170000600c021501b00408700025018030081b06811700006680030081e06c087000f40f0030081b0340870000606c2c034110e00870000667c030081b044087000250183b00c0206c1170000600c020781b678087000062241b034111380870000600c0206c0d57c087
  | 7, 3, 11 => 0x25018030081b2f41170000600c1b044c51380870000600c02218110200c700022590030081b0340870000600c0206c371a40870000600ca71d40d0440870000600c02048010440870000600c02035a40440870000600c0206c0d0404f70000600c0206c0d68c0870000600c021541b0340870000600c02048530440870004000c1b0444e1180870000600c026881b034087000032081b0341168408700006100030081b0445c7
  | 7, 3, 12 => 0x600c0206c0d3180870004300c021080104408700025018030081b218117000a1100032081b044087000060081b034116a80870000600c1b034691380870000600c0206c4b0440870000600c1b034116a40870000600c1b6a0111380870000669c030081b0440870000600c020a0110dc0870002500c0206c110dc4670000600c0215412034087000030081b034116980870000600c021d48f0440870000600da50541b034087
  | 7, 3, 13 => 0x30081b11011118087000030081e06c01118087000060fc020781b034087000030081e06c6f1180870000600c020781b23c0870000600c026bc0d0440870000600dae06c0d044087000061000300942044087001ad00c1b034116b00870000600c021d4110dc0870000600c0d0a0111380870002500c1b034111384670000600c0206c116ac0870000600c020781b16408700000018030480d0441060000600ca70781b034087
  | 7, 3, 14 => 0x600ca706c8f0440870000600801044380200c7000030081b6c8111180870000600c0206db10440870000600c0206c0d020f7700025284032081b03411700003008bd044181180870000600c02034180200770002501803008010441870000600c0200411510087000430880600c020040870000600c022d40d0600870000600c020788a0340c70000600c75034111380870000600c0206db00440870186d00c1b00411020108
  | 7, 3, 15 => 0x250180206c010443870000600c1b035551380870000600c0206c0d6e00870000600c02034116dd4f700022148030081b0346b70000600c0206c116d80870004303c021080d044087000036d41b034116d008700006008b506c0d0e00870000600c800781603408700006100030081b1a408700025018890081b0341170004301803008090440870000600c024401b0340870000600c026cc0d0440870000600c1b06829044087
  | 7, 4, 0 => 0x30081b378111180870002200c0203418118087000060081e034180e008700022018036f01b0340870000600c0222c0d0600870000600ca706c110dc087000062a4030081e06c087000cf0940600c0206c017010030081b03411020108000030081b2581111827700006100030082804408700025100030081b0444670000400c0206dbb0440870000600c0206c0d6e8087000060081b034380200770000600c026e41b0344f7
  | 7, 4, 1 => 0x600c1b034117040870000600c1b03411700087000d20180300801044087000061000300875044087000061b4031281b0340870000306c0d36c4e118087000060fc0206c110dc08700022018030081b03414700025018030081b044c570000600c0206dbf044087001be6f4030081b034117
  | 8, 0, 0 => 0x600c027081b03411022000018030081b0480d044088000000180306c110dc4e021c002340600c020781b0340880000600c0206c660341102200000006100030081e06c087000000880600c0206c01021c0001803008ad06c01044088000a100c0206c0d04446022000018030081b034112980880000600c0206d7f03411022000018030081b0341156c088000030081b034c40444602200008806100030081b0340880000600c1b034110604e0220000003c00c0206c0d044087
  | 8, 0, 1 => 0x32d80206c0d044460220000940600c0206c01044088000000940600c020781b035c00018030081e06c0d0dc0880004300c0206c4203411022000018030081b035c504408800006100030081b04418022000018037100206c0d044088000030081b034111180809e00014806100030081b044088018030088206c0d0440803240000c0206c0d0444e1180880000600c0270c1b034110220000000600c0206c090440870000600c0206c0d045ac0220000880600c0206c0d5d0088
  | 8, 0, 2 => 0x25018030081b03411062000018030081b034110205680008d018030081b04437022000018030081b03411510088000430880600c0206c0d02200000c0206c4203411118088000251480600c0206c0d0460000000600c0206c0d44c0870000033c0600c0206c0d021c00018030080d044180200c800006280030081b0341102200001803009c706c0d0440880019c018030081b03411022000284030088206c0d0440880000600c0206c0d045c60220000183b00c0206c01044088
  | 8, 0, 3 => 0x101018030080d04418022000018032441b034110201080000600c0206c0d0457602200000025018030081b04437700022018030081b034cb022000018036280206c0d0440880000600c0206dca03411022000018037240206c0d04408800022018030081b03446022000498030081b034111180880000600c022c81b034110220002340600c1b03411138088000000184000c1b0444e021c000180206c0d044380200c80000600c0206c0d0440872200001803244020781b034088
  | 8, 0, 4 => 0x600c910081b044370220007340600c02034110600880000600c0206c0d045670220000000600c0206c4404408700000018030081e06c01021c00018030081b0240d04408800000018030081e06c6f021c00018030081b03411730088000d2018030081b03411022000000250180306c0d0444e70000600c1b034110dc4e022000018030081b72c0d0440880000600c025b41b03411022000018030081b0341160408800006100030081e06c0d0220000880600c0206c0d004088
  | 8, 0, 5 => 0x22018ea00c0206c0d0220000000400c0206c0d044087001ce0940600c0206c0d046000018030081b034116740880000600c0206c010441802200001803694020781b0340880000600c9106c0d0444e0220001480600c0206c0104408800022018030088206c0d0220000000600c022f41106008700022018030081b16c0d0220000184700c0206c0d0440880000600c0206c0d3cc11022000094066f4030081b0341180008d0184000c0206c110220000880600c0206c0d020078
  | 8, 0, 6 => 0x1750880600c0206c0d0220000000600c1b034db138087000061000306c0d0444e0220000880600c022281b0340880000600c0229c1b0341102200073c0600c0206c0d0440880000600c021501b0580d02200000022018030080d060087000252340600c0206c0d04600001803008ad03411060088001be018030081b034110220000000600c0206c960442770000009406100030081b045c00018030088a06c8604408800006100030081b0443702200001803008b506c42034088
  | 8, 0, 7 => 0x25018030080d04418022000018030081b03411740088018030081b0341102010032400018030081b0341164c088000030081b03411118080320000940600c0206c0d04437800025018030081b3440d0460000000600c1b0041113808700006100032440206c110220000000600c1b0b00d04408700043018030084203411022000000220180206c0d0e008700022018032000206c0d022000018022b41b034110e008800043018030081e06c0d022000010030081b034110200c8
  | 8, 0, 8 => 0x600c0206c0d0440859a000094060081b034110e00880000600c0206dd203411022000018030081e06c0d0040880000600c8000816034110220000880600c0206c0d0206b800022018030081b034a3022000018030081b034116240880000600c020781b0346f022000019d100c0206c0d044088000430192600c0203411022000018030081b034110202f80000600c020781b034cb022000018030081b034280440880000600cb70081b03411022000018030081e06c0d118088
  | 8, 0, 9 => 0x600c0206c640341102200010c0600c1b034111380880000600c023301b034110220002340600c0206c010440880000600c0206c0d0440875a0007540600c0206c0d0440880008d018030081b32c1102200010c0600c0206c110dc0880000600c0206c0d0451c02200001803008bd03411060088001d4018030081b03411022000018030081b74c0d044088000cf0940600c0206c0d022000018035ec0206c0d04408800025018032440206c0d046000018030081b1d40d044088
  | 8, 0, 10 => 0x18030081b0340801dc0000025018030081b004117000063a8030081e06c0d0220000180306c0d0444e1180880000600dd90081b034110220000000600c022d41b034087001cd00c0206c0d044460220005b80600c0206c0d0440880000600c0206c1a044080420000000600c02004110200c70000600c0206c110dc46022000018030081b03411760088000250184000c0206c0d046000018030080d044182f00880000675c030081b0341102200001803008820781b034088
  | 8, 0, 11 => 0x600c910081b14c110220002840600c8206c0d044088000430184000c0206c11022000018030099106c0d04408800022018030081b2580d022000018030088a06c0d0440c800022018030081b0580d02200076c0600c0206c0d0440880000600c020788a06c0d0220000180306c0d00411138088001da018030081b034110220000e443018030081b03408800000018030081e03418021c00018032081b03411020108000220186d00c0206c0d0220000180306c0d32c11138088
  | 8, 0, 12 => 0x6100030081b04446022000018032001b0580d04408800022018030081b034c4022000018030081b03411021dc80000600c970088206c0d022000018030088206c110dc08800022018030081b03408042000018032440206c0104408800000088030081b03446021c00000060081e06c0d0e00870000600c800081e06c0d0220001480600c0203411060088000061b4032001b034110220000180306d3a0341113808800000018030081b22c0d021c0000c022b41b03411118088
  | 8, 0, 13 => 0x2500c0206c0d04446022000018030081b034114280880000600c1b03411139ac0220000184000c0206c010440880000001803008110dc18021c0009443018030081b0341180000600c020781b034081ae0000180206c0d044180e00880000600c027741b034110220000000600c9106c0d044107000063a8030081b044370220000184000c0206ccb04408800006100030085d06c1102200028422018030081b0340880000600c8206c0d0444e022000148060081b034110e0088
  | 8, 0, 14 => 0x18030081b034a3021c00000060081b044370e008700022018030081b0340809e000018032000206c110dc0880000600c0206ddf034110220000940600c0206c0d0444680000600c0203401044080320005300600c0206c0d044088000c2018030081b034110220000000600c0d0441813808700022018030081b0344e02200001803009de06c0d0440880000600c022281b04437022000018ea00c1b034111380880002d018030081b03411022000018030081b034113a0088
  | 8, 0, 15 => 0x600c0206c0d045e202200000c0206c0d044460215a800022018032d80206c0d0220000184000c022081b0440880000600c0206c0d0a4110220000000606c0d0444e0e00870000600c8006c0d0444e022000019e100c0206c0d04408800000018030085406c0d021c0001803008960342804408800025018030081b03401046000019e000c0206c0d0440880000001803008ad00411021c000184000c0206c1129808800025018030081b034cb046000018032281b03411138088
  | 8, 1, 0 => 0x25018030088206c0d0460007900600c0206c010440880008d018030080d044180220001780600c0206c0d0440880000010c030084203411021c000180306c0d0444e0206b80000600cb206c0d0444e0220000000610003008110600870000600c0206c0d0454e0220000186d00c020781b0340880000647c030081b034110220000880600c0206c420340880000600c0206c110dc081ae000018030080d044180214f80000678c030080d044180220000000600c020480d044087
  | 8, 1, 1 => 0x8d0180206c0d04438022000018030081e06c0d020108000061b40306c0d04408042000018a0100030081b04408800006100032000206c110220000000600c0206c2e0340870000000c020781b03446021c0010c5200c0206c0d0440880000600c0206c110ddcc02200008806498030081b03408800043018030081b00411022000018030081e06c960340880000600de60081b03411022000018030081b7940d0440880000600c020781b0580d0220000184000c022281b044088
  | 8, 1, 2 => 0xa1018030081e06c0d022000284061b40306c0d0440880005200c0206c0d044460220000180306c0d045671380880000600c1b0580d04408042000018030081b034110212880000600c0206c010444602200000025018030080d04418700101018030081b03411022000018030080d044370600880000600c020781b034c4022000018030081b03411021e780000600c0206c0d044100320000000600cb606cc40440870000600c022280d04408032000094063a8030081b034118
  | 8, 1, 3 => 0x60fc0206c0d04408042000018037a80206c0d04408800000094060081b034110e1c0001803009e906c0d04408800025018032000206c0d0460000180206c0d044370e00880019c0940600c0206c0d0460000008d00c0206ccb04408700006100030081b044081ae0000186d00c0206c110dc08800000018030081b06811021c0000c0206c0d04418118088000000183b00c0206c11021c00018030081b035e804408800025018030081b0359b0460000940600c022281b034118
  | 8, 1, 4 => 0x600c0206c110dc080420007b022018030081b0340880000000c0206c110dc46021c000188c00c0206c0d0440880000600c020781b0340809e00000db50081b0341111808800000018030081b2f411021c00018030081b258110dc0880000600c0206c1604437022000018030081e06c0d1380880000600c027ac1b034110220000186d00c1b034111380880000600c910080d04418022000000cf0940600c0206c0d7000430180f0081b034110220000180306c0d31011020108
  | 8, 1, 5 => 0x600c026e41e06c0d0220000193800c0206c0d044088000a1018030081b044370220000184000c02034110600880000600c1b0341113808042000018030081b034112c40880000600ded0081b034110220000000306c0d0444e1180870000600cb60081e06c0d022000018030088206c01044088000062440206c0d044380220000940600c0206c0d0446b800006100030081b024110220000000600c0206c860440870000600c1b2580d0444e0220000180306c1603411138088
  | 8, 1, 6 => 0x600c022281b00411022000018030081b0443713808800006590030081b034110220000880600c0206c0d0200c800043018030081b09011022000000a100c8206c0d04408700000018030080104418021c002840600c1b03411138088000d20940600c0206c0d046000018032000206c0d044148000063a8030081b004110220000940600c025b41b0341180000600c020781b1080d0220007bc0600c0206c0d0440880000600c1b034c40444e022000018037b80206c0d044088
  | 8, 1, 7 => 0x8d00c0206c0d044460220000184000c0206c110201080000600c1b034111380859a0000183f00c0206c0d04408800000100030081b04446021c007c40600c0206c0d044088000000180206c0104438021c00018032000206c010440880000600c0206c0d045a1022000018030081e06c0d1a408800006100030081b258110220000184000c0206c1604408800006498030081e06c0d022000148063a8030081b0341180000600c027c01b0341102200001803008ae0781b034088
  | 8, 1, 8 => 0x22018030084a06c0d0220000000600c0206c0d1a4087001be0940600c0206c0d04600028406100030081b044088001f2018030081b03411022000018030081b108110dc0880000600cb606c0d0444e0220006b40600c0206c0d04408800006100030081b310110220000000600c0206c113140870000600c020580d04408032000094061b4030081b0341180000600c0206c1a03411022000018032d80206c110dc0880000600c1b034111380809e0000183b00c0206c0d044088
  | 8, 1, 9 => 0x6100030081b044080be0000940600c0206c0d0441080000600c1b1080d0444e02200001803009f406c0d04408800043018030080d044180220000000600c020342804408700000094030081b03411119c00018037cc0206c0d044088000030081b034110dc460220000e422018030081b0340880000600c0206c0d0440856a000148030081b034110206b80000600c0206cbd034110220000940600c0206c960341180000600c0206c01044081ae0000940600c0206c16034118
  | 8, 1, 10 => 0x64980306c0d0444e022000018030080d04418118088000252840600c0206c0d04600010c060081b034110e008800006100030081b0440809e000018030081b7d40d044088001cd0880600c0206c0d022000018030081b0341102014800000018030087503411021c00018030081b4c80d04408800006100030081b0444e0220000940600c0206c0d310118000030081b03411119310220001480600c0206c0d0446b800006498030081b0443702200040022018030081b034088
  | 8, 1, 11 => 0x2201803008ad06c0d0220000940600c0206c0d04427800006100030081b108110220000180206c0d32c110e00880000600c02034116dc1802200000c026681b0341111808800025018030081b0341113a0000180206c0d044381180880000600c0206c0d35c11022000018030081b034117dc0880000600c0206cf300411022000018030080d0041106008800006100032d80206c11022000019f600c0206c0d044088000032440206c0d04446022000018030080d32c11060088
  | 8, 1, 12 => 0x600c020841b034110220000180300882034110600880000600c0206c9600411022000018030081b058010440880000600c021080d044080320000940600cb60081b0341180000600c0206c0d044e00220000000600ca706c0d0440870000600c027e41b03411022000019f800c0206c0d0440880000600c1b2580d0a411022000100030081b034111180880000600c020781b0340803200057022018030081b034088000060081b03401044380220000186d00c0206c01044088
  | 8, 1, 13 => 0x60088206c0d0443802200001803008ac06c0d04408800006498030080d04408032000018ea00c0203411060088000250880600c0206c0d022000018036d40206c0d0440880016e0940600c0206c0d046000018034740206c0d04408800000018030088a03411031c000940600c0206c420341180000600c0206c0104408042000018030081e2501b0340880000000c0206c0104446021c00000060fc0206c0d04408700000018030081b23c11021c00018030081b03411314088
  | 8, 1, 14 => 0x18020341106038021c0001803200020341106008800000018a900c0206c11021c00018030081b044370200c8000067840306c0d0444e022000018030081b0341166008800039018030081e06c0d022000019fb00c0206c0d0440880000600c0206c0d36c4e022000018030088a03411060088000250192600c0206c0d0460000000600c800580d0440870000600dfa0081b034110220002840600c0206c01044088000000180325c0206c0d021c00384030081b03411118088
  | 8, 1, 15 => 0x14c0184000c0206c11022000018030081b034110214f8000062000206c0d04438022000019e300c0206c0d044088000000e40600c0206c0d021c00018032d80206ccb0440880004300c0206c0d04446022000019fd00c0206c0d04408800000018030084a06c0d021c000180306c0d0444e0200c8001cd018030081e06c0d022000018022281b034110e0088000066f4030081b03411022000018030081b03411021fc80000600c0206c010444e022000018030081b0b00d044088
  | 8, 2, 0 => 0x60081b034110e0081ae000018030081b2f4110600880000600c0203411061810220000183c00c0206c0d0440880000600c022b41e06c0d0220001b43c00c0206c0d044088000030081b034cb044460220000f40600c0206c0d0440880000600c0206c4200411022000018030081b04437021e78001fe018030081b03411022000018036280203411060088000030081b03411119b4022000018030080d044180206b8001ce018030081b03411022000018032d80206c01044088
  | 8, 2, 1 => 0x30081b5fc0d04446022000018030081b03411414088000030081b0341156c4602200008852018030081b0340880000600c0206cd1034110220000192600c0206c01044088001cd018030081b044370220000191f100030081b0440880000600e000081b03411022000019ff00c020781b03408800006100030081b04408032000018030081b035130206b80000600c0206d1a03411022000018030081b034110205180000600dd90081b0041102200000c0206c0d00411118088
  | 8, 2, 2 => 0x30081b034111197e0220000192600c0206c2604408800052018890081b03411022000018030081b034110216380000600c028081b03411022000018030081e06c0d0204f8000061b4030080d044180220000940600c0206c0d0440c8000030088206c0d04446022000018032000206c4404408800025018030081e06c0d02200001a0100c0206c0d0440880000600c0206c0d04531022000000430180300801044087001cd0180306c0d0444e0220000880600c0206c0d060088
  | 8, 2, 3 => 0x18030081b0340813dc00018030099a06c0d0440880000600c020341106008042000000220180306c0d1380870000600cad06c0d0444e022000000030080d044181180870000600c9100812034110220000180306c0d0444e2c40880000600c022580d044180220003a8030081b0341111808800165018030081b0341102200001803008160341106008800000148030081b034111adc0000022018030081b0dc0870000600c022b41b04437022000018030081b034110d8088
  | 8, 2, 4 => 0x60081b034110e0080420000000600c1b034290440870000600c0206c0d04408812000018032281b0b00d044088000a1018030080d044180220000180380c0206c0d044088000000081b034110e046021c0000c800081b0341111808800000018030081b034db021c00018030081b4480d044088000060081b2580d044380220000180206c16034110e00880000600c02034c40441802200000c022281b0341111808800000018030081b03411051c000180306c0d0444e4e4088
  | 8, 2, 5 => 0x600c02034110604e022000018030081b03411022088000257340600c0206c0d0460001480600c021d40d044088000a10180206c0d04438022000018030080d044186240880000600c0206c0d0440881e0000940600c1b034111380880000600c028181b034110220000180206c0d310110e00880000600c028141b03411022000018030081e0541b03408800000018030081b14c11021c0001840230030081b0440880000600c910081b034110420000940600c0206c110dc088
  | 8, 2, 6 => 0x600cb60080d044180220001480600c020781b034088000060081b03411138380220000000600c0206c26044087001ad0180306c0d0444e0220000000600c0206c1129808700043018030080d004110220000000600c020541b0340870008d0880600c0206c0d022000018030081b004110200c80000600c02034110600809e00001938100030081b0440880000008806100030081b021c00018e100c0206c0d044088000030081b03411118081ae0000184000c022b41b044088
  | 8, 2, 7 => 0x4018030081b034110220008240600c0206c0d044088000520180329c1b03411022000018b60081b034110e00880000600c0206c960440809e0000000600c0206c2e004087000250184000c0206c11022000000250880600c0206c0d70000600c021080d044180220000880600c0206c0d0dc088001e4018030081b034110220000940600c022b41b03411800000018030081b03450021c000186d3a80206c0d0440880000600c020781b034180220000180206c0d04438020278
  | 8, 2, 8 => 0x52018030081b04437022000018032d80206cc40440880000600c021741b034110220000000600c1e06c0d13808700022018032440206c0d0220001b4030081b034111180880000600c0206c0d045b40220000000600c0206c110cc08700006498030080d0441802200001a0a00c0206c0d044088000060081b1080d04438022000018030081b044377dc08800052018030081b23c11022000018032d80206c9604408800000018030081e06c37021c00018030081b034500200c8
  | 8, 2, 9 => 0x600c0206d3a03411022000018030081b034116dc088000030081b03411118080420000000600c0206c24044087000520180306c0d0444e022000018030081b044373140880020b018030081b03411022000018030081b04437060088000030081b2580d044460220000183200c0206c0d044088000030081b0580d044460220007340600c0206c01044088
  | 9, 0, 0 => 0x18030081b03411020278018030081b034111380882840600c0206c0d044088018030081b034c4044088018030081b03411020108000030081b03411118087018030081b2580d044088018030081b0580d0440880186d00c0206c0d044088018030081b034110206b8000060081b034110e0087018032000206c0d044088018030088a06c0d0440880000600c0203411060087018ea00c0206c0d044088018030088206c0d044088
  | 9, 0, 1 => 0x18030081b034110dc0882340600c0206c0d04408800006100030081b0440870000600c1b034111380870000600c0206c110dc087018030081b034110600881480600c0206c0d0440880000600c020781b0340870940600c0206c0d04408800022018030081b03408701803008ad06c0d0440887340600c0206c0d044088018030081b034110200c80192600c0206c0d044088018030081b1080d044088018032d80206c0d044088
  | 9, 0, 2 => 0x18030081b03401044088018030081b034cb044088018030081b0341111808810c0600c0206c0d0440880000600c0206c010440870184000c0206c0d044088018032440206c0d04408800025018030081b034117
  | 10, 0, 0 => 0x600c0206c0d044087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff039c038d0000000000000000ffff00000000fffffff000000000fc00000003f00000000000000000ffff000003f0fffffff0000000000000ffff00000000000ffffffc000000fc00fc00ffff000fffc003fc0000000000000000fc0f003c03c3ffff039c03fd0000000000000000
  | 0, 1 => 0xff03fc000000000000000fc00000ff00003f003f0e3e0e00e03f0fccf0e3c33cbfc00000003f00000000000000000000000000000ffff000ccd80032c000000000000ffff000ffd8003fc0000000000000000fc0ff03fc3c3ffffffffffff0000000000000000
  | 0, 2 => 0xfc00000003f00000000f000003c0000000000000fc00000ff00003f0000000000000ff8c000ffd8003fcfc00fc00fff000000000000000000000ffff00000000000fffffffc0fc00000003f0fc00000ff00003f0e38c039c038de38ce2accdb32b2e0000fc00fc000000000000000000
  | 0, 3 => 0xfc00000003f0ffffff0ffdbfc3ffff8c039c03fdff8cffaffdbfebffffffffffffffffff03f00fc03c3cfc0fe01fe3f103f0033f0e03cfc8fc00000003f0fc00ff0ff03fc3f303f0ffe0fc0e03f0fccf0e3c33cb038c039c000d038cfcaf0dbc2bcf03fffffffc0f03ff00f00fc03c0c
  | 0, 4 => 0x3f0e3e0e00e00000000000000000000e3e000000000fc0f0e3c33c3000000000000ffffffffffffffff03f00000000003f0fccf003c03c3fc00fc00fff003ffff000fffc00fffff039c038dfffffffccdb32b2efc00fc00fff0fc00ff0ff03fc3f30000fc00fc000000fc0ff03fc3c3
  | 0, 5 => 0x3f0ffffe00e0000000000000000e38c039c038de38cfeafcdbf2befffff03ff03ffffffffffffffffff0000fc00fc00fc00000ff00003f0000003ff03ffffff0000003ffc030000fffffc0f0000000fffffffff0000fc00fc0003f0000f0e0003c8fc00000003f00000fc0f003c03c3
  | 0, 6 => 0xfc0f1c1f1ff1fc0f0330f1c3cc34ffffffffffff03fffff00ffffc0f03f0ffffe00e03f0000fffc003c8fc00000003f0fc00ff0cc0330322ffffffffffffffff03f0ffc3fc3cfc00ffff03f00000000ffffffc0003fffffffc0f03fffff00ffffc0f0000fc00fc0003f0000fffc003c8
  | 0, 7 => 0xfffffc000000000ffffffc000000039c00000000000ffdbfe80003fffffffc0fffffffffffffffff000000000000ffff0000000000000000ffff00000000fc0fffffffc3ffff00000000fffffff000000000ffff039c03fdfffffffffdbfebffffff0000fffffffffff0000003ff
  | 0, 8 => 0xffff0000fc00000ffffffff00000ffffffff0000000fffffffff03ff03ff000fffffffffffffffff0000e000e00003f0fc0f0e3c03cbffff000003f0fffffffff03fc3f3fc0000000000fc00ff000000000003ff000003f003ff00fff03fc3f303f0ffffe00e03f0fccfffffffcb
  | 0, 9 => 0xff8c039c03fd0000000000000000ffff03ff03ff0000fff0003ffc030000fffffffffffffff00000000003ff03ff000ffc0000fff0003ff00000fc00fc000000fc0f003c03c3000000000000ffff000ccd80032cffff03ff03ffffff000fffc003fcfc00fffffc0ffc00ff000fc03c0c
  | 0, 10 => 0xff8c039c03fd000000000000000003f0ffe0fc0e0000000000000000ff8c039c03fdff8ce2affdb32bfee38c039c038dff8ce2affdb32bfe03f0e3e0e00e03f0000f0e0003c8fffffffffffffffffff000000000ffff000003f00000000000000000ff8c039c03fde38ce2accdb32b2e
  | 0, 11 => 0xfc0ff03fc3c3fffffc00fc00fffffff0000000000000fc00e00003f0000fffc003c803f0fffffc0e0000000000000000fc0000000380fc00ff0cc03303220000000000000000fc0f003c03c303f00380000c03f0fccf0c3c23cb000000000000ff8c000ffd8003fc
  | 0, 12 => 0xfc00fc00ff8c000ffd8003fcfc00000003f00000000ff03fc0000000000000000000000000000000000000000000fc00000ff03fc3f00000fc63fc02ffffffffffffffffffff039c03fdfffffffccdb32b2e0000fc00fc000000000f000003c0ff8cff9cfffd0000000000000000
  | 0, 13 => 0x3800380000c0380fc8f0c3c23cbfc00000003f0fc00ff0ff03fc3f30000fffffc00ffff000ffffffffcffff039c03fdfffffff000000000ffff0000000000000000000000000000000000000000000f000003c00073fc63fc0200730050024014000073fc63fc020073fc5f027c17c3
  | 0, 14 => 0xff8c039c03fdff8c03a0fd83e83c03f01c1f1ff103f0fcc0f1c3cc34fc00000003f0fc00ff00000000000000fc00fc000000fff0003ffc0303fffffffc0ffc00ff0ff03fc3f3fc00000003f0fc0000000000000003f0e3e0e00efc0f0330f1c3cc34000f1c1f1c01000ffc3f01fc0fc7
  | 0, 15 => 0xfffffc00fc000000ffffffc003fcffff03ff03ff03fffff00ffffc0fffff039c038dfc00ff0cc0330322ffff000000000000000fffffffffff8c039c03fdff8c000ffd8003fc03800380000c0380fc8f0c3c23cbfc00000003f003ff00f00fc03c0c0000000000000000fc0000000000
  | 1, 0 => 0xffff00000000000003f0e3e0e00e0000fc0f003c03c3ffff039c03fdfc00ff0ff03fc3f30000fc00fc00fc00000000000000ffff00000000fffffffffd8003fc000000000000ffff000000000000ffffffffffff0000fff0027ffc03fc00fc00fff0ffffff0fffffc3ff
  | 1, 1 => 0x3f0e3e0e00e03f0fcc000000000e38c039c038de38cfeaffdbfebefffffe3e0e00effffffff0e3c33cb03f00000000003f0fcc000000000e3fc039c038de3fcfeeccdb32b2efffffffffffffc00ff0ff03fc3f30000ffff00000000000000000000ffff03ff03ffff8cfffffdbfffff
  | 1, 2 => 0xe38c039c038dffffe2accdb32b2effffffffffff03f0fccf0e3c33cb0000fc00fc0000000003324000d0ff8c00000000ff8cffa000000000000000000000e38c000ccd80032c03ffe3e0e00e03fffcff0e3c33cbffffffffffffffff000fffc003fc03f0fffffc0e03f0fccfffffffcb
  | 1, 3 => 0xff8c039c038dff8cffaccdb32b2ee3fc039c038de3fcfeeccdb32b2ee3fc039c038d0000000000000000ffff039c03fdff8cffaffdbfebffe38c039c038dffffe2affdb32bfeffff03ff03fffffffffccdbfff2f0000000003f00000fc0ff03fc3f3ff8c039c038d0000000000000000
  | 1, 4 => 0xfc00fc00ffff000000000000fc0f00001ff1fc0f033000000034ffffffffffff0073fff0027ffc0303f0e3e0e00e03f0fccfffffffff0000fc63fc7200000003324cd4d1ffffffffffff0000fff3327ffcd3fffffc00fc00ffffffffffc003fc03f0fffffc0efffffccfffffffff
  | 1, 5 => 0xe38c039c038dff8ce2affdbfebfefffce3fce3fffffcffefffbffbfffff0e3e0e3fefff0ffcffe3ff3fb0000fc00fc000000000fffc0000003fffffffc0f03fffcffffffffcf0000fc63fc72fffffffffffffffffc0fffff1ff1fc0f033ffffffc34ff8c039c03fdff8cffa000000000
  | 1, 6 => 0xfc00000003f0ffffff0ff03fc3f303f0ffe0fc0efffffccffffc33ffff8c039c038dff8cffaccdb32b2e03fffffffc0f03ff00f0000000000000fffffc000000000ffffffffcffff03ff03fffc00fffff03ffff3fc00000003f00000ff00003fc0030000000000000000000000000000
  | 1, 7 => 0xffff03ff03ffe38ce2accdb32b2effff039c038dffffe2accdb32b2e03fffffffc0f03fffcff0ffc3fcf03f0e3e0e00e03f000c00e0030080073fc63fc02000000000000000003fffffffc0fffff03f0ffc3fc3cfc00000003f0fc00ff0ff03fc00003f000000000fffffcc000000000
  | 1, 8 => 0x3ff00000000fffffff000000000ff8c039c03fdff8ce3acfdb3eb3efc00000003f0fc000300f003c0300000e000e00003f0000f0e0003c8ff8c039c038dff8cffafcdbf2bef0000ffffffffffffffffffffffffffff0000000003f0fcc0000000000073fc63fc02ffffffffffffffff
  | 1, 9 => 0xe38c039c038dffffffffffffffffe38c039c038dfffffffccdb32b2e00000000000003f0fccf0e3c33cbffff000003f0fc00ff0ff03fc3f303f00000000003f0fcc0000000000000fc00e00003f0fc0fffffc3cbffff00000000ffff000000000000fc0f000003f0fc0fff3ff03fc3f3
  | 1, 10 => 0xffffffffffff03f0000f0e0003c8fc001c1f03f0fc000300f1c3cc3003fffffffc0f03f0fccf0e3c33cbff8c039c03fdffffffaffdbfebff03f0ffff000003f0fccfffffffc3fc00000003f0ffffffffffffffff000000000000fc00ff0ff03fc3f3e38c039c038dff8cffaffdbfebff
  | 1, 11 => 0xfc0f1c1f1ff1fc000300f003c03003f0ffe0fc0e03f0fccffffc33fffc00000003f00000fc0ff03fc3c3ff8c039c03fdffffffffffffffffffff03ff03ffe38cfffccdbfff2fe38c039c038d0000000000000000000000000000e38c000fcd8003ec0073fc63fc7200730053324cd4d1
  | 1, 12 => 0xff8c039c03fdff8cffaccdb32b2effff039c038de38cfffccdb32b2e03ff039c000d03ff00f00d80280c0000ffff00000000000ffffffc00ffff039c03fde38ce2accdb32b2e0000ffff00000000000ffffffc000000ffffffff0000000fffffffff0000000000000000fff0003ffc03
  | 1, 13 => 0x3f0e3e0e00e03f0fccf0e3c33cb0000fffffc0f0000000ffffffc0cff8c039c03fd0000000ffdbfe800e38c039c038dff8cfeaffdbf2bffffff039c038dffffffffcdbf2befffffffffffff0000000ffffffc00e38c039c038d0000000000000000000f1c1f1c01000f003001c00c04
  | 1, 14 => 0xffff03ff03ff0000000000000000ffff03ff03ffffffffffffffffff03ffe3e0fc0f03fffcff0e3c33cfe38c039c038dffffe2accdb32b2effffffffffff0000fc0f003c03c30380e380e00c03f0fc8f0e3c23cb0000ffffe00003f0fc0fffffffcbe38c039c038de38cfffccdbfff2f
  | 1, 15 => 0xffff039c038dffffffffffffffffffff039c038dff8cffaccdb32b2e000000000000ff8c000ccd80032cffffffffffff000000f000003c00fc0000000000ffffff0000000000e38c039c038dffffe2affff32bfe1c73fc63fc721c7301503240d4100000fc63fc721c731d53324cd4d1
  | 2, 0 => 0xff8c039c038dff8cffaffdbfeb2e0000fc00fc000073000002400000ffffffffffff0000ffffffffffffe38c039c038de3fcfeefcfbf3bef0000fc00fc0000000000000000000000039c0000ffff000ccdb32b2cfffffffffc0ffffffff00fc03c0cffffff9cff8dfffffffffff32bfe
  | 2, 1 => 0xe3fc039c038dfffffeeccdb32b2e03f0ffffe00e03f0fcc000000000ff8c039c03fde38cfeafcdbf2beffc00000003f0ffff000000000000000000000000fc0f0330f1c3cc34e38c039c038de38ce2accdb32b2eff8c039c03fde38ce2affdbfeb2e
  | 2, 2 => 0xe3fc03fc038fe38cfeeccdbf3b2ffc00000003f0fc00030ff03fc030fc00000003f0fc00000ff03fc3f0e3ff039c038de3ffe2fccdb32b2effff039c038de38ce2accdb32b2efffffffffffffc00000ff00003f0e38c039c038de38ce2accdb32b2e000000000000ffff000fffc003fc
  | 2, 3 => 0xfff0ffffe3fefff0ffcffffffffbe38c039c038dfffffffccdb32bffffff0000000000000000000000000000000000000000000fffffffffff8f039c038dff8fe3bccdb32b2efffffffffffffc00ff000000000003f0e3e0e00e03f0ffff0e3fffcb0000ffff00000000000ccdb32800
  | 2, 4 => 0x3f0ffffe00e03f0000fffffffc8fc00ffff03f0fc00ff0ffffffff3ffff039c038d03f0fccc0c30230affff03ff03ff0000ffffffffffff03f0e3e0e00e03f0fccc0c30230a03f0ffe0fc0e03f0fccffffc33cbffff039c03ffe38cfffccdb32b2f03fffffffc0f03ff00000fc0000c
  | 2, 5 => 0xe3fc000ccd80032ce38c039c038d0000000000000000fc0f1c1f1ff1fc0f0000f1c000340000fc00fc00fff0000ffe0003f8ffff000003f0fffffff0000003f3ff8c039c038dffffffaccdb32b2e1c03fc63fc721c030113324cd4d10000fffffc000000000000000000
  | 2, 6 => 0x3f0e3e0e00e0380fc8f0c3c23cbffff000003fffffffff000000003fc00000003f0fc00ff0ff00003f00000fc00fc00ffff033fffc3cffcffff039c038dffff000ccd80032cfff0e3e0e3fe03f0fccf0e3c33cb0000000003f00000000ff03fc3f30000039c03fd0000000ffdbfebff
  | 2, 7 => 0xe3ff03ff038fe38ce2fccdb33f2efc00000003f0fc00fffff03ffff303f0ffe0fc0e03fffccf0ffc33cf0000fc00fc0003f0000000000000fc0f001f03f1fc0f0330f1c3cc34ffffe3ffe3ff03f0ffff0e3fffcb03f003e0000e0000fcc0003c3003ffffffffffff03f0fccfffffffcb
  | 2, 8 => 0xffff00000000000fffffffff0073fc63fc021c731d53324cd4d103f3ffe3fc0e03f3fcdf0e7c37cb0000fffffc0f000000000fc03c0c03f00380000cfffffccccdb0232e000000000000fc00fc0ff03fc3f3fc00000003f0fc0fff3ff1ffcff703800380000cff8cfc8ffdbc23ff
  | 2, 9 => 0x3fffffffc0f0000000000000000fc0f001f03f1000003300003cc000000fc00fc00ffff000f0e0003c8ffffffffe00effffffffffffffcbfffffc00fff0000000000000000003f0ffffe00e0000fc0ff03fc3c303fffffffc0f03ff00ffffffffffffff039c038de3fcfeeccdb32b2e
  | 2, 10 => 0xff8c039c03fd0380fc8f0c3c23cb000000000000e38c000ccd80032cff8c039c03fde38cffaccdbfeb2f03f0fffffc0f03f0fccf0ffc3fcf0000fc63fc720000000000000000fffc039c038dfffcffeccdb32b2e03fffffffc0f03f000c00e003008ffff00000000fc00ff0000000000
  | 2, 11 => 0xe38c039c03fde38ce2affdbfebfffffc039c03fdfffcffeffdbfebff03f0ffffe00e03f0fccffffffc00fffffffffffffffffffccdb32b2effffffffffff0000000fffffffff0000ffffffff0000000000000000ff8c039c038dff8cffaffdb32bfefc00000003f0fc00030000000030
  | 2, 12 => 0xffffffffffff0000fff0003ffc03ffff03ff03ff0000000000000000ffffe3e0e3fefffffffffe3ff3fbfc0000000000fc00ff0000000000fff0e3e0e3fe00000000000000000380039c000c0380fc8ffdbfebcb0000fffffc000000000ffffffffc000000000000ffffff0fffffc3ff
  | 2, 13 => 0xffff039c038dfffffffffdb32bfe0000fc00fc00ffffffffffffffff000000000000ffff000fffc003fcfc0000000380ffffff0ccdb3032effff000003fffffffff0000003ff0000fc00fc00fc00000fffc003f0fc00fffffff0000000000000000003f0e3e0e00e03fffcff0ffc3fcf
  | 2, 14 => 0x3f003e0000e0000fccf003c33c303ff03ff000f000000f000003c00ffffe3fce38fffffffffcfbf3bef03f00380000c03f0fccc0c30230a0000fc00fc00ffff000fffffffff0000ffffe00e0000000fffffffcbff8c00000000ff8cffaffd8003fc03f0fffffc0e03f0fccf0e3c33cb
  | 2, 15 => 0x3f0ffffffff03f0fccfffffffff0000e3e0e00e0000000f0e3c33cbffffffffffff0000ffffffffffff0380e3e0000c0380fc8f0e3c33cbfc00fc00fff0ffff000fffc003fc1c73fc63fc7200731d50024cd401e38c039c038dff8fe3bcfdf3ef3effff0000ffffffff03f00000003c
  | 3, 0 => 0xfc00fc00ffff00ffffc03ffc1c73fc63fc7200001d53324cd4d1ffff039c038d0000000ccdb328000000039c0000ff8c000ffdbfebfcfc7ffc7ffff3fc7f0370f3c3dc34fffffc63fc02fffffff00240140003ff0000000003ff00f000000000ffff00000000fffffff000000000
  | 3, 1 => 0x3f00000000003f0fccff03fc3c3ffff039c038de38ce2accdb32b2e0000fc63fc020000000002401400ff8f039f03fde38ce3bccdb3ef2efc00000003f0fc00ff0ff03fc3f303fffffffc0fffff00ffffc03ffc0000fc00fc0003ff00000fc0000cfc00000003f0fc00ff0fffffffff
  | 3, 2 => 0xe38c039c038de38ce2affffffffffc0f1c1f1ff1fc0f0330000000000000fc00fc00ffff000fffc00000fc00fc63fff2fc00ff0ff27fd7f300000000000003ff00f00fc03c0cffff03ff03ff0000fcc0003c3003ffffffffffffffff000000000000fff0ffe0fffe0000000000000000
  | 3, 3 => 0xfc00ffff03f0fc00030ffffffc30fc0c001c03f1fc0c0320f183c83400001c1f1ff100000000f1c3cc3403f0e3e0e00effffffffffffffff00000000000003f0fccf0e3c33cbfc00fffffffffc00ff0fffffffff000003ff000000000000003ffc0003ffffffffff03ff00ffffffffff
  | 3, 4 => 0x3f0ffffe00e0000fc0fffffffc3fc00ffffffff0000000fffffffffff8cff9cfffdffffffafffffebfffc00000003f00000fc0000000000e38c039c038de3ffe2fccff33f2ee38c039c038dff8ce2accdb32b2e000003ff03ff00000000003ffc030380ffff000c0380fc8fffffffcb
  | 3, 5 => 0xfc00000003f0fc00ff0f003c03c30000fc00fc00ffff000ff00003f0ffff03ff03fffffffff0003ffc03ffff000000000000fff000000000fc001c001ff0fc0f0300f1c3c034ffff0000fffffffffff000000000ffff03ff03ff0000fff00000000003f003e0000e03f0fcc0003c3003
  | 3, 6 => 0xffffffffffff03ff00f00fc03c0cfc0f000003f0fc0f0330f003c0300000ffffffffffff000fffffffff0000fc00fc000000000fffc003fcfc00000003f0fc00fc0ff03c03f30000e3e0e00e0000fc0f0e3c33cb03f0e3e0e00e03f0fccf0e3c33cb03ffe3ffe00f03f0fcff0e3c3fcb
  | 3, 7 => 0xfc0f003c03c3ffff00000000ffffffffffffffff000000000000fffffff0000000000000fc00fc00ffff000ccd80032c03f00000000003f0fcc000000000ff8c039c038de38ce2accdb32b2effffffffffffff8cffaffdbfebffe38c03ff03ffe38ce2accdbfff2f
  | 3, 8 => 0xfff0e3e0e3fefc00ff0ff03fc3f3000000000000fffffff0000003ffffffffffffff03f0fcc000000000fff0ffe0fffeffffffcffffff3ff03f0e3e0e00efff0fccffe3c33fbffff00000000ffff000000000000ffff03ff03ff0000ff00003fc003ffff03ff03fffc0ffff0f1fffc37
  | 3, 9 => 0xffffe3e0e00efffffff0000000000000ffff0000ffffffffffffffffffffffff0000fffffffffffffc00fc0f00000000fc0f033000000000ffffe3e0e00e03f0fccf0e3c33cbfc0000000000fc00ff0f003c03c303f0fc00fc00fffffccfffc003fcffffffff00000000000000000000
  | 3, 10 => 0x3f0ffffe00e0000000ffffffc000000000000000000000000000000ffffffe0fc0efffffffffffc33fffffffc00fff0ffffffffffffc3ff000000000000fc00000000000000000000000000fc00fc0ff03c03f30000ffff0000ffff000ffffffc0003ff0000fc0f03ff00f00000000c
  | 3, 11 => 0xffff00000000fc00ff0000000000fff0e3e0e00efff0ffcf0e3c33cb0000fc000000fc00000fffc003f0fffffc00fc000000000000000000fffffffffffffffffffff03fc3f3ffffffffffffffffffffffc003fc0000fc00fc00fffffc0ffffc03ff00000000ffff00000000000003ff
  | 3, 12 => 0xfc0f1c1f1ff10000000000000000fc0000000000ffffff0000000000fc0000000000fc00ff0ff03fc000ffff00000000ffffffff003c03c303fffffffc0f03ff00fffffffc0cffff000003ff0000fff000000003ffffffff03ff0000fffffffffc03fc00ffff0000fc00ff0ffffffc00
  | 3, 13 => 0xffffe000e000ffffffff0e0003c8fffffc00fc00ffff000fffc003fc03f0ffe0fc0effff000fffc003fcffffffff038dffffffffffffff2efffffffffffffff0ffcffe3ff3fb03f000000000fffffcc000000000fc00e000e3f0fff0ff0ffe3fc3fbffff0000000003f0fcc000000000
  | 3, 14 => 0x1c001c00fc0f0000f1c00034fc00fffffff0ffffff0ffffffffffc0000000000fc00ff0ff00003f00000e000e000ffff000f0e0003c8fffffffffffffffffccffffc33fffffffffffc00fffffffffffffffcffff00000000fffffffff00003f0fff000000000fff0ffc000000000
  | 3, 15 => 0xff8cffff03fdff8cffaffffffffffffffffffffffffffffffffffc000000ffffe00003f0000fffffffc8fc00000000000000000000000000fffffffffffffc00ff0ffffffff3fc00fc00fc00ffffff0fffc003fc000000000000ffff000ff00003f003f0ffff000003f0fccffffffc00
  | 4, 0 => 0xffffe3e0e00e00000000000000000000e000e000fff0000ffe0003f80000fc000000ffff000fffc00000000000000000000000000000000003f0e3e0e00efffffccf0e3c33cbfff0000003f0fff0ffcff03fc3f3ffffffff00000000000ffffffc00ffffffffffffffffff0fffffc3ff
  | 4, 1 => 0xffffffffffffffffffff0e3c33cbffffffffffffffff000ffffffffcffffffff03f0fffffffffffffff3fc00ffff03f00000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffb7deb78d924a90088922022effff92529000fffffff556d57d40fdb5fdadffff924a900aa92a82bfffffdaf7dbf6fffffffff6fffff3924affff024049254bfffffffc004925fd08fd29ffff240fffc003fc249040a040962490fc0f003c03c3ffffffffffff924a900aa92a82bf
  | 0, 1 => 0x924adaf7024049254bfff6fffc004925fd08fd29feda240ff90003fc27f0e3e0e09e27f0fccf0e3c33cbfc9048a54bf69000900aa02a82b34925fd08fd29ffff240fffc003fc4925fd08fd29ffff240fffc003fcb49048a542d66c90ff0ff03fc3c3ffffffffffff924a900aa92a82bf
  | 0, 2 => 0xfc9048a54bf6b490b40fa02a83f3480048004920fc90240ff00003f049046d086d29ff9c240ffd8003fcfdb5fdadffff924a900aa92a82bfb6daffff42d66db5ffffffffffc3fc9048a54bf6fc90b40ff02a83f3e38c279c278de38ce2accdb32b2e4925fd08fd29924a000aa90002bc
  | 0, 3 => 0xfdb5fdadffffffffff0fffffc3ffff9c6fbd6fffff9cffaffdbfebff4b6fb75abd29936f00f00fc03c3c912ae117e24827f0273f0e03cfc8fc9048a54bf6fc90ff0ff03fc3f36ff5ffe8fdbfb7fafccfaf3c33ff279c67b8649f279cfcaf0dbc2bcf036fb75ab409036f00f00fc03c0c
  | 0, 4 => 0x27f0e3e0e09e0240900a0828028b26d0e3e0409625b0fccf0e3c33c30000000000006db56ff556d57d4027f0c2e0c09627f0fccf063c33c3b5b5b5adb6df036fdb000fffc00fffffb7deb78dfffffffddff77f6efdb5fdadfffffedaff0ff93fc3fffdb5fdadfffffedaff0ff93fc3ff
  | 0, 5 => 0xb7faffffe2de0240900aa92a828be79c67bc679fe79cfeafcdbf2befb6da02f702d66db5fff556fffd434925fd08fd29feda240ff90003fc492590a592d6ffff240556ea8143000025082409000000000900000c4925fd08fd29b7fa240faf0003fcfc9048a54bf6b490fc0fa03e83f3
  | 0, 6 => 0xd80f1c1f1f61d80f0330f1c3cc34b7ffb7ffb6df036fdbf00ffffc0fb7faffffe2de6ff5b40fffea83cbfc9048a54bf6fc90ff0ff03fc3f3db6fbf5fbf69db6f03f0ffc3fc3cfedaffff4bf6d925dbfffffffeb3036fb75ab409036f4bf00fd57c0c4925fd08fd29ffff240fffc003fc
  | 0, 7 => 0xdb6fffffff69db6f4bfffffffebc924affff024049254bfffffffc00036fb75ab4096fff6ff55fd57d4cdb6f92529000ffff6ff556d57d40b6daffff42d66db5ffffffffffc3ffffff5afd29ffffffffffd57ffcffffffffffffffffffffffffffff6db50000fdbfb6dab400000003ff
  | 0, 8 => 0xda4affff4b60fdb56ffffffffff000006dad6fff0000000aa92a82bf024a025200006db56ff556d57d4025b0e1a0e09e27f0fc0f0e3c03cbffffdaf7dbf6fffffffff6fffff3fc9000000000fc90ff0550154140036fdaf7dbf6036f00faa6eabeb3b7faffffe2de6ff5ffffffffffcb
  | 0, 9 => 0xff9c6fbd6fff9208900aa92a82bfb6da02f702d60000dbf0003ffc0300006dad6fff6db56fffffffffff4a4a4a524920fc9024fff0003ff06db5fda8fdbfb6dafc0fa93c03ff4925b508b509ffff240ddfc0036cb6da02f702d66db5b40556ea8143fc9025082409fc90ff055915414c
  | 0, 10 => 0xffbdffbdffff924a900aa92a82bf6ff5ffe8fdbf924a900aa92802bfff9c6fbd6fffff9cf6affdbbabffeb8c6f9c6fadff9ce6affdb32bfe27f0e3e0e09e27f0b40f0e2803cbffffffffffffffffffffffffffffffffdaf7dbf6924a900aa02a82b3ff9c6fbd6ffff38cf2aeedbbabbf
  | 0, 11 => 0xfc9048a54bf6fc90ff0ff03fc3f3ffffff5afd29ffffffffffd57ffc0120fd08e0086ff5240fffc003c8ffffffffffff924a900aa92a82bffc9000840384fc90ff0dd0374362fc9048a54bf6b490fc0fa03e83f327f0e3e0e09e27f0fccf0e3c33cb4925fd08fd29ffde240ffd8003fc
  | 0, 12 => 0x4925fd08fd29ffde240ffd8003fcfc9048a54bf6d800db0ff03fc2b3924adaf7024049254bfff6fffc00d80048a54b60fc906f0ff03fc3f00000000000006db56ff556d57d40ffffffffffffffffffffffffffff4925fd08fd29b6da240fa90003fcffbdffbdffff924a900aa92a82bf
  | 0, 13 => 0x279063a0609e2790fc8f0c3c23cbfdb5fdadfffffedaff0ff93fc3ffdb6fffffff69ffff6ffffffffffcffffffffffffffffffffffffffffffff92529000924a900000000000249040a040962490b40f002803c3006390429000006300500240140024f3d0e2d09624f3fc5f027c17c3
  | 0, 14 => 0xdb0c2f1d2f69db0c03a0fd83e83c27f08e4d8f6127f0fcc5a716b174fc9048a54bf6fc90ff0ff03fc3f34925fd08fd29924a4bfaa9157ebc036fb75ab4096eda6f055915414cfc9048a54bf6fc90b40ff02a83f327f0e3e0e09e4a45933a58e94e8b249f54ba5497249ffc3f01fc0fc7
  | 0, 15 => 0xb6da6f5a6d290000dbfaa9157ebcb6da02f702d60125dbf006fffc03ffffb7deb78dfedaff0dd937436effff92529000924a900000000000ff9c6fbd6fffff9cb40ffdaa83ff6f946fa86dbfb798fc8fad3c23fffc9048a54bf6912590faa6eabeb3249040a040962490fc0f003c03c3
  | 1, 0 => 0x4925fd08fd29ffff240fffc003fc27f0e3e0e09e26d0fc0f083c03cbfffffffffffffedaff0ff93fc3ff4925fd08fd29feda240ff90003fcffffff5afd29ffffffffffd57ffc492590009000ffff240556c00140b6da02f702d60000dbf0003ffc03fdb5fdadffffffffff0fffffc3ff
  | 1, 1 => 0x27f0e3e0e09e27f0fccf0e3c33cbf79c6fbd67dfef9cffaffdbfebeffffff3f2f09effffffff5efd7fcbb7fa925280006ff5fff556d57d40e7fca7dca78de7fcfeedcfb73b6efffffffffffffedaff0ff93fc3ff924affff024049254bfffffffc00ffde6fff6fffff9cfffffdbfffff
  | 1, 2 => 0xebadb79cb78dffffe6addff32b6effffffffffffb7fafccfaf3eb3ff0000480048200000000220000090ff9c02100000ff9cffa5549569404925b508b509f3ce200ccd80032c27fff3f2f09e27fffcff0efc3fcbffffffffffffffffb40fffea83ffffffffffffffffffffffffffffff
  | 1, 3 => 0xffdeb7de278dffbdfffddff77f6ef7feb7dea78deffdfffddff77f6ee7fca7dca78d824890088922022effffffffffffffdeffaffdbfebffebadff9cffadffffe6affff32bfeffffb7ffb7dffffffffddfffff6f249048a54bf62490fc0fa03e83f3ff9c279c278d920890088922022e
  | 1, 4 => 0x4925fd08fd29ffff240fffc003fc480500001d21900a000000000034b6fb92f792d60063dbf0027ffc0327f0e3e0e09e27f0fccf0e3c33cb0000482148720000000220088091b6da4af74af60000dbf2203ffc93ffffff5afd29ffffffffffd57ffcffffffffffffffffffffffffffff
  | 1, 5 => 0xfb8c6fbd6fedff9cefaffdbfebfefffceffdeffffffcffefffbffbfffff0ebe5ebfefff0ffcffe3ff3fb4925fd08fd29db6f000fffc002bcb7fffffff6df6fffffffffffffcf0000482148726db56ff776ddfdd1da4fffff1f61d92f4bfffffffc34ff9c6fbd6fffff9cffaffdbfebff
  | 1, 6 => 0xfdb5d8a5dbf6ffffff0ff6ffc3f36ff5ffe8fdbffffffccffffc33ffff9c279c278dff9cffadddb76b6e036fb75ab409036f00f00fc03c0c924affff6f6949254bfffffffebcfeda4af74bf6fc90fffff03ffff3b49000a502d60000db00003fc00349046d086d299208000aa90002bc
  | 1, 7 => 0xf7de27ff27dfe38cf2accdbbab2fffffb7deb78dfffff6addff32b6e27fff7faf49f27fffcff0ffc3fcf0360a340a008036000c00e0030080063904290000042000000000000036fb75ab4094b6f03f05fc17c0cfc9048a54bf6fc90ff0ff03fc3f3ffff92529000fffffff556d57d40
  | 1, 8 => 0x36f925290006fff6ff556d57d40fb8c2f9d2fedfb8ce3acfdb3eb3ed80008050b60d8000300f003c0300120e100e00827f0240f0e0003c8ff9c67bc679fff9cffafddbf6bef00006dad6fff6db56fffffffffffffff92529000fffffff556d57d400063904290006df76ff556d57d40
  | 1, 9 => 0xe38c279c278defbdeffddff77f6ee38c279c278defbdeffddff77f6e249040a0409625b0fccf063c33c3ffffdaf7dbf6fedaff0ff03fc3f327f08240800027f0fcc506143140b5b0fdade2de6ff5ff0fffffc3cbffff92529000fffffff556d57d40fc9f58b75bf6fc9fff3ff0ffcff3
  | 1, 10 => 0xffffffffffffb7fab40faf2a83ffd80a1c1f0b60d8050330f1c3cc3027fff7faf49f27fafccf0f3c33cfffbdffbdffffffffffafffffebffb7faffffc2d66ff5ffffffffffc3fc9048a54bf6fdb5fffff6fffff30000000000006c906f0550154140e38c279c278def9cefadddb76b6e
  | 1, 11 => 0xd80f1c1f1f61d80a0300f103c03427f0efe8edbf27f0fccfaf3c33fffc9048a54bf6fc90ff0ff03fc3f3ff9c6fbd6fffffbdfffffffffffff7de27ff27dfe38cfbfccdbfff2feb8c6f9c6fad9208800aa92202be410465086509e79c240fcd8003ec0063d863d8720063005222489491
  | 1, 12 => 0xff9c6fbd6fffff9cffaffdbfebfff7de27de278de38cfbfccdb77f2e036fb75ab409036f00f00fc03c0cda4affff4b60d9254bfffffffeb0fffffffffffff3cef2aeedbbabbfdb6fffff9240db6f4bfffffffc00924affff6fff49254bfffffffebf00000000000000004bf000157c00
  | 1, 13 => 0x6ff5f3e0f09eb7fafccf0e3c33cb924affff264949254bfffffffc0cff9c6fbd6fffdb0cdbaffdbfeabfef9c6fbc6fbfff9cfeaffdbf2bfffffff7fef79fffffffffdfff7fefffffffffffffdb6fdbfffffffebfe79c67bc679f8208900a892a02af000f141a1401000f003001c00c04
  | 1, 14 => 0xf7de27ff27df82089008892a822ff7de27ff27dfefbdfffddfffff6f27f5e3e0f49f27fafccf0e3c33cffbefb7deb78dffffeffddff77f6effffffffffffb6dafc0fa93e83ff27b0e3a0e09e27f0fc8f0e3c23cbb7faffffe2de6ff5ffffffffffcbe38c279c278de38cebfccdb77f2e
  | 1, 15 => 0xffffb7deb78dfffffffddff77f6effffb7deb78dffdeffadddb76b6e490425082509ff9c240ddd80036cffffffffffff924a90faa92abebfffff92529000fffffff556d57d40e38c279c278defbde6addff32b6e186398439860186301503240d4100000482148720c310d53324cd4d1
  | 2, 0 => 0xff9c6fbd27cdff9cffaffdbfeb6e0021900090000063000002400000b6da6fff6fff0000dbfaa93ffebfe38c279c278de7bceeedcfb73b6e6db5fda8fdbf924a900aa92802bfdb6fb7deb709ffff6ffddff77f6cffffb75ab409fffffff55fd57d4cffffffdeffadfffffffffff77ffe
  | 2, 1 => 0x4925b508b509924a00088900022ceffdb7dcb78dfffffeeddff73b6eb7faffffe2de6ff5ffffffffffcbff9c6fbd6ffff79cfeafedbfabfffdb5d8a5dbf6ffffb40ff6ea83f30000000000004805033050c14c00eb8c6f9c6fadf38ce2aeedb32bbeff9c6fbd6ffffb8cfbaffdbfebbf
  | 2, 2 => 0xe7dc27fc279fe38cfaeccdbf3b2fd80048a50b60d8004b0ff03fc030fc9048a54bf6fc90ff0ff03fc3f3e3efb7deb78de3efe2fccff33f2effffb7deb78df3cef2accdb32b2efffffffffffffedab40ff92a83ffebadb79cb78df3cee2accdb32b2e410425082509efbd240ddfc0036c
  | 2, 3 => 0xfffaffffebfefff5fffffffffffbe38c279c278de79ce6accdb32b6effff92529000db6fdbf556d57c000000000000000000000000000000fb8f379e378dfb8fe3bcddf36f2efffffffffffffedaff0ff93fc3ff27f0e3e0e09e27f0ffff0e3d7fcb924affff024049254bfffffffc00
  | 2, 4 => 0xb7faffffe2de6ff5ffffffffffcbfedaffff4bf6fdb5fffffffffff3ffffb7deb78db7fafccd8f36336eb6da02f702d60000dbf0003ffc0327f0e3e0e09e27f0fccf0e3c33cb6ff5ffe8fdbffffffccffffc33ffe79c279c279fe38cf2accdb32b2f036fb75ab409036f00000fc0000c
  | 2, 5 => 0x4124a508a509e7fc240dcf80036cebadb79cb78d924a80088922022ed80f1c1f1f61d80f0000f1c280344925fd08fd29fffa240fff0003fc6db50000d9b6b6dab400000003f3ffbdb79cb78dffffffaddff76b6e180358235872180301123048c491db6fffffff69924a000aa92a82bc
  | 2, 6 => 0x27f0e3e0e09e27d0fc8f0c3c23cbffff92529096fffffff556d57d43fc9048a54bf6fc90ff0ff03fc3f34925fd08fd29ffff273fffc14ffcffffb7deb78dffffb40ddfe2036efff0ebe5ebfeb7f0fccfae3eb3fb000048a54bf60000000aa02a82b300006dad6fff0000000aa92a82bf
  | 2, 7 => 0xe3ce27de278de38ce2fccdb33f2efc9048a54bf6fc90fffff03ffff327f5f7e8f49f27fffccf0ffc33cf4925fd08fd29b7fa240faf0003fc900a001702404805033050c3cc00b7fae3f7e2de27f0ffff0e3fffcb26d002e000960000d8c0003c3003ffffffffffffffffffffffffffff
  | 2, 8 => 0x924affff024049254bfffffffc000063904290000c730d511244544027f3f3e2f09e27f3fcdf0e7c37cb000025082409000000000900000c6ff5b7c8b58dfffffccddff4336efc9048a54bf6fc90ff0ff03fc3f3fc9048a54bf6fc95ff3ff0ffcff36f946fa86dbfff9cfc8ffdbc23ff
  | 2, 9 => 0x36fb75ab409024a00000900000c900a00170240000003300003cc004925fd08fd29ffff240fffc003fcfffffffff2deffffffffffffffcbffffffffffff924a900aa92a82bfb7faffffe2de6ed0ff0ff93fc3cb036fb75ab409036f00f00fc03c0cffffb7deb78df7fefeedcfb73b6e
  | 2, 10 => 0xff9c6fbd6fffb798fc8fad3ea3ff49046d086d29f38c200eed8003bcf79c27bd27dfe38cfbaccdbfeb2f27f0e7e8e49f27f0fccf0f3c33cf0000482148720000000220088091fffca7dca78dfffcffeddfb77b6e036fb75ab409036a00c00f00300cffff92529000fffffff556d57d40
  | 2, 11 => 0xe38c6fbd6fffe38ce2aeedbbabbffffceffdeffffffcffefffbffbffb7faffffe2de6ff5ffffffffffcbffffffffffffffffffffffffffffffffffffffff924a900aa92a82bf00006dad6fff0000000aa92a82bfff9c6f9c6fadff9cffaffdb76bfe4800000009209000000000000030
  | 2, 12 => 0xffffffffffff924adbfaa93ffebfb6da02f702d600009000002a8003fffffbf7fbfefffffffffefffffbfeda92520000fdb5fff556d57d40fff0ebe5ebfe9240900aa82a82bbb7986fbd62de6f94ffaffdbfebcb00006dad6f690000000aa92a82bc0000000000006db56f0556d54140
  | 2, 13 => 0xffffffdeffadfffffffffff77ffe4925fd08fd29ffff6fffffd57ffc0000000000006db5240556c00140fdb5b58cb78dffffff0ddff7436e2490000000962490b400000001434925fd08fd29ffff240fffc003fcffffffffffff924a900aa92a82bf27f0e3e0e09e27f5fcff0efc3fcb
  | 2, 14 => 0x26d042e040962490fccf003c33c3024a02520000000000f000003c00fffff7fef79fffffffffdfff7fef27f0a3c0a08c27f0fccd0e34334a4925fd08fd29ffff240fffc003fc924affff62de49254bfffffffe8bff9c6f186d29ff9cffaffd956bfcffffffffffffb7fafccfaf3eb3ff
  | 2, 15 => 0x27f0efedefff27f0fccfaf3eb3ff000061a0609e0000000a0828028b24906dad6fff0000900aa92a82bf27d0e3e0609e27b0fccf0e3c33cbfdb5fdadffffffffb40fffea83ff14739063905200631950024cd401e38c279c278deb8de3bcddf36f2e49250000bd29924a00000000003c
  | 3, 0 => 0x4925fd08fd29ffff24ffffc03ffc14524863487200001952200cd491ffffb7deb78ddb6fdbfddff77e2edb0c6fbd6f69ff9c6faffdbfebfcd86f9c5f9f61d86f0370f3c3dc34ffff92529000fffffff556d57d40036f92529000036f00f006c03c00ffffda52d920fffffffff6d57ff0
  | 3, 1 => 0xb7fadaf7c2d66ff5fffff6ffffc3ffffb7deb78dfbeffbfddff77f2e0000000000000000000000000000f38e279f27cde38ce3bccdb3ef2efdb5d8a5dbf6fedaff0ff03fc3f34b6fff5afd29ffff24ffffc03ffc0125b508b409036f00000fc0000cfc9048a54bf6fc90ff0ff03fc3f3
  | 3, 2 => 0xe38c279c278de38ce2accdb32b2ed80f1c1f1f61d80f0330f1c3cc344925fd08fd29ffff240fffc003fcfc9048a54bf6fc90ff0ff03fc3f3000000000000012500f006c03c00b6da02f702d60000d8c0003eb003ffffffffffffffffb40fffea83fffff5ffedffff924a900aa92a82bf
  | 3, 3 => 0xda4affff0b60d9254bfffffffc30d80c0c1d0f61d80c0320f183c83400000c0d0f6100000000a102803427f0e3e0e09e6ff5ffff5efd7fcb00000000000025b06cc506143140fc906dad6ffffc90ff0ff93fc3ff924a92f7024049254bf556fffc00036fffffffff036f00faafeabebf
  | 3, 4 => 0xb7faffffe2de6ff5ffffffffffcbfc906dad6fff9000900aa92a82bfffbdffbdffffffffffafffffebfffc9048a54bf6b490fc0fa03e83f3e38c279c278de3ade2fccff33f2eeb8c279c278dff9ce6adddb32b6e000000a502d600000000002a8003b7daffff62de6fb5ffffffffffcb
  | 3, 5 => 0xfc9048a54bf6fc90ff0ff03fc3f34925fd08fd29ffff240fffc003fcffff92f792d6fffffff556fffd43b6da025200000000dbf000157c00d8051c0d1f61d80f0300f1c3c0346db50000fdbfb6dab400000003ffb6da02f702d60000dbf0003ffc0327f082e0809627f0fcc5063c3143
  | 3, 6 => 0xffffffffffff936f90faafeabebfd80f18171b60d80f0330f0c3cc304925fdadffffffff240fffea83ff00006d086d290000000aa90002bcfc9048a54bf6fc90fc0ff03e83f3249061a0609e2490fc0f083c03cb6ff0ebe0e9beb7f0fccfae3c33fb27fae3f2e09e27f0fcff0e3c3fcb
  | 3, 7 => 0x6c9048a049b6b490fc0fa03c03f3ffff92529000fffffff556d57d400000000000006db56ff556d57d404925fd08fd29ffff240fffc003fc27f0c2e0c09627f0fccf063c33c3ff9c279c278df38cf2accdb32b2effffffffffffffdeffaffdbfebffe38c27bd27dfe38ce2accdbbab2f
  | 3, 8 => 0xfff0ebe5ebfefed0ff0ff83fc3fb0000000000002490240000000140ffffffffffffb7fafccfaf3eb3fffff5ffedffffffffffcffffff3ff6ff0ebe0e9befff0fccffe3c33fbffff92529000ffffb40556c00140b6da02f702d60000db00003fc003b6da02f702d64805dbf050fffc03
  | 3, 9 => 0xfffff3f2f09effffffff5efd7fcb924affff02406db56ffffffffd40ffffffff9240fffffffffffffd40d80f10121000d80f033050c14c00fffff3f2f09eb7fafccf0e3c33cbfc9040a04096fc90ff0f503d43c36ff5ff48fd29fffffccfffd433fcffffffff9240924a900aa92a8000
  | 3, 10 => 0xb7faffffe2de4b65dbfffffffe8b4800480049209000000aa00002b0fffffffafdbffffffffffffd7fffffffffffffffffffffffffffffff480000000000fc902405500001406c9048a049b6fc90fc0ff03c03f3db6fffff9240ffff6ffffffffd4001250000b409024a00000000000c
  | 3, 11 => 0xffff92529000fedaff0550154140fff0e3e0e09efff0ffcf5e3d73cb4800fd084920fdb5240fffc003f0ffffff5afd29924a900aa90002bcffffffffffffffffffffffffffffffffffffffffffffffffffffffff6db5fda8fdbffffffc0ffffc03ff000000006dbf00000000000002bf
  | 3, 12 => 0xd80f1c1f1f61900a0000a1028034fdb590009000ffffff0556d54140fc9048a50240fc90ff0ff03fc140ffffd2f2d096ffffffff56fd7fc3936fffffb6494b6f4bfffffffc0c2490000000960000900000000003b6daffff02d64925dbfffffffc03fedaffff0240fdb5fffffffffd40
  | 3, 13 => 0xfffff352f008ffffffff5ed57fc8ffffff5afd29ffffb40fffc003fc6ff5ffe8fdbfffffb40fffe803ffffffffffb7cdffffffffffffff6efffffffffffffffaffcfff3ff3ff6ff592409000fffffcc556d43140fdb0e9a5ebfefff0ff0ffe3fc3fbffff92529000b7fafcc506143140
  | 3, 14 => 0x48051c081d21d80f0000f1c00034fffffffffffffffffffffffffffffc9048004920fc90ff0ff01543f04925f100f008ffff240f5ec003c8fffffffffffffffffccffffeb3ffffffffffff69fffffffffffffffcffffda52d920fffffffff6d57ff0fff082408000fff0ffc556157140
  | 3, 15 => 0xffdeffff6fffffbdffffffffffffffffffffffffffffffffffffffff936affffe2486ff56fffffffffc8fc90000000009000900000000000fffffffffffffffffffffffffffffdb5fd08fd29ffffff0fffd543fc4925d800d920ffff240ff6c003f0b7faffff82406ff5fffffffffd40
  | 4, 0 => 0xfffff3f2f09e924a900a0828028b4920e900e928fff0240ffe0003f84925fd089000ffff240fffc00140492590009000924a0000000000006ff5f3e0f09efffffccf5efc33cbfff0cae5cbf6fff0ffcff63ff3f3ffffffff9240db6fdbfffffffc00ffffffffffffffffff0fffffc3ff
  | 4, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbf6fffffffffffffff3fedaffff4bf69000900aa92a82b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 524 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 524 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 524 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 524 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 27
  | 7 => 660
  | 8 => 508
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfbb9981df790db86f57f6ceee74eeaf0e4ee959cdc8b5b22d2034eddd19336c5cfa2f989bd6ee8dcbd12c9d2b2bd20bbaa0d11a78e8c714882c3d7f77ad79fa078774a4c583946424864262146fcaa453d093e9e29e6342c26473790149a981908d6063605ccdce5036c8791
  | 7, 0 => 0x1abab8251aa030a61a609bfb196f8b13190d62d619011df918a9740018780cfb184d54f61827745917bf34b4178e88c9175808f0166030cc15323cde152e337514a27132137d159a13525e1412f79db51297dbf8128de7e812344f22120d0f3e11ed677b11cfb3ee11bef2391090d493105fae6e1050cf87102d92940ff995ac0f944e600f6354fd0efe9d130ddfc2d80d753e220d05d0f30cd661dd0c7697f70c51f0e90bc14fd20a448bfe093852f108ff991c08be65ca08a69f09076ca8b507682a9a06b47e1e06a58873069311150508f76c04ddda7904bc78390469870f03d1c106035deb4a0285c8da0217f6ea01c8edaf01c0a2e701716bb2002734cd
  | 7, 1 => 0x2e2d98992e17c79a2e10974f2d9ecf902d72c6fd2d5eedfb2d3c4e342d36a8552d1f897c2c3751c52ba14e5f2a97ccdf28fb3b44289e16f42899f5ac287f38ec28727a44285c4dd928538302283e128928370b7227ab8c72278bc27427848d53271b948826cf67d3268b58172686edaf25fbf88525f32dae254b371e24e08d72249782d9241e76af23bd7fd6237cdf752353bc6422e2f89f2225308921811b9d2141864720e5525020b904b820917237208cfc25205b4efb20525893202c095d1fc4db351ea4bd111e4bb9171e164d8a1dd37b561dc19a431d1043301cd9d5571cadccc41c1b4f211bb5f8361b8667f21b6db82a1b69c1021afada881ad13019
  | 7, 2 => 0x4f10191a4ea8df604e04f6154cdeec904cafc42b4bda97b44b81d44b4b55cbb84af7ca634a50ca294a4638e3483e998a47d2f6ca474f6aeb46690a42463687bd45d8022045c7f05645553f88449cab7f446036eb43d6326943c02be14385b1bd424d757f42281bed41add06c4097b5903fed202b3fbaa9753f674cd43f61959f3f341a963f0ca2f23e87bd2c3e1cca2a3d6d90453d57ec1e3c87c1cc3ba83aae3b56b80b393070e137ffac0336e9b4de367e9fd23652973f35d2ac59346607f8341521d8338d7ef43315346132607e9c3202a67731fa49f931cb1f3231b1172130fdb59830cc821c30be63353070eca330166e862f96fda92f3605002f30353c
  | 7, 3 => 0x6a42d5ae69745b9668d49d9f68ca457668631a7e683c854e6768140267506bad66dbb40166991e53668d86cd6602c52a65905c4765392d3d6507beae64bc79c563e0daa363316245631da5d762d1bbfe62ccf2c462369c916212cd8d61685c106105ed1760ad96c660a3e9d1604d690f603d677f5fd6473d5ef28c9d5ea479365e7a48b85e0501665dde03f45ddd122b5d2738d75c8581a55c5e381e5c4423e25c19f3645aa9b1995a82492a5a3f1ea55a25d20559fde2ca59e968a859775ad45821f3d656b5173b56a319c955e5f96d5525312454ff0d6654aaae385463fdb55442c4755392541d52ffcd5b52a49ade529eb812511fbe8b50ffbcde508cb812
  | 7, 4 => 0x7f16c98d7f0181c57eeebb767dcbe3de7d573e807caee35a7c8e66227bad60697b873a9a7b6057077b4e4f277b4e07a07b3c6fc47b2246947b0f8c157af6e92c7a9d204f7a71e25979f6d08479b41a4378ef5fed78af36c17897571878273e627753c4ef768628ac7679e2cb7603029975fda0f1759330d27567283f7516bf667497e3b573dafdd973a2ad457388ce027318b350731551ac730835df72f8aabc72b66a12729ab36a728c1df772378e61722e46e5720bcf6a71e38252712878ae7047e4446fe36aab6fb786d66ee49ddb6e872d706de78ef06d9e99316c8448876c543ca86c3f69166c0ef7276b7f01cc6af397156aeacc3e6a9dabb86a739801
  | 7, 5 => 0x99ffa31e99d39a8b999572f6993a630598f0df7497b27a7e979656a297826af996dbb83896908a2095abb3e4952370f794b8725694b45690942e9fbc9329b46892581d029254013c919a97cf91607a00913362cd9113a2ba8f3d7c9e8f1371988d9a8b918d4c72af8cdd274a8c3f7de58c3546d98bd4864e8bb7d2648b0637128b05909f8a6c67b38a6a919c8a222c1b89a81592897430fa896d434e88cdd0f988a5e1be881bae0987ef607b867a875885caad4c857278da854b18bd84e4bebb848f9194846045eb8422344c841b593183bdb7d783b60a8a836a57f8835fada382eac36982bdd06b82649a2081aadd9280b062338031dae5800a23d07fd5d107
  | 7, 6 => 0xb28eac9cb2496974b21132e4b1a32fb5b17be717b151df95affadb47af586127aef18a41ae59e497ae536968ae42d19aae0157b3ac9d4b7eac5bd2c7ac3a708aabc4f88baba21d90aafa63baaa66fef0a9ff5d3ea9f43ad6a9b78b09a964a337a920185fa8f8dfb4a8dc3fafa89ba768a84c7657a7d3d57ba75735b5a6988a60a67bea5ba668c145a637c91aa626a7f1a5196083a4f402a5a4cde5cda49e2640a46037bda454e127a3c6529da3120dc9a2d4b0bba294f7bea28f9fb3a22fb625a17419bfa142b25ea13bc272a113d58ea0b572eaa0517a1a9fd19a899ef5815a9ee8402f9d94ea5e9d693aad9d66ebda9d46d0fb9d1992669a552cae9a323d87
  | 7, 7 => 0xca6e87b7ca299d24ca1b98ddc9dbe0cfc9a54825c8a5f2a2c861f688c80e3263c7e261f9c6db6c58c6ac3bd8c620ae6ec5c6048cc5bb06c0c57678aac506b13dc45d8fa7c2cd0c77c219a844c1e6d52bc18604b2c11c134cc0ad224fc047c27ec03691f8bfee87bcbfa849dfbf9eb5febe1ecd1cbdab94d2bda6d551bd67066dbd0f724abcdbee33bc9c0c5fbc4b637fbb1f6992ba1b9cc9ba1050b3b95c4acbb9042b79b89a4bd5b88be143b8154242b7dc52c9b7ae08a2b7abe818b7a087e6b777c4cfb764878cb7599c14b739b4d9b72f2cf1b620173eb5c72fceb5179399b4acccbbb4a9bec8b3a760c3b39cec44b398956eb316b22cb2df2d80b2b73e45
  | 7, 8 => 0xde1a2cf5dd8c6fafdd1950dedc9f5b07dc71d6f2dc48edbadc3ecb7bdc1e7956dc185a64dbe64988dbb46fdbdb8b9fa6db89aee9db8828b0db6f244fdb640746db4e918ddb126aabdaee975ddacbd15ada78f9f4da4d5151d9ec8cf9d98405e5d969bdaed9541a87d8c02ba6d818a4a0d7eff94dd74fbb92d74b9fccd723b091d6122ac4d53a5323d46a395dd445a30ad3c8e790d3b1d570d3984e2ad39206b0d3162454d2f411f7d2abcf64d2a1eb78d1d4c5dad1b12bfdd168923cd1379ea7d10f2d3ad0e5cc5ed0e504acd02833bacffe75a4cfb91ec9ce85770ace6bcf8ace08cc85cdf784aecdd1fc9ccdbe22e3cdb5eb8acd9d804ecd3d5fe9cc3ce952
  | 7, 9 => 0xf7aedcd5f766e720f7410804f72cb833f6be1b59f65f197bf65cc7a3f64e45d9f5ef83e5f5aa601df52985d6f494a606f3e928d1f3cf99bdf264f621f1750b6bf0f635b8f0c1a738f08ed41ff0759afdf05630cdefea4737efc8a02fefc08131ef199b4feeefc172eece64ceee95e064ee5ea42fee5c41c7ee232b98ed0991efeca9b022ec4ed445ec3446d8eb9028f0eb7388ebeb693e5beab87239ea993233e9c6fc6ce95de944e908cbd6e8d3dd55e8bdf12de88adf22e804970ae7e1bd1ee776c717e602ac70e5fdd998e5d3c32de3efa473e3ce679fe3a2571ce2409462e2269ec9e18f4f1fe11b01c6e0f8803fe0c3e70de07e1902e05786c3de635fcd
  | 7, 10 => 0xfffc5d93ffdf9f6aff68985bff0f9fd9fe6a0aaffe611dbdfe2600bafd3b8b21fcef2995fc79fb90fc5978d2fc09642efb48ea22fac0a2e2f9fde3c6f9ceb346f8d19c18f8bf6ecff8a2bf48f8604d8e
  | 8, 0 => 0x1472a59a13d5d6711398ef5013741cbf136fccfe13172ba712afea60127e08431212504611f56dd811aa665d1148f4dd113370611082a12f0fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0dd52f760dcb36fc0d82bce40ca67d530c96cc030c8c6ab90c773f860c0d30c80b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a39349c0a332f510a318f150a2c15650958a757089092cb0833f081074f616d06f8520306eb5efe069910f8068a0226053879fc05133d1404d9263804c06354048b09aa040b579703976f4402b2e7c002aad2c5029f3d0302364b0c01dbcf08018e46f80163536b012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x315b8c383152d1b930f8a7682efb36e42ee480802ed6cecf2e8161812c76797b2c6412602c54b4db2c3f58a52b7606152b6edaf12b57d14a2adb030f2a709c152a4383fa2a134ad92a03bd0c29c1469029bd37e2299e18fb2993b03c298a64c9294880552946da27292cd5a028f77bf628c93b4a2877513827b71d742770017727335ae826e82b012629e4ba254a64ef252c39f924ebbc022406283b23d8dc0a2374e4992337f35b22e2f89f22cbe4a5224ab559217a73ff20413c611fdcceb81f714bb31f6c42e51f598dcd1e9031351cb620801c4f9d401b7a5e6c1afe2ed51aea0a4d19cec22118f6971718d249fc1795e8971783eafc168f19c1165c0719
  | 8, 2 => 0x493fdda94881287348729a8748262bfc4824f9f147aa86504732c7a1465f8381460f732745c4a49d451304ac44cc331244bce07c44a1f9124273a13c41f729fd41bedf384157e95441579f7d4127055141063c8740e84f8e4097b590404f1c0b404bf1993f96d4a93f465bba3f3c68383ef803273dc259163d4653de3d421e443cecc7523c7335f03bef7fd43b6203c23ac240543a93fdb63a3de66b39b9f00639b58883394fb8b438e1339037db8c59378e462f37839df3375cae6737599ab23739210536b8da2f3674907335fd6649357b370535758c3a353ad8eb351f4ba5351f28e73517af45340a2dc333fa8a6f3380ffa7330faf92326090e231cd2cc2
  | 8, 3 => 0x712eded3709007b36ff842d26fdeeb236efb5b9c6def1a866c7230226c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916b6945db6af6840369a020e9696c7d4d68cac957687be4eb67c3833567887f66670c27f9668492776673a3f3661c891c658d4dec642c250c63e0daa3638c7ff9632cf898623d59bb61ea5a3f61cbcfb8611f4c955f0070025ec4e5225e46c38d5d9313835d2960755b642e405a079d6d5709eed657071c3856cab36256be7b5a56bd2aed5566f34b547a381d5398c6f2536d36bc5288adbf51e8ca4850f2b44d4f8c4ec84f3dc68f4f23b3f54ddd2f934d654bd94c976bcf4c197ce34beff0934b8bd0864b68370a4a225d604982a83a
  | 8, 4 => 0x8dbb17a38d8d8c8c8d6196138c564a1f8c11d1b58bf9ac1f8bd5dd3d8b44b64e8b0f80e88af104c38addefd28abc432d8a80765f891d8b73890870db887d9a7e878f7c00878bfb77873abcfc848e7339847d64f584515c6283f51b8582f60cfb80f8674380bf2f29808328c38059a252800163fe7fd0a08c7f3218677e22d36f7e1a41d17d7af2fe7cd1c3137c5139427be224367b0410d47a73dcc57a72d5957a71e25979eac4a477e7dc9d7703944876f5200b769239d876808453765248257610422375a338447583527674b531aa7433b9e774202eff73f2d57473f1f2d173c806ee7349f806731551ac730253f47289c442723112c2722f1a60716e180b
  | 8, 5 => 0xbaf6b536ba5dd02cba193071b917cd8fb8e99161b8d96746b8a6039ab87c35b6b5f3d32ab29d1a79b21132e4afe6373aafb0dd90ae97cbcaae320383ae0840e0ac905a35ac6a2aeaac0707d9ac03c689abd1ae2faba72f48aa8f5ebaa9167427a854886da8249728a81cf1a1a7325707a729c84aa6ccf1cda6c36e48a641cd3da637c91aa51d260fa4c972f6a390573ea2bcd0bba2856c09a0d911b69f7083209f61e0849ea809f79e5286c59d88b8ae9d5b548d9d31aa1e9c702a6a9c2db84898a02c3395cf9faa95a5e4029575775e94354ce093ed392e92e93b1e91d4f78c916cbbed90e558af90bdf752904481bd8fd5b8278ed83cbc8e51afca8e2c693f
  | 8, 6 => 0xdc11c6f9daaf06cdda79ad23da3e4308d8bf007fd866e599d85ec19bd6cc961cd6069045d4029aa7d3803890d3261dd9d170931fd12c9509cfe6bf07cf2bfc21cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccb1442ecb56f0a8cb4cccc0cb22ca65cb0bf4d2caea6e3dcad798a1caada87dca247a61c7d6cdfec7b2b977c7a1eb60c749d4ecc6961c3bc5abd254c57678aac541960cc401c7bcc35c2706c32161ebc31a71ffc28895cfc25b793ec23db30dc1c961a3c1c7c6d9c1a17268c007f3c7bf932072bef6fdbcbeaa9bedbe46a967be3cff8dbe28080dbda79e73bd803bb0bccc0212bcb47917bc96a868bc61b383bc358b80bbe65413bb57e24f
  | 8, 7 => 0xffdc5800ff4ee851fdae81a5fd7c02acfbb7c077fb7f6cb6fa8ae9a3f9f4cbb4f9cf5244f8213c27f7e6f7f4f6b1a46cf65a6128f649ea54f60d202bf4ea3e47f4d53b27f4a87c20f42190f3f3e99500f3481209f2d2750bf29f9c74f2806609f1c13b9ff16dda4df110d2ecf0cb414af0c94cbff09436cef02010b5ef56e089ee936416ed407379ecd2ff23ec4d3744ec49cb77ec02065ceb937f53eb2abf7be9ece1f0e9c11186e9b0e5b2e955a311e90c618ae905cf20e87f2d23e7b46f4be646e807e5b9d19ce591dc4ae4f1973be2b31bb3e1daa23be052c65fdf7e4a35df632782dd4e61d9dcda0277dc63cb42
  | 9, 0 => 0xf4ea3e47dec9a6b6d292fa8ecbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d3dd5d1c1227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x201084000020484201e212a4a18071095250c03a8828806009815055300649b22018026054154c0108ca10a60084650853004c0a82a98000184304803284210a6009815055300423284298065084214c0000241024031d15040300e212a4a18000000000003884a92860000120812014c0a82a98071095250c023a2a0806011d15040300
  | 7, 0 => 0x240b10000000000004008c80c4000000894200000000908080105100800000021820200000000020000c07100000d5100800000001420000000841010000000000000c9058800006c928400006111520000000420808001230480000001022020004909200000000000100000000008000000000000000000000030860900000002104040000000004000010110100004051000000003840400c2182400000010c101
  | 7, 1 => 0x2a0910000085018800008c19240000000000000002c051000000002840400ca10a4000000000000003284290000000000000000a02a4000000816200003008a9000000604880000000000040005802200003108a90000115450800000002c20000000000000000000000800c10288000000000000000180e200000000000100000000000004a01440000000841010000000000800981548000060814400000000a101
  | 7, 2 => 0x24201000009901880000000000000000000002000002008000000018400000c80c40000000000000001c0910000000000000004081440000000811010022a051000008503880000c420a40000000000000003203100000c125080000c012a4000060085200000000000000040324800004c02a40000008812000022a011000000e04880000c010a4000001812200000140b100000980188000000014202000010c101
  | 7, 3 => 0x12a0710000180154800002001440000304812000022a60900000000000040000000004002605520000000000010000040440400000000040000000002003120b1000000603880000c018a40000000000020012a0310000014054800006082c4000000000000000000000000119150800000c80c4000005894200000004208080000000000000319240000068c1200000280a90000016304800008c8a84000000000002
  | 7, 4 => 0x8504880000000000040006406200000000908080118324800004a08040000460c920000300829000000000000000000000020000000000001020b1000011505880000031aa400000001210100000000010001a100800000001c202000000000200000000000000002840000c010a400000000a100000000000100000000008000b0244000002840200000000000100098154800000000c2020000012100
  | 7, 5 => 0x800120188000000000002002541220000000030808000045040000408804000045440200001920910000000404404000000000000000000010000c649000000604880000c21824000010016200001b203100000000000040000024202000000000000004051000001610080000000000040000000002000a8201000000000000000409084020000000001000a8201000000001840000000242020045514200
  | 7, 6 => 0x160288000000108202000380a200000000000000054154800000101c400001044020000000000000000000000800030144000035412200000040b1000000203880000ca88040000000000020000c0510000000000004000300440000000121010018205100000952508000000108202000480e2000000c0110000000404404000000000200000481010012a4a10000000000008002c8244000000000002
  | 7, 7 => 0x2322a10000000000008000000000200000811010020a8210000000018404000318240000000000010000000001000062508000000000000004150420000000030808019530480000031824000006406200000000000000000404404006a992400001540a200000000000000184254800000000000200610c12000021284100001802148000000218202000640620000014071000018425480000010aa4000010440200
  | 7, 8 => 0x324a10000000210404000b01c40000364402000000005080800000484000020014400000000000000202801000000600880000000000040006494200001302a90000000204404000000000200364402000000c0b1000018845480000608aa4000020081200000000000100016018800000000000400200812000012807100000c904880000ca8144000000000001000280a900000c105880000000000000000000002
  | 7, 9 => 0x10000000000800050244000000000000003002a9000000005840000050244000000000000000320310000000000008004081c400000000e1010000000000001150388000001024400006005520000192849000000000000000000000040006406200000004208080002048800000b0aa400000000000200032031000009525080000030144000003816200001300910000081018800008a80c4000040500200
  | 7, 10 => 0x1280910000000000000000d08040000001011010000000000000c1048800000121240000100162000001c2010000000000004000001420200000000000021284100000001204040003080400001504020000000070808000000000000000000000016015200003084a900000000184000084a1040000018c12000000c2010000000000008000002c202000008110100000030808000000000800000000020000000001
  | 7, 11 => 0x102091000011504880000001082020001802200003088a90000000000004004a9284000000006101000000000100184454800000c80c4000000101101000b00a90000016048800000001c2020000101101000b00a90000016048800000002c2000000000000000000000080000058404002c0044000000000000000aa201000000a424800002c00440000018162000000000001000c104880000000000020003840200
  | 7, 12 => 0x3008a900000000000040000000000006211520000312609000000000000000c212a400000000000200000000010000002840400c422a40000059092000001c0510000000000008000000000400000000020002a05100000061008000020880400006500620000000000000000000000800ca024400000080e20000000000000000205480000000000000000000000000000000080006028800000002c2020030509200
  | 7, 13 => 0x1000d900880000000142000000081101001004090000084214800000000000000000841010010842900000c105480000002182020000000002001300a9000000003840400000242020000000000000a82a900000004044040082a0840000000000000000c6090000000058404002002440000150552000000000000000d925080000c022a400000008110100000000010000000000800200244000036494200
  | 7, 14 => 0x400000242000006406200000000708080000000008000000c202000000000100000000000000e0588000000000000001010920000000000000010140080000030aa40000000000000000c051000000012040400000000000005815200000324a100000d91008000000000004000180e2000012a4a100000d900880000000000000000081101000040b10000085324800000302c400000180e200
  | 7, 15 => 0x20a2010000002018800000010220200260152000000086080800991008000084a1040000414402000000c20100000d90488000005024400000000e1010010a05100000d9250800000002c200002108520000000000008000204880000000000040000885200000140910000000000008000c8244000000006101000000000000180154800000020a20000000000000000000001000004204000001024400001540e200
  | 7, 16 => 0x3284290000000000008000000000200064942000000c0910000194214800004a8144000030412200000320310000000000000006090a4000000000000000b0011000000a324800000302440000000000020000c0710000115450800000002c202000000a101000000000000095008800008aa2840000304122000000c05100000000000000001192400000649420000000000010000e100800000b0244000010015200
  | 7, 17 => 0x508000080204800006a804400000000e1010002c091000000021040400000000000000000000000aa091000000005840400c012a4000021416200000000000000184454800000d1924000000000000000000000000000000000006080c4000000054100001300a900000d9028800000002c2020003812200000000508080180254800000000c2020026015200000000000100058054800000b0244000003812200
  | 7, 18 => 0x808808004004880000000000000036494200003008a900000002104040000000004006540620000328429000009505880000000142020000084100003108a9000000000000400000000000003909200001920b100001803148000000000004000001610100034609000000605880000c018a40000000000020000c849000001a3048000000000004003540a200000000000000095304800004c0aa4000000000000
  | 7, 19 => 0xc071000018c454800006c80440000000000020002c6a900001804148000000000004000181520000024011000000000000800001082020000012101001084290000000000000000002c20200100122000003420100000001004000042880400000010c10100000000008000010040000000000040001812200000046490000000210404000000000200068402000032a091000005415480000000000040026412200
  | 7, 20 => 0x100000058400000101440000250c920000328829000009510080000000000040060095200000000000000040324800000002420200038152000000000000001183248000000000000000480a2000000c2010000180414800000000000000460c9200
  | 8, 0 => 0xb080000000384000000004200000010010000000000010000021440000000aa200000000000200000000010000000840000000aa2000000006100000000708000000028400000000000000000d5100000000000100000018400000000c2000000081101000006088000000354400000000420000001011000000000000800000384000000182200000010110100000820800000000000000000000000000006100
  | 8, 1 => 0x8a08000000000004000022a2000000016101000006088000000018400000000c2020000095100000008a080000000000080000014200000004010000000000010000010040000002022000000000002000000000100000000000000001c2000000000000000000108000000018400000001c2000000109100000004288000000058400000000000400000000010000009080000000000040000000002000000e100
  | 8, 2 => 0xa8800000021040000000142000000012100000006488000000000000000000c20000000c1100000000000080000000008000000c20000000c9100000000108000000100400000010a2000000081101000002008000000048400000001420000000c1100000004208000000058400000000420000000c1100000000000000000000004000002a200000000e100000000000100000404404000001c2020000000001
  | 8, 3 => 0x848800000010040000000000020000109100000008288000000200400000000c2020000080100000004a08000000058404000018220000000c910000000000008000004840000001aa2000000012100000000a880000000000040000128200000000e100000002008000000000004000002a20000000000000000042080000000000040000024200000001210000000000008000021040400000000020000016100
  | 8, 4 => 0x100000100400000002c2000000081100000004088000000018400000002420000000141000000000000000000484040000080200000000a100000000000080000048400000000000000000141000000000001000004004000000000000000008110100000050800000000000000000000000000101101000000b08000000048400000002c20000000d5100000000b08080000304400000001c2020000000000
  | 8, 5 => 0x1000000384040000024200000001610100000628800000035440000000000040000014100000002a88000000314400000020220200000c910000000000000000001840400002102000000104100000000000080000210404000000000200000000010000000000000000000080000000002000000e100000000308080000410400000000000200000000010000000000000002044000000000004000000a100
  | 8, 6 => 0x708000000048400000021a2000000016101000000000000000210404000000c2000000000001000008a08000000008400000000000200000000020000064880000000000040000014200000008110100000000008000002840400000000020000040100000004208080000038400000010a20000000000000000000000800000000040000082200000005510000000030800000000000800000802000000006100
  | 8, 7 => 0x8000000000400000242000000000000000004a080000000484000000000002000000e100000000a88000000420400000000000200000841000000005080800000000040000000002000000a100000000000080000000000000019220000000000010000005080000000184000000000000000000e1010000001080000001504000000000000000008110100000010800000001840400000000040000054100
  | 8, 8 => 0x8000002c2000000014100000000b080800000184000000000002000000a10000000000000000042440000000000040000105100000000908080000000008000021a20000000c110000000070808000025440000000000000000000002000000308000000434400000021220000000c11000000005080800002104040000024200000000000100000000008000001840400000000000000080100
  | 8, 9 => 0x10000000840000000000000000000000000004a08000000000004000002c2020000080100000000000080000048400000002c20000000c510000000000008000031440000000000020000016100000008a88000000000008000001420200001041000000000000000000000000000000004000000000100000000008000003840000000822000000081100000000000000000048400000002c2000000041100
  | 8, 10 => 0x454400000000c2000000000002000008a880000000000040000108202000001210000000648800000000000800001822000000000002000000508080000430404000000000200000000020000009080000000000000000000004000000a100000002008000000000008000000000000000401000000005080000002104040000004200000001610000000090808000000000800000000020000000002
  | 8, 11 => 0x50808000000840000000aa200000010d100000006088000000000008000000000200000000020000003080000000000080000014200000000a100000000508000000404404000000420000000000010000003080000002044000000004200000000a10000000010800000004840400000000020000000001000000b080000000084000000080200000001610000000030800000000000400000a82000000054100
  | 8, 12 => 0x10800000000000400000000000000016100000000b08000000008400000001c20000000c1100000000308000000104400000000000400000000010000000001000000584000000024202000000e1000000080880000000000080000182200000000000000000030800000002840000000000000000101100000000000100000304400000010220200000c1100000000708080000100400000000c2000000000002
  | 8, 13 => 0x6088000000100400000008020000000061000000000000800003044000000000004000004010000000608800000005840000000000040000094100000000000080000000004000012a200000000a100000004a88000000058400000000000000000021000000000000000004044040000000002000000210000000608800000045040000000142020000000000000000b08000000000004000002c2000000000002
  | 8, 14 => 0x1080000000000040000024200000001210100000000008000000000800001822000000105100000000908000000038400000000000400000811010000082880000000184000000000002000008510000000050800000010040000000000040000115100000000308000000028400000020220200000161000000009080000000084000000024200000000000100000090808000000000800000802000000000001
  | 8, 15 => 0x8408000000000004000001c2020000108100000000000080000058400000000000400000401000000003080800000000040000024200000000a1000000000000800001004000000000004000000e100000000000000000028400000020020000000401000000000001000000084000000182200000001210000000800800000025440000000000000000000001
  | 9, 0 => 0x4000000000200000000000000000000000000000040000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 186 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 186 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1051 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1040 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1051 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 668 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 668 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282361927998641354343032896582844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109664__k11_aux

theorem PEqualNP.Outside.V_meta_109664__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361927998641354343032896582844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361927998641354343032896582844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109664__k11_aux.upper, PEqualNP.Outside.V_meta_109664__k11_aux.lower⟩
