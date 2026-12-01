import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96286__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x135f5f5f337f7f7f135f5f5f337f7f7f135f5f5f337f7f7f135f5f5f337f7f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x333f777f333f777f337f7f7f337f7f7f333f777f333f777f337f7f7f337f7f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f5f5f3f3f7f7f5f5f5f5f7f7f7f7f1f1f5f5f3f3f7f7f5f5f5f5f7f7f7f7f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x11ff55ff33ff77ff33ffffff33ffffff11ff55ff33ff77ff33ffffff33ffffff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x111f555f333f777f135f5f5f337f7f7f111f555f333f777f135f5f5f337f7f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (37, 5), (7, 6), (26, 10), (15, 11), (27, 11), (15, 13), (45, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (23, 21), (53, 21), (23, 22), (30, 22), (26, 24), (27, 25), (30, 28), (31, 29), (61, 29), (37, 33), (39, 35), (37, 36), (39, 38), (45, 41), (58, 42), (47, 43), (59, 43), (45, 44), (47, 46), (62, 46), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (55, 54), (62, 54), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 7, 37, 7, 26, 15, 27, 15, 45, 15, 30, 26, 23, 27, 23, 53, 23, 30, 26, 27, 30, 31, 61, 37, 39, 37, 39, 45, 58, 47, 59, 45, 47, 62, 53, 58, 55, 59, 53, 55, 62, 58, 59, 61, 61, 62]
def r2sG : List Nat := [3, 5, 5, 6, 10, 11, 11, 13, 13, 14, 14, 18, 19, 19, 21, 21, 22, 22, 24, 25, 28, 29, 29, 33, 35, 36, 38, 41, 42, 43, 43, 44, 46, 46, 49, 50, 51, 51, 52, 54, 54, 56, 57, 57, 60, 60]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdce05abb
  | 5, 0 => 0xf61e82b4505226d0
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffff0000ffff0000ff00ff00ff00ff00ffffffff00000000ff000000ff000000cccccccccccccccca0a0a0a0a0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1ae72bb085
  | 6, 0, 0 => 0x1d9ce6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe75ebfcf5ebdcf5efe9f3effff941fff143f2bf87e2ff0ffffff020413f2a507e2c509eedd4fdfbed8d5afe1d3af
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70e19cf1e38c3469e8f1e7fff001ffe003e03f87c07f0fffffe000003e00007c000006edd40cf9e40000060c186
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (26, 10), (15, 11), (27, 11), (75, 11), (15, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (23, 21), (23, 22), (30, 22), (86, 22), (26, 24), (27, 25), (30, 28), (31, 29), (71, 67), (75, 67), (71, 69), (71, 70), (86, 70), (75, 73), (75, 74), (90, 74), (79, 77), (79, 78), (94, 78), (86, 82), (90, 82), (87, 83), (91, 83), (86, 84), (87, 85), (90, 88), (91, 89), (94, 92), (95, 93)]
def r1sG : List Nat := [7, 7, 7, 26, 15, 27, 75, 15, 15, 30, 26, 23, 27, 23, 23, 30, 86, 26, 27, 30, 31, 71, 75, 71, 71, 86, 75, 75, 90, 79, 79, 94, 86, 90, 87, 91, 86, 87, 90, 91, 94, 95]
def r2sG : List Nat := [3, 5, 6, 10, 11, 11, 11, 13, 14, 14, 18, 19, 19, 21, 22, 22, 22, 24, 25, 28, 29, 67, 67, 69, 70, 70, 73, 74, 74, 77, 78, 78, 82, 82, 83, 83, 84, 85, 88, 89, 92, 93]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x61585152
  | 6, 0 => 0xfe90c564dc0183aaa156812683d52acc2045feb61e6d6962
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0ff0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccffff000000000000ffff0000cc00cc0000000000cc00cc00c0c0c0c000000000c0c0c0c0aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0x333333330000000033333333cccccccc00000000000000000000000000000000ffffffffff00ff0000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4861b06486510648651a6948651648517064653106
  | 7, 0, 0 => 0x4865106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x328711851a335e3b9eb97fffffffffffff921ffe28f2bf17a5fe335e3b9eb97ab1b7d1e7dfffffe10040
  | 0, 1 => 0x3ffffe10040000007bfeffcafc5e97f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x33c719871e730e399e38603f6d877df7ff001ffc0000360000de000c301c304ab093d0e3cfffffe00000
  | 0, 1 => 0xfc0927882080fdb600000000007fffffc0fc1e03f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (37, 5), (7, 6), (23, 19), (23, 21), (53, 21), (23, 22), (86, 22), (37, 33), (39, 35), (37, 36), (39, 38), (53, 49), (55, 51), (53, 52), (55, 54), (118, 54), (71, 67), (71, 69), (101, 69), (71, 70), (86, 70), (86, 82), (87, 83), (86, 84), (87, 85), (117, 85), (101, 97), (103, 99), (101, 100), (103, 102), (118, 102), (117, 113), (118, 114), (119, 115), (117, 116), (118, 116)]
def r1sG : List Nat := [7, 7, 37, 7, 23, 23, 53, 23, 86, 37, 39, 37, 39, 53, 55, 53, 55, 118, 71, 71, 101, 71, 86, 86, 87, 86, 87, 117, 101, 103, 101, 103, 118, 117, 118, 119, 117, 118]
def r2sG : List Nat := [3, 5, 5, 6, 19, 21, 21, 22, 22, 33, 35, 36, 38, 49, 51, 52, 54, 54, 67, 69, 69, 70, 70, 82, 83, 84, 85, 85, 97, 99, 100, 102, 102, 113, 114, 115, 116, 116]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1efcb6ab
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff0000ff00ff00ff00ff0000000000000000ff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff000000ff00000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0fc3e1f0fffff80403ff813fe44fffffffffeda7ef55bb6bf4f7fbfff0fc20100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f83e1f0fffff00003ff003fe00c739ee67b8da1e7559928f47199dfe0f800000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(26, 10), (27, 11), (75, 11), (26, 18), (27, 19), (26, 24), (27, 25), (105, 41), (58, 42), (59, 43), (107, 43), (58, 50), (59, 51), (58, 56), (59, 57), (121, 57), (75, 67), (75, 73), (105, 73), (75, 74), (90, 74), (90, 82), (91, 83), (90, 88), (91, 89), (121, 89), (105, 97), (107, 99), (105, 104), (107, 106), (122, 106), (121, 113), (122, 114), (123, 115), (121, 120), (122, 120)]
def r1sG : List Nat := [26, 27, 75, 26, 27, 26, 27, 105, 58, 59, 107, 58, 59, 58, 59, 121, 75, 75, 105, 75, 90, 90, 91, 90, 91, 121, 105, 107, 105, 107, 122, 121, 122, 123, 121, 122]
def r2sG : List Nat := [10, 11, 11, 18, 19, 24, 25, 41, 42, 43, 43, 50, 51, 56, 57, 57, 67, 73, 73, 74, 74, 82, 83, 88, 89, 89, 97, 99, 104, 106, 106, 113, 114, 115, 120, 120]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [135770275449354]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x81d0b0c5
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x234756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6bf4fd6d6fffff8484ffe04ff80fc3f0fb7bfffffffffb69fb7f7f6bf4f8484
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x28f47d6d6fffff0000ffc00ff80f83e0f878c739ee7e7368791f1f28f470000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (37, 5), (7, 6), (26, 10), (15, 11), (27, 11), (75, 11), (15, 13), (45, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (23, 21), (53, 21), (23, 22), (30, 22), (86, 22), (26, 24), (27, 25), (30, 28), (31, 29), (61, 29), (37, 33), (39, 35), (37, 36), (39, 38), (45, 41), (105, 41), (58, 42), (47, 43), (59, 43), (107, 43), (45, 44), (47, 46), (62, 46), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (55, 54), (62, 54), (118, 54), (58, 56), (59, 57), (61, 57), (121, 57), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (101, 69), (71, 70), (86, 70), (75, 73), (105, 73), (75, 74), (90, 74), (79, 77), (109, 77), (79, 78), (94, 78), (86, 82), (90, 82), (87, 83), (91, 83), (86, 84), (87, 85), (117, 85), (90, 88), (91, 89), (121, 89), (94, 92), (95, 93), (125, 93), (101, 97), (105, 97), (103, 99), (107, 99), (101, 100), (103, 102), (118, 102), (105, 104), (107, 106), (122, 106), (109, 108), (111, 110), (126, 110), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 7, 37, 7, 26, 15, 27, 75, 15, 45, 15, 30, 26, 23, 27, 23, 53, 23, 30, 86, 26, 27, 30, 31, 61, 37, 39, 37, 39, 45, 105, 58, 47, 59, 107, 45, 47, 62, 53, 58, 55, 59, 53, 55, 62, 118, 58, 59, 61, 121, 61, 62, 71, 75, 71, 101, 71, 86, 75, 105, 75, 90, 79, 109, 79, 94, 86, 90, 87, 91, 86, 87, 117, 90, 91, 121, 94, 95, 125, 101, 105, 103, 107, 101, 103, 118, 105, 107, 122, 109, 111, 126, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [3, 5, 5, 6, 10, 11, 11, 11, 13, 13, 14, 14, 18, 19, 19, 21, 21, 22, 22, 22, 24, 25, 28, 29, 29, 33, 35, 36, 38, 41, 41, 42, 43, 43, 43, 44, 46, 46, 49, 50, 51, 51, 52, 54, 54, 54, 56, 57, 57, 57, 60, 60, 67, 67, 69, 69, 70, 70, 73, 73, 74, 74, 77, 77, 78, 78, 82, 82, 83, 83, 84, 85, 85, 88, 89, 89, 92, 93, 93, 97, 97, 99, 99, 100, 102, 102, 104, 106, 106, 108, 110, 110, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 5
  | 4 => 28
  | 5 => 217
  | 6 => 682
  | 7 => 1511
  | 8 => 890
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe99890abb7418157b54453eba34db7578e79727f
  | 4, 0 => 0xfd410ee6ebb26b39eb800929e6578698e604bff2e0985254cee578d6c2b7fa51b297bfa6ad64140da9e4cc1b9faeeabb9989afff8dab1349849c05357b1d9201791b552677f036cb7766275569f7a90a5296d766515f5da135addeb32ef645b92ac382bb25bbe5da1188878d01fb73e3
  | 5, 0 => 0x3fc0408e3f5f24033d9c329d3cb549d23bd3d66d3b428b67387f4f4f3849ecce381c538637d26284371ac3bd34eaef5d346c8cc731a332bd312d063f2fa56cca2ee5d1592ebef96b2deda4e42d7f71472d7c81652a306c0b26c38cef2619c10a239f085e216464bd212f2bb320bb917e1f4b28811e8dad061e8702f11e6c95411e0f90991a960e6a17c76bd016e0fa671667de96154bc735130fb70c12f1f93f12883a0e11f641fe102d5024101c57601000143f0fd3c4690f2c2c770e451dba0e3d422b0dce32f00c1b33ce0a75d3bf0a72854d08ad31760756004305bad08904dfed60033baf650287f6ba021f1e5601b603b201a1664a00e85ba8000f27a6
  | 5, 1 => 0x86d459d285cee2f483bffd7380bc31d47f9b78ac7f66c4707eb726947dbc95b87d99f9f37b6ea1af7921999378ce54617709732b765a9c5e721e6b8d70b285896f52f84f6c98228c6c5034066bfad0c56b6ad53c6af5a43768061a2367e964d665625825650f917f613566df60308e405e1e91dd5e15eeb95da0bdb45b90a2165aecea6f5ac262c059f912f459d987fc59d5eb6f59ae081055c287c254f6534c546ae0be542fd668537859a85241a645516dbe7d502a414b4fa00a0f4f77334d4f069e7b4e7568414c938ca04987164d491dbf1d4684280146123fca451b218444ab6c7343e86cf643c16d59439f3263432919a74239f6cc4150284e3ff3b7af
  | 5, 2 => 0xe4386b9de0536d50e0025613df337f47dc7a194edb4ee72dd3977adfd2be982bced6a50fce938c44c7c82dfcc66c1e1cc455eef5c38245e3c2e50e23c2a884cbc25dc020bf7471acbe52d892be3d1145baa657ffba004c3eb81a7d80b5d9432eb4b8b040b35768f6b064bc4aafe2384dae6ae68aad51717cad44f23caaaf30dcaa8de8e3a8f90305a8ba525ca88d3d78a841e1e7a730946da6ece679a38c0e39a2efc291a1c8c549a1966339a11600079ce838ba9c1b1a029b2510859a1cff4b98dada8798c29910984ed5df97a9532695f5df4691915bb690b3d1dc9093591a908971a88cf05f2f8c51fa3e8c13646a8b98fb438ab5382d8a170f47884fb9fc
  | 5, 3 => 0xfe13e759fd676992fca528fdfa8740b4f90158d7f8e372ebf859c193f7d70f50f71d5ecbf608cbaaf5a851def3315c3cf25364a6f05182caf02b68a5eda853d3eccabe7dec86d0ebec59833ceb9b9ddbe80bd08ae6d64778e5a7a175e5892762e50c9fc9
  | 6, 0 => 0x1429c6c113b717c41327056112ad75351285b638125a62d511de605711a6fc2611940027110952791103447f10d8bcd0100f6d040ff891990fc462200f1c2d250edf1c8b0e86e9e30e6ea86c0db757470d342cc50d24151e0caf27f00ca33a210c519db50be2ce9a0bd8e1d20bcdb4ef0bbe98000b7873880b1101b50a813ace0a4630780a0b70bc09c16aa70921e0d40857be650842d06307fa48b907560043062c415b05df2b5f055caddd05588eb2053e0d3205340e90052f85950523065504becb9e048bc25103eb20ac036978fc0324dabc02a3ab16028d44f5026bfcfc0232c59901c8dc9201b603b20177cfe2015eddd100b7a67e00986675006b5191
  | 6, 1 => 0x334a799e332a0bbe327605d632617fcd320c5abe3184fbbf30e0e7fb30d6b87e2f8b62672f37f3a32ee28ba92e6260dd2df040922dd1647a2db2f07e2d853f312d3e9a1c2d1fcd3b2c70f66e2c0753bf2b9d0ab52b758ef82a79f79829d40aa129a60fd026e0597c26c8df9926c59bff2569525f2560f57c24299e5423a203fd237abb5522ae7c9c22668e1622054c6c21812f4c210bfe4720d69ccf20c5e82020c3762420b6f4881fd10bd61ee8e6aa1ea512611e938f971e4a32351e1c74331dffbee61cb529e41c4843fa1c34030e1c1ee80b1be22ef91a8698e419ab51281877447c174bc0ef17466266173d6afc1630ecab1500b0d314602286142c48c9
  | 6, 2 => 0x49c1c1a149b681d1495ab8e049048f0148b84eb1482f96e348097cbe46cd45cf45a9858d44ca1fd94464e5044437975543e86cf64306b93f42c32945428d652e42603ce64229be7a41af55534175f5174157727840cb923d4038a14f402d69573fc4d69e3f9175d83f63c0213ef993e33eb45b913e7e2c5a3e6b22733e66140c3d84e8ff3d83c0b43d47e2d23ceab3e23cdc923c3cbe74aa3c8b37193c4689803c167fb63be8e4c43be53d043b4fc3fb3b1deacf39d65783398b75f93901025c3892229f3831816937e06a2c37d3825537ce543e371193603701c37136f46021367d8b873624cb7135b1d2bc357d1e8034cd80a434353fff341e616633d2efc8
  | 6, 3 => 0x5f7c1ceb5f34145c5f0f5d155f03a2b55ee59cd65ea562f35d9d3d305d98e4a25d5854d35d46ee7d5d3755c95d0340895cbe01795b84eadb5b19c37e5aecdc505ae4c14b5ab6fbef59fd326f59ae081059a2684959792572591270ca58c66fc158714a7058334bc8572c5a17567dd6a05651fbfc555fc6be55457dab54f6534c54d26ea75494117553f487a2531fc1e052fe92ca524bda1851df2dd951c941fd51c60db5513b6a9550f225ed50b1d22d50a5a91b5047f90b5033595b501de3795012e0cb4ff003d74ef134974ed8f3204ea94fd64e652fef4de6dfc34ddbeab54d8665f74d7dc9814c0c39564b0f70554ac7529a4a8424584a45507449d876c9
  | 6, 4 => 0x7596383d75937b49748dea50747a063b74536b557378097b73747542731defed72ffc3e272a5db99728d3149710a738e70bcb20f705893507049e1fb7016a64e6fc7a1626f7048396f6326246ed0e4566e663b296e30d7906d29db4e6c9003916bef9d3e6b988eee6b3a4edd6b2561d86ae0d4686ad00d586a3e1fab6a25fb3c69d4561768e3ab5268d4b7ba683e94c6682f253467fa6b7967bd7f8a67b1d8826780b9ca673903cd672df0d6667b165a666dad14665d6e386603e1ac65fd922665ac470964acbbe56493f8ef6481409a63b58d0b6367cb8c635b4c4c625099666221a26461bdf91960c58aec601ba5865feb2dcf5fd357a15fb2daf85f93c5ed
  | 6, 5 => 0x989ca93a979e54a796ea77269669c7609644fd87957a46b69549d95794935deb93b1ea8692aa31969204bd9a9165413d91481593902ea0858ffa679f8ef8d7d68d0f33738d07e7708cf978fa8cc903768c03d5198bbf90788b72df238980a54c896e1cee890b1a5888730e7888212466881a89a087805d2786d2f4bd8651b4f285ff0cf585cbb8fd85604e34855d856085491ce18537173183f32f108320765c82ee144c82e1c689820e802481ceecbe815ae66e80c95bc57e9016f67e84ab987e2471567df7d5237dad79d37b9fc8197b7d1c777affe4a27a6c490579989ff3790d3fcc78fb6833789afcba7899a597780a20ac776493207665170a75eda4b2
  | 6, 6 => 0xabbeabeeab053593aa973b96aa39f2d8a869beb6a82afba1a80a576ea8085564a7c64957a7accd33a794698fa710a394a6e414e2a6cbdd97a6920d58a667dcdaa641c2b5a5ce5e7ca5761805a44bcc40a3beade3a29d2afba284111aa2777beca2742a01a26fdd4ca251a0b5a2463b48a216b570a1bdea7ca1b1f7eba171eaf3a1652a66a1160007a10172aba0fbd336a0cf39a29fe5e5f49fa954329ef647179e90adeb9e63a4cb9e222a9a9df053e39d8387089d0cda449cf9359d9ceca1889c64cbad9c59c88c9c4832a19c21a42f9bc6810f9b9f81729b2fe1699b2d10229b072dc09afcb24b9aa0f1cd9a44c9cc99e7052f99a0dff7993c197298c29910
  | 6, 7 => 0xbdf096bbbd6c5a53bc7ee91dbb6aea4ebb3bb31fbb1fba67baa657ffba85e7e4b9947c52b96108cfb9114e1bb89e50cab888a12cb842f428b8357866b7907cacb7699a3bb714d437b703740bb6feb5b8b6d231fdb683fe5bb6748690b62581b6b5fca5f6b5f402d2b57ed1cdb438fb65b42a4169b3868ce4b36eb62fb337b4cab31f8657b31709eab2cafe88b23280edb2229a03b1d7270db1c02771b18c1c29b0d3dd4fb09d9ac4b0704765b051d0d6b031ec16af669fbdaef9ccfbaef4aef7aeea001eaea54302ae6ae68aadf4fb33aded6960ade0e5b6adbc7077ada09bdbad51717cad33b8dbacd46765acc0c100ac946251ac1f25baac0dea81abca615b
  | 6, 8 => 0xd3ba6504d34cb5c8d32eb1d3d189386ed12d4ba0d0ffadacd0ac687ad0956575cf999328cf71a7dfcf5a176cce8151f6ce7ecc5ace7e9502ce5b0c7fce17f3b4cdddc5e0cd790409ccf75477ccd3b007cc7e38a6cb912a18cb8f7312cb622145ca4679e8c9b2c66bc9571ff3c908534fc8e1f06cc89099a2c7dace67c7310c68c6c15959c643aa34c62a5cc8c5ea1e79c5d97ef9c4e5632fc47636a5c45b77cac4539c3bc42e481fc3feee56c3e48d00c3d8e4dec3c3e641c332c64ac2472ad9c0ae08e1c088df5dc0746cdac001035dbfe42e3cbfdbab34bfc778efbf7471acbeee50e7bebcfe5cbeb14aacbe74452dbe69f590be3b4c72be2c1636be19b0aa
  | 6, 9 => 0xeebcd37aee95a95fee1d2074ed4f46feed311dcdecc27f6fec13adbbebc128cceb119d07eaec39f0ea47ad40ea332f4cea2a498dea051eb6e9fc8497e9a40040e98acab0e96f6fcfe8bff535e8455317e83b0c22e7777606e74ac9a1e743604fe704dad0e6ebf3dde6d57e53e6d38667e6944a92e6480a45e52c68eae4fc2b69e4dd8484e4d5537be47386c5e403fef4e33b5b89e11cfc08e046c61be02dce15dfb654e3df3b5fcdddc7f723dc1665dddb4ee72ddad4c0ecda2984c2da11434bd9fc3403d8f73860d7d26930d79c2441d77abecdd7798cc5d7202782d6e1763bd6d1eb8ed6953aadd690940ed53e65c3d49d5d01d48ac705d482ef51d4163fdc
  | 6, 10 => 0xff9d705dff985402ff699b5aff6852a1ff612cb2fee24f97fed3f6a6fecafa92fd0527bbfca4cb80fc725af2fc2899dafb8141d6fb43b75ffac1c683fab1e696fa50441ff9fec706f99d7328f95f3d33f93f73b7f8f41420f85050dcf716bd88f653f59af61f97a5f6035f1ef5d69a9ef5800dd2f548fc41f4f36ad0f4becf0af3b28cadf3898e12f3114025f303249ef287f655f23d585df1fb1364f158e577f0a0ad29f05182ca
  | 7, 0 => 0xa2d3a360a10950609f2ad4309c16aa709a313860983d0930959526e093a784209380fd408c240fe08b20ca80891e8b30891d3ec0815ebe50800c97f07f587e907eb0ef10796f16d07441413072f7f9a06eb86ba06e6829306d3b6a906c8143706702c4b06343d89060a6a3f05bbb0bd05adbcb60536eaec052f859504efe59204e6c9e204d96b4b04c274a204bfa9e6046b1fc1046856ed0453278704440cb903fd39d303db3afa03d14905039cc00703652a720307533202f6ee5302dd727602d6b59702a3fdd302941f4d02754faf0253be0a022ff09c01c8dc9201b72d0901a196cd013a6b220127e61400ef0bbb00e3454100ddacaa009a7e6800090fba
  | 7, 1 => 0x134dafd91349a1611348fe6712fdce8012e2719812d31a6712c994d3126630081263fbfd125fbb1712378f8012373fbc122f385d1223746111e6f51911c1248410ffd79210ffcc9c10fb1b5b10e9567310c5f78210138c7f0fc462200f8f7f820f6e90c50f3ad1d20f05392c0ef0887c0ee188240edcc9d10eb046160e87a4800e529aa90e49a5d80e18e35e0e150fb00e03a9630de1f5230d8242e70d384ce40d1cb5990cd022ee0c9430b00c68560c0c63f5740c50b1400c4ce6190c2c40e40bef5bde0bda75390bd3d5030b7620ce0b64a0fd0b54e87e0b39e2650b29201c0b09c8170afd9a700afce0190af51e030a76fb4e0a6e173a0a6cb8d80a35e04f
  | 7, 2 => 0x1cf51ab41cbc460c1cb5d8981caf01861c5e9a9f1c5b8e121c1b4f211bdd026f1bc2a1191bbca6341b56186d1b38c46f1b2430691b10da631b02b2151ad1529c1ac315f51aa030a61a35a33b1a253ef21a11ff4d19cbe71b195bc1fb19352012190a30ae1907c29819011df918c6294d18a97400188c1cfa1866f376184ad0d41802319f17f2add517d4532917c4581e1776e90c173e0bcc16f2233b16d9da4616cc650016a92634169b12751677a176166030cc165ad6cc1631ff961619608b16051377160187df15fee91515f7c4c315e248d115ceaad4154a6e6c152b014d1519fcc514bbbd0314851843147d5c0e141844ef13e77ce413a9910b139e2f78
  | 7, 3 => 0x2773574c2763609f274327e32720cd9e271326f1266eed60265f660f265ca91b264d6d51260ae95125f79ed72586a24925571822254d36b024e73e6624b2019624b1c4202467ca84244f18fe23f4269a23daaaca23981680237cdf752373e6c5236f3e31236d872b2340355e231151c222b6e41b22776461225eb2ef22248e0121fdaa3a21fa416d2190da842183c8252150a8ed213bbbe820f72e7820e6676820e5525020d44a15206a9523205b4efb205479bb2014f6c62006a4c31feae5301fb220f71fab9c821fa05fb21f3b29621efa05621ed7b4ba1e9f6d721e54eed61e419d601dc832921dadbd1f1d69de801d58dc8f1d1043301d0e8a871cfb2570
  | 7, 4 => 0x32a63d72328181fc327987bc31da481c31cb1f3231a02d05315db29d311bb38730ed730b30e893b330c18748309849103096edb6306c7944306b2e7230166e863009ecc83000cc942f9746aa2f89bf642f3605002f2ce4cc2f0fa6db2ecfcbc82eafffa72ea2529b2e93880f2e50538c2e207abc2df7d7e62dd3c0d82d3c4e342d1fbaf02cc663a72c7b711a2c6d3bcb2c21148f2c127b262c12416a2c045f422bdf38f22bb7946e2bac924d2ba9d5592b98791d2b57f9062b4d2cc72b30777a2b18bc0e2b0cc5ec2ae907422ad468722a95d5372a90604b2a6ac1fd2a5c92ff29cea10f29674c8729118cb728e7344627b71d74279ef9052786bf9e2777a741
  | 7, 5 => 0x44046dfa4385edcb433919ac42e5da0542ceb7ce428bfec1421dfd194211d0224211436542085da64154ef524131d7c8412eac1a4128b85840c821be409e094e407aa632405ac4523fa6be6a3f8476fe3f28ddba3f2174683f0ca2f23eeeffc93edb950a3ed24a7c3e37de0c3e377e763defcf583da1925e3d6d90453cbb989d3ca96c023c8907483c5a87423c1464d73be2130d3b76a8443b4d71413b196fa23a87e91e3a41961b3a0d753b39db945139818752390fc9263824da3438095fd837e546ce3771407e376e41e036e9b4de3675ac153647522a3638c40535a6ead73507778334bc5ce2349c32e3347febe2343acb66341521d833c3d3e333153461
  | 7, 6 => 0x5143c95d511d87d05118343551130c5b50db19e95073a8165014689250145d9c500991ba4f794c924f3dc68f4ef4d1a14ef1dbd54ed8f3204e5099754e3b135b4dfdabbe4de173374db4aeb74d68607d4d25200d4d00d1364cbe08404cafc42b4c88e2f34c6ab4684bd606374ba1a81c4b96cca04b90a0c64b8351fa4b12ac744b1014e24b07b1ca4add0e754a4e73654982a83a493c112548eba98648d1af4748c08ba648a7e7ea48a0f85a48a074f048471d1648404e56483e998a482f96e347f4ffc14651ad3f46163cbf45ec0c4145cebaee4537fad145341eb3452decfd452d5b17450f31e644f1f74244c2c22e4496b35f446036eb445677d74439f3b3
  | 7, 7 => 0x5b5bdba75af9b9cd5adb56825aa9b1995a85d80d5a6aa0d55a5319465a25d20559ff8ecd598bd12759775ad4594b88e5593f69f958d65031589dbf2d589a6b2a588dd5fc585c95585850940e580209ed57d5f08357bb222d57ad42b457acf5a357a2c9bc577cac46577b8476575f593c573f40cb572c5a17571c0e9656fee7b256e593b256cf2e8f56b5173b568b717455fc400455e5f96d55cf86e7550ca12754ff352254f6c25454e33bd454941175549072755479fedb54506f0b542b245f5422da8c5406adf353fbc784531b31dc52e892b3529265b7527b25bd5270229c525e8cb15205269551e7ab6751df2dd951dcdb1f51d60f3151b5014851463b79
  | 7, 8 => 0x64e7d4c564e4a61b64cfb05664b776ef64b2fce36481409a645d12ab63f73fc663e67dd563b6f5eb639f37af6367cb8c632d2c4362ef15ce62d71b1062d1bbfe62ccf2c4625c6f016224449161e984d561e0bb6b61c4ca09619f7ec061818e6c617bcd0261535a3d60fd27c860ad96c660504ce8604f06f76035d27e602d75d85fe8db155fd85cd25fc674655fbd65735f8fb3395f57bf115f389fa25f34145c5ef28c9d5eb47f765e7a70745e542e935e37f9b75e20b17e5e1180a65e0a55745e0501665dc327435daac39f5d6411ef5d36a2cb5d2738d75d239d705cfc016d5c8581a55c09abb45bcfa0de5bc1c96e5bc0aead5b8c72155b73dee65b6f4006
  | 7, 9 => 0x6dc7a5076da6d6bc6d80bd476d36b9356d2b2e476d19ce1b6cc162bf6c8a5b1b6c566ef36c3e369f6c0a5ce26bb2e8026b952bdd6b7f01cc6b5cf52f6b4f15b66b47c2456b1e7f486b07e0e56af397156ac05b686a92bb126a91573a6a890d676a5d6d8d6a3876ee6a33f91d6985103f697f52fd697c603069721440694e0eda6937a9b7690ff04369026d6f68e44eaa68e1589868cf74db68a79956687a415c686eb7e9683d7d3d6810395f67ed811d67cdcc3e67a27639677e6710677dc5ce677801c76769073667608054673f4c2866b227d9669b509e66394330660b6b3d65fd922665a3f96a65977d33658cbf666546fc19653b971b6502293765005a2e
  | 7, 10 => 0x77fee5ad77af1fef779110357787a4287756b3d077410ab17713c9a176c462f176ba1dcf76b23ea37671a3b07654765275fa884c75f2054475f169c575eb62dc75ddd2ff75ae762f75097a7574e82d5474e708f174c7a4bc74933dfd7480cfe87477b3817453cdce7451a682740882087403e97c73fcfc2473f94fba7318b35072cc7d5d72bce2ca72945f9f722f1a607209003b71d572e1719c77ad7199e6aa7192c7e2718965417181445e715feca8715367b171520d2f713614777105e4f170ff8aad70c409cc70bcb20f70988420708c04e070555895704b997270303bef6fc74e8e6fab7eb66f3a71526f0d31046ed561f26eca2b486df643806dcfd0f9
  | 7, 11 => 0x8159c9f081229049805cd3f88056f254804ea881802d20f97fc9207b7fb9bcc77fa338027f76231e7f6d7a037f5612df7f480f877ef84a7c7ebe6d957ea6f3b27ea3b0187e7dbe367e4e82577e1cc0b37e1b46aa7e0913087e01dd267dd5cc1f7dc6b32f7d9d1b4f7d8b7ba37d6d98b07d65569f7d4c2e8a7d4766787d475ee27d44022a7c7db3d37c6adb857c674eb07bfdb00e7b96f3bd7b8018167b6994847b6057077b4e07a07b35e3317afbbd3f7a8c90b57a53fadb7a44a22f7a2cbe5179e783ce79e3608579da40517959983a795538f87949205a7911f3f078ea451d78b4b0e878a844b578a3fc39789757187842c007782a9b98781e80ad78028833
  | 7, 12 => 0x8d025f3b8ce629d58cd964bb8cab94bd8c5bedf68c53eb798bc053af8b54bfd38b2e630f8b081fd78af201d28aefe2778aa121158a89fc3c8a5419ef8a4cfa5a89c1a69789a4f14a89630fd88952466988dc4f8288d96443885e78c28850a225884a06e787ef607b87e6404787697680875bae16871607bc8704c49786d66d4286c8e14d86c2390086abbf85868e905286815118867f2035860a47fc85ce54ab85afed3885604e34851cae3584e66f248497ac068494ef12846045eb843a5722842dd7e28406884283e9d2f583b5fb248395fa12838348b983631c428323c835831cc39282af60f18224bef181ab1ba081a78428819816828176ce89815aa91a
  | 7, 13 => 0x97b68f5e979656a29741d43a97332aa097332a1497033c9d96ef91a796ec295d9677aed4965133f396442825961fefa2960d161495e2bbb095a3c70c953bbe38953208b394b35c5a949cb6d394694b32944ae95793f1ae7e93abb4bb938c4e499386c38593837ae89334d6a19250cf149240c041922cbfed92165aca91e1bce691c34b289165413d91499f6e913362cd911c6d919113a2ba90fb7e4b90f0952e90eb1afc90e931e490e666e590df167590be14bf905ab3109058e341903fded290279d5b90128e138ff38e718ff1716e8fb1966e8f0d92708ed2743a8e40b9f28e0bc07a8de8c3408da15e9c8d8fe6d58d8956d08d6a1a8a8d44168d8d368192
  | 7, 14 => 0xa34e79b3a2d4b0bba2859d92a27a91eba2623871a22a07cba1a99967a19495eaa17fdd7ea13bc272a138ccf9a127f717a11191f4a0eb77cfa0d8e4b1a07fb997a05e0750a0311dc49fc969229fba5a509fb4150f9f2dd7079ef5815a9ee8402f9ed64f459ed036119eb96a409ea3254f9e68d2269e6756eb9e36c5729dede79d9d9b23e89d693aad9d5503c29d3e83f39d1992669d024ded9ce9e0779cc06a8a9c542b6c9c3bf7589bfd82819bdb2aef9bc6810f9bc40be19bab27c59b42c2fa9b14c1819b0985389af3de949a5746929a0e4acd99916a719982f66d99705d8a996006bc9951b599993a630599141fcd98b731ef988b170a98825a89986019e5
  | 7, 15 => 0xad7ae20ead560d8bad55c482ad2d1798ace3602bacdc3607acd46765acbd1471ac9d4b7eac954e47ac72258eac5bd2c7ac52b293ac34a959ac19b92eabe58abcabdf8a4cababab5fab96faafab117aa0ab09c4e0aaf141e4aac844c7aa806085aa1d5a1caa0b4670a9c2b3cea9c19100a9b74998a99fe822a999d69aa9872644a92d13a9a92a36fba9197eaea8e39f53a872fa8ea8564541a84c7657a8116d74a7accd33a7a34756a7732e94a6f7308ba6c8dad4a6b70739a667dcdaa659c14ca658f42ca5e29343a5c85307a5c41861a5b9fecea5b70c88a54dd430a4e76e44a4d55030a4d32d8aa450281ba40dcb03a3d0fcc8a3cc07efa39daa41a365a10e
  | 7, 16 => 0xb6eb3bb9b6e288a1b6e1b6ceb6c3b0efb678c9cab6748690b6595b28b62f9bfdb621bc84b61c64edb5f18713b5f12616b57ff56ab57b5149b55bb435b53668ecb4e154a2b496adb4b4876615b471c202b4466311b40f1e9bb3aefa91b3727b49b3269d65b2f597e3b2df2d80b2ad4939b2943e0cb2506c9cb2115aa0b1a72306b1a20a3eb18c1c29b18082f6b17be717b15a116fb157398bb11e3baab07dc9feb0747da8b0669e2fb0616476b03607c1b01b55ccb0121dedb0115fe1aff01394afa095e0af9f05ecaf7cfdf1af7c2f46af5c0aa0af489187af476e04af44ccefaf153b88af0a6e30af061307aec08c48ae322b3fae1cc239ade0e5b6adc0bf04
  | 7, 17 => 0xbf5ecde3bf5a0d45bf588837bf2e94b3bf1717e6be8e421abe6e1875be642babbe592a73be3b8251be2a3a58bde1f5c5bddf65dabdbf2d1ebda6d551bda0264dbd809219bd6c5a53bd67066dbd5d6366bd482c64bd2f0dafbd186823bd166e26bccc8c31bcc14702bc7f32a7bc58932abc53f60abc2d3522bbd88bbfbb93a124bb754ed7bb7307edbb4a68a0bb45dfa5bb396065bb215143bb2066aabae5cfe9bade83e6ba7e2584ba76e784ba3d9ccfba23c616b99cdd83b99c0d32b97e3405b957553bb94fde4eb94cd0e8b8ba0526b8a39f05b89a4bd5b8160f6db7df36a2b7c941e8b7ad1ebbb7abe818b7a1f54db78e29f2b77a1789b75a3104b720f2d4
  | 7, 18 => 0xc87f1780c870bce5c836a769c827f614c7f4ba67c7d6f5bac7846e85c76498eec750cd93c73a6870c71fac89c71c7c11c7144e4bc6f8c57cc6d4cfb4c66feddcc6444f42c63a18c2c639282cc60eeba9c5d9fc4ec5c6048cc56630fac5328735c526a1a9c506b13dc4f5769bc4d6d259c4cb2b35c45af3f8c3e25d53c3cdb157c3a53f24c376a307c34268e2c31b5f9cc31862f6c2dfd697c2d18c7bc2babcf3c21c33c4c213b17fc2040f55c1f928aac1ef4465c1e6d52bc1d4f210c18ecd98c18604b2c14fac5fc1275bc5c11cb510c11c134cc11baa46c07bc497c0584cebc047c27ec0372149c03691f8c01ca8dfbffec577bfb78c9abf6b8354bf633981
  | 7, 19 => 0xd4a9e9a7d4a27a0dd4a25d6ad4504f38d40d082cd3b13f3bd39b3615d37ddc32d32eb1d3d2f4a8c9d2ddf8bbd2cb83f4d2c617f7d2a0df49d275bea4d2693482d25e9e0ad24a5d1ed2086ec1d1e92d5cd1d9204fd1a91410d1a54692d148a853d1154594d0e9ff66d0b43239d02833bad0100f4bcf407144cf0cfdf0cf007eb0ceb9b6ddce860bb7ce7c4248ce6b3115ce0d0bd6cde3e09fcd679067cd5cbc76cd53c50ccd200707cd1745c4ccf1b150cc6abd50cc581a54cbf53717cbedf5bbcb52895bcb241b8dcb214f4fcafc0406cad7f4ddca9d12e7ca1a41e2c9ba467cc9987fe4c951df9bc945605bc93d5f71c8f17151c8ec387fc8bc9a67c8a872ed
  | 7, 20 => 0xe441dd62e3e7be8ae3cfabcde39da491e392bed3e36d6b55e2a5312be2989782e1ed1569e14cbadce14c3107e123dac1e09d8ff7e0512291dfff387fdf0e1470de3ee5e9dda7b50cdd61d515dd4a099fdcf6b38cdc9f5b07dc3ecb7bdc2a033fdc185a64dbef145fdbe5db33dbd14329dbc8d306dbbbd8b2db8b9fa6db6cb036db5596eadabfdaa2da89dfb6da3ff864da24950bda208f12d9ee5505d9ec8cf9d9c529f5d994136ed97d8e5bd938fa87d90803fcd8c02ba6d85bfd9ed7bdbfb5d7a57b10d7a4bd93d74b9fccd7444a92d71006a7d6ecf6dfd6bf9d92d6aa6eaed692fa7dd685bb76d63ff00fd633f60ad602856fd600ba5dd588a82dd4f474f5
  | 7, 21 => 0xf0804fb8f05a6807f05182caf04f7f43f0377462efef039fef175c6ceec88b3fee5d2287ee5c41c7ee47db79ee232b98ee0fcaf2ee0badebedb4ffc6edb1d2a7ed8889f2ed27ed70ed0aba31ec9e99b0ec951fcaec3b2581eb1c1147eafa1bbcea86bbddea4b9a0fea2eda7aea2c7e8aea0168f0e9d2a346e9c6fc6ce9a2dcdfe8e6e5c5e8cbda98e877d9dde822b4cee80cb49ee7dad2e7e7bf7392e7aedb2ee7725e9ee759c6e4e7053d06e6f19e3ce6cb2dc4e6af2bc3e6a74c72e681093ae622398fe6175e38e6036a68e5f53b92e5d3c32de5abbc3ae5a1bc77e575d4bfe5714e56e53bde67e4d4099de4d3fea7e4cb9d88e4c98a1ce4b71896e4a60b9b
  | 7, 22 => 0xf8bcc184f8a3bf3ef88df6f2f88a6de2f87696f6f8534844f82ee9e9f8181159f7c3fa0df7aedcd5f78c4f27f787684bf75b0d17f75b0221f72cb833f71c100cf6d45b30f6d24ef4f66ec204f64efb5ff641b8e4f61f97a5f5edb246f5b5b326f57a1a31f574474bf54800abf50fedf3f4f8763ff4eaee5df4cab5a1f4a87c20f494a606f494866af47c8197f47418e3f42646baf3e928d1f39b430ff364dfb9f33ec79ef329fba9f30df582f30b243bf2f2ec4cf2d4cebaf2840f3ff264f621f25ce390f2467e6df19ff405f19517eaf1910b3ef180fe26f1809651f1661e0bf13444dff11a2d8bf0efa983f0c94cbff0b53a11f0af8180f0a30987f0a0ad29
  | 7, 23 => 0xffd52eb8ffc7040aff7ee44bff727da8fec228fbfe702171fe4105c2fe3ef408fe1fd6cefdce518cfd9c6aa0fd747648fd0dc856fd0d7f4dfcef2995fcdcbdeafc699d43fc29e059fbaa49f4fb5af1a9fb3a3c78fb3a3182fb35be29fb33ed66faa06856fa87ee04fa7b3f14fa7ade33fa6d2ca9fa61d661fa4fa4bffa4df165fa244f61f9fec706f9f4c989f9c40c91f94cd436f8f41420f8df86c4
  | 8, 0 => 0x10cf47f7100673930fe9e8020fd78a7a0fc3b1df0f582ba20f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e9f1ec40e529aa90ddd45c70dcb36fc0dac57240d3268a60c773f860c5d09e50c51f0e90c0d30c80bfe0a830a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a1fa6d609de22d109bf261d08f35af20833f0810803676207f587e907c4f17b078c2302074f616d072f7f9a06f173f906d3b6a9069910f8068a02260674480d053879fc050b2bb104dcbd2404d9263804c06354046b1fc104277fc20424380103f7cd47037eba8d030b9f2e02c61e3b02aad2c5029f3d0301dbcf08011ae94c00e34df100ddf2a300cfb35b00274461
  | 8, 1 => 0x2617efd525d8f385254a64ef25050bbd24ebbc0224582c84237cdf752337f35b231e9d21224ab559216d09fe211ed87820e0c95520d44a15209f6777204ed0fe20413c611f598dcd1e3e88b51dc9027c1d941fde1d29cf891cf51ab41cca14431cb620801c92f1f71c4f9d401c4e46341c429a3b1bfa5e071b7a5e6c1afe2ed51ad1529c1a7c3e521a69146e19cec22119adf713191da05119056fde18d249fc17c60b0317beeb921795e89716f2233b164ca5c7164c2c8e15ecdf7b154a6e6c1526407d14e4c63814a557e013e77ce413e03d4013b9b29913741cbf136e7e0313172ba7127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc
  | 8, 2 => 0x35ec885b35d682b235c8138a35758c3a353ad8eb351f28e734d4c7a5348622d63415ef493380ffa732f7a626326090e2321af598320ae77e31e4c1ee31cd2cc231a90883316461b030f503c130ef0df93096edb630620b182fa0f73f2f5549492f1c316e2efa42272ee480802ecb0af82e8161812e5ad0f42e591a172e4d59812dc2dfc42dbc729b2d8fa4172d85324f2c87fdc02c07c3d52bdf38f22b7606152b1fd4852b0cc5ec2adb030f2aa9980d2a92cbe42a4383fa2a23fcd82a134ad929bd37e2299e18fb298a64c9292cd5a028e43b1e28d33cda28c93b4a28c8137f2866c5e2281f543527b71d74279ef9052770017726f7bebc263c19f42629e4ba
  | 8, 3 => 0x4999d4f84982a83a48812873482f96e347aa86504747e7a84732c7a14729fcca4719203d46f57085467d24f346710d20466ebc01465f8381462e36a1460f732745ec0c414575e0da4553225e454ab35b4518904744e8ce4a44bce07c44a1f912447cadc94328eb01426ce242422334834210a9cf41bedf38416b83fa41579f7d4129e34b4127055141063c8740c7e70740bb7374405ac452404f1c0b404bf1993f6bf1183f3c68383ef803273ea9d6383e70b6583e699f703d7fd0903d4653de3cecc7523c5a87423bef7fd43b76a8443acd677c3ac2405438e1339038b5980338a6debf379bce5137839df3375cae673758d8c136703f8936650291360b2631
  | 8, 4 => 0x5e7a70745e76f40d5e46c38d5e10b92b5df314645dc327435d220a4f5cf92bd15cdd937c5c8529465c4f4d0e5c09abb45b642e405b104e755b0571925abc8ed05a85d80d5a659f515a3189ca5a1e39ba59caac2f58afec9558789281586cdc5d5843cc1457071c3856e4d51856cab36255eec6f455ca6f1f55b56957555817c9550d56fc547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052c7434052c2d7205288adbf51e8ca4851dcdb1f5146eedb50a5f51e4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984dfdabbe4d8b8bdc4d582e4a4c976bcf4c3c1ed24c2370244c197ce34beff0934b8bd0864b68370a4a3e1242
  | 8, 5 => 0x6fb267426fab7eb66efb5b9c6def1a866ddf9bf86ddf391b6dd35ccc6d9071996cf810de6ccba2d86c6fb5386c3fb0cc6c2af9786be59fe46bdfc9916ba28d866aad1ab56aa6156169c6793a69a020e969982383698745fb68cac95767f4ec4c67c3833567a27639676d939b670c27f966a00faf668492776673a3f3666135b46627b9f165a3f96a658d4dec6589e6d0650d0185640b0b216400e06063f73fc663edca6b63c0dad363bac07e632cf8986311418362a8761e6298b1d1627e9f376256236e623d59bb61c4ca0961aab76f619f7ec0611f4c9560e2837260de9ed75fe8db155faa0f485f8fb3395f4adbd55f0a0a0c5f0070025ed814615ec4e522
  | 8, 6 => 0x7e29b6107e29734e7df89e587dbe67387d7af2fe7c5139427be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b1e6e777b0689127b0410d47ae5581c7a72d5957a4a86af7a0189a879eed83c79eac4a4796de2c7792f20ee792ebd06789c2ad678328dd4781bbe8877410ab17703944876f5200b76cecb9a769239d8763302ef7610422375df2cbd75ae762f75a3384475799391754c8a71748f851c744b2fc67433b9e773f5bfea73f2d57473ed845973d6544573c806ee739aba4d7304fa8a72f0848b723112c2722f1a607218c70f7215f5c871a9fb34716e180b712eded370c409cc709007b36ffad12e6ff842d26fe72bac
  | 8, 7 => 0x8f7e85b78f7e68f48f4f54978ed83cbc8dec59b18dcdc0d78dbb17a38d8d8c8c8cf9d90f8cf5db518cbc55858c564a1f8c18df7f8bfe1f158bf9ac1f8bd5dd3d8b44b64e8af104c38abc432d8a80765f8a5c00318a59084f898adeb0891d8b73890870db887fc3178836d176878f7c00878bfb77873abcfc86ca8c49869920c38679d8ee863e8dca85e9baae85d2e5c485ac8cf98552cf1784c9034d84a4eb0984833e2e847d64f584554d6184515c6283f51b858379858d82912c53826e7464825646de81825f16815d8ac980f8674380bf2f2980761e008059a2527fd0a08c7f85e4ba7f3ab4d37f3218677f07cb617eb1fcf27e66cd0b7e4d01797e439ce0
  | 8, 8 => 0xa27a0fbea22ad984a12f5f8ea1227608a11191f4a0cdf1f5a09bac11a01ea369a011c4b79ff6a0259fdffdca9f7083209ea809f79e3da5289e172e6f9ddc40279d99e6009d88b8ae9d5b548d9d4346a79cc887c49cbba7049c702a6a9c2db8489ae7d3fc9ac5a49b9a24df759a1babf09a1ae87b99f3538199e605dd9980045f9930107f98a02c339856c76d980b97869796ee87978a38e597628b17971b78fa96d0746a96bfd52d966a7ec49615928f95a5e40295243218950296509417f10293ef512a93b48d94936e5d7d92eddded92e0a5cc92b76c1d925f47ca9253cff492251e769208a00d916cbbed913ca0a890bdf75290bb5efa9016997d8fac2484
  | 8, 9 => 0xb6e81122b6b87180b588d7b8b54ee1f2b5416367b398956eb34f9867b2f317fab2eae545b2b63c12b29d1a79b1c03c6db12b8a76b0e519a9b03aa971afe6373aafb0ccd5af0a6e30adeac070adda541dad3efc7bad2b887faceab540acdaefa1ac857047ac72258eac5812f4ac0707d9ac040c56ac03c689aba938e9aba72f48ab623f55aaf8f363aaab0016aaaa1b96aa913bfaaa3ca0caaa179779a9dcb0daa9769521a9244f92a9167427a8f87ef0a8721e14a854886da850758ba8249728a7d6ccb2a7a34756a7325707a6c36e48a6b70739a69ea38aa68278cea667dcdaa641cd3da5979a20a4dee54fa4bc5e18a3bc95ada390573ea31aba40a2dc573e
  | 8, 10 => 0xc749d4ecc73a6870c6a0e381c6961c3bc5abd254c584ead5c5734682c4fea445c4f7e234c4c3a943c401c7bcc3cac511c35c2706c31a71ffc2e67cfec2838668c267a10bc25b793ec23db30dc1da9248c1c961a3c1c7c6d9c1a17268c10e3cb7c0b1d38bc05ae385c01f313fbfa8dadbbf50d252bf203be4beaa9bedbe46a967be3cff8dbe33af47be2a3a58be137c31bdadf2e6bd29a123bd248dbdbceb6dddbcde6e47bc61b383bbe65413bbc66a2abb45dfa5bb31b7f4baf6b536ba7e2584ba6a3759ba6412eaba5dd02cba1e598aba193071b9eb58bbb9c254c7b9a197a3b94a71c2b917cd8fb8a6039ab87c35b6b7f3667ab7df36a2b777c4cfb7304f88
  | 8, 11 => 0xdc75c01fdc73032bdb9cc1d4db9571fcdb78bcafdb22e5a3db1f1e4fdb1011a3da3e4308da3bba91d9859841d980a4dad92f797bd8bf007fd8a058a1d83ae811d7a73494d76b586dd7575791d744e4e4d6d9413cd6755d41d64a1258d5a17579d57b2f68d54d50f2d4289873d4029aa7d3803890d3261dd9d303e22ad2ef6187d2cc32a8d292fa8ed29025d1d18f0176d170931fd1273473d0cad57cd0a58c92cfe6e6c3cf7e006acf539ec1cf1ff9efcf1e1ca8cea2770acdffa32ecd75390ecd3d5fe9cd087d4bccec44c4cc2fba9bcbf8a2e1cbc2a3a1cb9ed109cb56f0a8caa8a944ca247a61c95f5877c9142890c88e04d1c7bf2e41c7b2b977c78e6c5a
  | 8, 12 => 0xf09436cef08bbb4af023cf4befef039fef8f5aa1ef602a22ef56e089ef463ff4ee9ef714ee40ed3bed4cb68ced407379ec02065ceb9a0147eb6e52dfea52f08fe9c11186e9b0e5b2e98519f3e955a311e943487be93f53c7e815afe5e7f0a22ce7b68715e7b46f4be7a23e5ee7919837e7484ecae682d354e646e807e61bc707e5b9d19ce5b3348ae5439b84e4ee52bee48b24f7e3db6be9e2b31bb3e2ae8a03e2699555e1daa23be145aa89e0d02450e052c65fe04b7191dffc3c88dff6d8e6dfdf8bdfdfb9ecf3df7e4a35df752a01df632782df40a40bdf333469deea97d0ded08536ddcd7784dd8e0151dd836026dd75a262dd2676c2dcdb46dbdcae7700
  | 8, 13 => 0xfea82cddfe45f0f3fe1aa226fe02d276fdcbb131fdae81a5fd95197efd1bfcc8fcfd74c7fcdcbdeafc959272fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb5af1a9fb443382fb43b527faea3f8cfad91c3efaa33a0cfa8ae9a3fa3b72c5f9cf5244f886cad6f7705476f6b4635ef6b1a46cf5fca222f5d284e5f57c753df50052a3f4ea3e47f4d53b27f4a87c20f43ab31cf4062968f3b5d1abf3a65cd3f39e0f8af3481209f2d80fa1f2d2750bf2d1f2adf2b86089f2721ab8f2355aabf19d3487f1551f9cf12fc9b2f11ca230f110d2ecf0fd7c3cf0c94cbff0a30987
  | 9, 0 => 0xfe45f0f3fbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c73a6870c56e85b2be137c31b777c4cfb46c7d36b398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00cc000000cc000000eeeeaaaacccc8888aaaaaaaa88888888ff00ff00ff00ff00ff00ff00ff00ff00eeeeaaaacccc8888cccc0000cccc0000f0f0f0f0f0f0f0f0a0a0a0a080808080fff0fff0fff0fff0f0f0f0f0f0f0f0f0cccc0000cccc0000cc000000cc000000aaaaaaaa88888888aaaaaaaa88888888
  | 0, 1 => 0xffff0000ffff0000ff000000ff000000ccccccccccccccccccccccccccccccccfff0fff0fff0fff0ff00ff00ff00ff00cccc0000cccc0000cccc0000cccc0000aaaaaaaa88888888a0a0a0a080808080fff0fff0ccc0ccc0f0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffff000f000f000f000cc000000cc000000cc000000cc000000ffccff00ffccff000000000000000000ffffffffccccccccffffffffcccccccceeeeaaaaeeeeaaaacccc0000cccc0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 3 => 0xffffffffffffffff8888000088880000ffffffffffffffffcccc0000cccc0000fff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffffff00000000ffffffff00000000fff0aaa0fff0aaa0ff00a000ff00a000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffccccccccf0f0f0f0c0c0c0c0ffffffffccccccccaaaaaaaa88888888
  | 0, 4 => 0xff00ff00ff00ff000000000000000000eeeeeeeeccccccccececececccccccccf0f0f0f0f0f0f0f00000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00ffffffffffffffffaaaaaaaa88888888eeeeaaaacccc8888eeeeaaaacccc8888
  | 0, 5 => 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0ffffffffffffffff0000000000000000a0a0a0a080808080a0a0a0a080808080fafafafaf8f8f8f80000000000000000aaaaaaaa888888880000000000000000cccc8888cccc8888cccc8080cccc8080cccc0000cccc00000000000000000000ffffffffffffffffff00ff00ff00ff00
  | 0, 6 => 0xeeeeaaaaeeeeaaaa0000000000000000fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f00000000000000000ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0feeee0000cccc0000cccc0000cccc000000ff00ff00ff00ff00ff00ff00ff00ffffffffffcccccccc0000000000000000ee00ee00cc00cc00ee00ee00cc00cc00
  | 0, 7 => 0xff00ff00cc00cc00ff00ff00cc00cc33333333333333333333333333333333ffffffffffffffffa0a0a0a080808080ffffaaaaffffaaaa0000000000000000000f000f000f000f0f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00ff00cc00cc00ff00ff00cc00cc003333ffff3333ffff3333ffff3333ffff
  | 0, 8 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ff00ff00ee00ee00ff00ff00ee00ee000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c88880000888800008888000088880000eeeeeeeecccccccc0000000000000000ee00aa00ee00aa00ee00aa00ee00aa00aaaaaaaa00000000aaaaaaaa00000000
  | 0, 9 => 0xaa00aa0088008800aa00aa0088008800ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc00000000000000000000000000000000ffffffffccccccccaaaaaaaa00000000a0a0a0a000000000ffffffffffffffff0000000033333333ffa0ffa0cc80cc80ffa0ffa0cc80cc80fafafafac8c8c8c8fafafafac8c8c8c8
  | 0, 10 => 0x88888888888888888888888888888888e0e0a0a0c0c08080e0e0a0a0c0c0808055555555777777775555555577777777f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c000ff00ff33ff33ff00ff00ff33ff33ffff00ff00ff00ff00ff00ff00cc00cc00ecec0000ecec0000ecec0000ecec0000ffaaffaaff88ff88ffaaffaaff88ff88
  | 0, 11 => 0xffffffffffffffffaaaaaaaaaaaaaaaaff000000ff000000ff000000ff000000ffffff00ffffff000000000000000000ffa0ffa0ff80ff80ffa0ffa0ff80ff80ffffffff00000000f0f0f0f000000000aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0eeeeeeeeeeeeeeee0000000000000000ffccff00ffccff00ffccff00ffccff00
  | 0, 12 => 0xfff00000fff00000fff00000fff00000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ff00ff00ff00ff00ff000000ff000000ffff0000ffff000000000000000000000000ffff0000ffff00ffffff00fffffff000f000f000f000f000f000f000f0000f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3faaaaaaaa88888888a8a8a8a888888888
  | 0, 13 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a055555555555555555f5f5f5f5f5f5f5fccc00000ccc00000ccc00000ccc00000ffffaaaaffffaaaaffffa0a0ffffa0a0fff0fff000000000f0f0f0f000000000ecec0000cccc0000ecec0000cccc0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0c0c00000c0c00000c0c00000c0c00000
  | 0, 14 => 0xfff0fff0fff0fff00000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffffffffcc000000cc000000fffffffffcfcfcfc0000000000000000fafafafafafafafa0000000000000000fafafafaf8f8f8f8fafafafaf8f8f8f8ffffffffffccffcc0000000000000000aaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 0, 15 => 0x33333333fffffffffffffffff0f0a0a0f0f08080f0f0a0a0f0f08080ff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaa88888888aaaaaaaa80808080ffffffffffffcccc0000000000000000aaa0aaa088808880aaa0aaa088808880ff00ff00ff00cc00ff00ff00ff00cc00ee00ee00ee00ee00ee00ee00ee00ee00
  | 1, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaa88888888ececa0a0cccc8080ececa0a0cccc8080aaa8aaa888888888aaa8aaa88888888800000000ffffffff00000000ffffffffaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ff00aa00ff00aa00ff00aa00ff00aa00aaaaaaaa88808880aaaaaaaa88808880eeaaaaaacc888888eeaaaaaacc888888
  | 1, 1 => 0xffff0000ffff0000ffff0000ffffffffffffffffffffa0a0a0a0a0a0a0a0ececa0a0ececa0a0ececa0a0ececa0a0fff00000fff00000ff000000ff000000ffaaffaacc88cc88ffaaffaacc88cc88aa00aa00aa00aa00aa00aa00aa00aa00ffffffffcccccccca0a0a0a080808080000f000f000f000f00ff00ff00ff00ff
  | 1, 2 => 0xee00aa00cc008800ee00aa00cc008800cc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffcc0000000000000000cccc8888cccc8888cccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaaaaaaaa0000000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 1, 3 => 0xeeeeaaaacccc88880000000000000000ffffffffeeeeeeee000000000000000055555555555555555555555555555555cccc8080cccc8080cccc8080cccc8080ff00ff00fc00fc00ff00ff00fc00fc00e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0eeee0000eeee0000cccc0000cccc0000fff0fff0fff0fff0ffa0ffa0ffa0ffa0
  | 1, 4 => 0xffffffff88888888ffffffff8888888800000000333333330000000033333333ff00aa00ff008800ff00aa00ff008800fff0fff000000000fff0fff000000000ffffaaaaffff88880000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 1, 5 => 0xaaaa000088880000aaaa00008888000000000000777777770000000077777777ffffffffffff0000ffffffffffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000cccc0000ffff0000cccc0000ffffffffddddddddffffffffddddddddaaaa0000aaaa0000aaaa0000aaaa0000cc33cc33cc33cc33cc33cc33cc33cc33
  | 1, 6 => 0xffff0000ffcc0000ffff0000ffcc0000ffffffffccc0ccc0ffffffffccc0ccc0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceeeeeeeecccccccceeeeeeeeccccccccffffffff0000ccccffffffff0000cccc000000000000000000ff00ff00ff00ffffffffffccccccccffffffffc0c0c0c0ffffaaaaffff8888ffffaaaaffff8888
  | 1, 7 => 0xfff0fff0fff0fff0a0a0a0a0a0a0a0a0ffffffffffffffffffff0000ffff00003333ffff0000cccc3333ffff0000cccc11111111333333331111111133333333eeeeaaaacccc0000eeeeaaaacccc000033330000333300003333000033330000eeeeeeeeeeeeeeeeccccccccccccccccfafafafafafafafafafafafafafafafa
  | 1, 8 => 0xeeee0000eeee0000eeee0000eeee0000ccccc0c0ccccc0c0ccccc0c0ccccc0c03333cccc3333cccc3333cccc3333cccca5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fefefefeccccccccfefefefecccccccc00000000000000000f0f0f0f0f0f0f0fffffffffccccccccfcfcfcfccccccccceeeeeeee00000000eeeeeeee00000000
  | 1, 9 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffff0000ffff00000000ffff0000ffffffffffffffffffffffffffff00000000ffff3333ffff3333ffff3333ffff33330000cccc0000cccc0000cccc0000cccc00000000222222220000000022222222aa55aa55aa55aa55aa55aa55aa55aa55
  | 1, 10 => 0xffcc0000ffcc0000ffcc0000ffcc0000ffeeffeeccccccccffeeffeeccccccccfaf0faf0faf0faf00000000000000000ffffaaaacccc8888ffffaaaacccc8888ffffaaaa00000000ffffaaaa00000000cccc8888cccc8888cccc8888cccc8888ffffffffffffffffffffffffccccccccffffffffcccccccceeeeeeeecccccccc
  | 1, 11 => 0xf00ff00ff00ff00ff00ff00ff00ff00fffffaaaaffffaaaaffffaaaaffffaaaafffcfffcccccccccfffcfffccccccccccccc0000ffff3333cccc0000ffff3333f0f0f0f0f0f0f0f0f000f000f000f0000000ffff0000cccc0000ffff0000cccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 12 => 0xffffccccffffccccffffccccffffccccffff0000ffff0000cccc0000cccc0000ffffffffcccc0000ffffffffcccc0000eeeeaaaa00000000eeeeaaaa00000000cccccccccccccccccccc0000cccc0000fffffffffcfcfcfcfffffffffcfcfcfcffffffffcccc8888ffffffffcccc8888ececececccccccccececececcccccccc
  | 1, 13 => 0xccccffffccccffffccccffffccccffffcccc3333cccc3333cccc3333cccc3333ffffffffffccffccffffffffffccffcc000000ff000000ffffffffffffffffffffffffffffffffffcccccccccccccccceeee0000cccc0000eeee0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888ff00ff00ff00ff00f000f000f000f000
  | 1, 14 => 0xffffffff00000000aaaaaaaa00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0faaaaaaaaaaaaaaaa5555555555555555fcfc0000fcfc0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fff0ff00fff0ff000000000000000000aaaaaaaa88880000aaaaaaaa88880000fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 15 => 0xffff0000eeee0000ffff0000eeee000077777777777777777777777777777777cccccc00cccccc00cccccc00cccccc00ffffffffeeeeeeeeffffffffeeeeeeee00000000000000000fff0fff0fff0fff5555aaaa5555aaaa5555aaaa5555aaaaffff3333cccc0000ffff3333cccc0000ffff0000ffff0000ffff0000cccc0000
  | 2, 0 => 0xffccffccffccffccffccffccffccffcc0000ffff3333ffff0000ffff3333ffffffffff00ffffff00ffffff00ffffff00cccccccccccccccc3333333333333333ffffa0a0ffff8080ffffa0a0ffff8080f0f00000f0f00000f0f00000f0f00000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3000f000f000f000f000f000f000f000f
  | 2, 1 => 0xffffffffff00ff00ffffffffff00ff0099999999999999999999999999999999ffff0000ffff3333ffff0000ffff3333cccccccccccc0000cccccccccccc000066666666666666666666666666666666ff00ff00ff00ff0000ff00ff00ff00ffaaaaaaaaaaaaaaaa888888888888888855555555444444445555555544444444
  | 2, 2 => 0x505050505050505ffffffffffffffffffffaaaaffff8888ffff0000ffff0000ffff0000fcfc0000ffff0000fcfc0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffccccccccffffffff88888888fffff0f0fffff0f0fffff0f0fffff0f0ffffffffaaaaaaaaffffffffaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 3 => 0xfff0fff0fff0fff0f000f000f000f000ffffeeeeccccccccffffeeeecccccccc00ff00ff00ff00ff00ffffff00fffffffafafafa00000000fafafafa00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ececececececececececececececececff0000ffff0000ffff0000ffff0000ffffffffffc8c8c8c8ffffffffc8c8c8c8
  | 2, 4 => 0xffffffffffffffff5500550055005500000000003333333300000000ffffffffeeeeeeeeccccccccccccccccccccccccaaaa5555aaaa5555aaaa5555aaaa5555ffffaaaaffffaaaaffff0000ffff0000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffffffffcc88cc88ffffffffcc88cc88ffffffffffffccccffffffffffffcccc
  | 2, 5 => 0x44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffff55555555ffffffff00000000ffff2222ffff2222ffff2222ffff22220f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccccccccccc8888cccccccccccc8888aaaaaaaa88888888aaaaaaaa0000000033333333000000003333333300000000
  | 2, 6 => 0xffffffff88880000ffffffff88880000ffffffff55555555ffffffff55555555f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff00aa00ff00aa00ff000000ff000000555055505550555055505550555055500033ffff0033ffff0033ffff0033ffff3333ffff000000003333ffff00000000dddddddddddddddddddddddddddddddd
  | 2, 7 => 0xcccccccccccccccc8888888888888888bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222aaaaaaaaaaaaaaaaaaaa0000aaaa0000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffffffffccccccccffffffff00000000aaa0aaa000000000aaa0aaa000000000ffffffffcc00cc00ffffffffcc00cc00
  | 2, 8 => 0xffffffff44444444ffffffff44444444ffffffffc0c00000ffffffffc0c00000aa88aa88aa88aa88aa88aa88aa88aa88ffffffffffffffff3030303030303030000000003333ffff000000003333ffffffffffff00000000ffffffff55555555cccccccccccccccccccc8888cccc8888f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
  | 2, 9 => 0xffff3333ffff3333ffff0000ffff0000050505050505050505050505050505051111ffff1111ffff1111ffff1111ffff5555ffff5555ffff5555ffff5555ffff005f005f005f005f005f005f005f005ff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f00000000000000000ffccffccffccffcc
  | 2, 10 => 0x11111111111111111111111111111111ccccccccccccccccccc0ccc0ccc0ccc0ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ffff0000ffff0000fff00000fff00000ff30ff30ff30ff30ff30ff30ff30ff30ffffffff0c0c0c0cffffffff0c0c0c0cffffffffffffffffff000000ff000000
  | 2, 11 => 0x5555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffffffffff1111111111111111aaaaffffaaaaffff0000ffff0000ffffcccccccc88888888cccccccc88888888ccccccc0ccccccc0ccccccc0ccccccc0ffffffff11111111ffffffff11111111
  | 2, 12 => 0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100000000aaaaaaaa00000000aaaaaaaaaaaaaaaa80808080aaaaaaaa808080800303030303030303030303030303030300005f5f00005f5f00005f5f00005f5fdddd0000dddd0000dddd0000dddd0000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0fff0ff00fff0ff00fff0ff00fff0ff00
  | 2, 13 => 0xcccccccccccccccccccccccc00000000ffff0000fff00000ffff0000fff000000000fcfc0000fcfc0000fcfc0000fcfcc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffcc0000ffcc0000cccc0000cccc0000ffffffffffffffff555555555555555555555555555555550000000000000000ffffffffffffffff0033003300330033
  | 2, 14 => 0xbbbbbbbb00000000bbbbbbbb00000000cccccccccccccccccc88cc88cc88cc88ffffffff00000000ffffffffccccccccffffffffffffffff000f000f000f000f00003333000033330000333300003333ffff0000ffff0000fcfc0000fcfc0000ffff1111ffff1111ffff1111ffff111100000000000000005555555555555555
  | 2, 15 => 0xffffffff00000000aaaaaaaafcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffff000f000fffffffff000f000fffffffffffffffff00aa00aa00aa00aaeeeecccceeeecccceeeecccceeeeccccfffc0000fffc0000fffc0000fffc00000000ffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000
  | 3, 0 => 0x55005500550055005500550055005500aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffa0ffa000000000ffa0ffa0000000000303ffff0303ffff0303ffff0303ffff000000000000000033333333333333330000000000000000ffffaaaaffffaaaaff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300
  | 3, 1 => 0xff55ff55ff55ff550000000000000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ff11ff11ff11ff11ff11ff11ff11ff11ffff3030ffff3030ffff3030ffff3030ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0ff55ff55ff55ff55ff55ff55ff55ff55
  | 3, 2 => 0xffff333300000000ffff33330000000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ffffffff00cc00ccffffffff00cc00cc00000000fff0fff000000000fff0fff0ff550000ff550000ff550000ff550000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55
  | 3, 3 => 0xffccccccffccccccffccccccffccccccffff00aaffff00aaffff00aaffff00aaffffffff55005500ffffffff55005500fccc0000fccc0000fccc0000fccc000000000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0ffffccccffffccccccccccccccccccccffffffff50505050ffffffff50505050
  | 3, 4 => 0xeeaaeeaacc00cc00eeaaeeaacc00cc00ffffffffffffffff000000ff000000ffff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff0303ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffff0505050505050505333322223333222233332222333322220000fff00000fff00000fff00000fff0
  | 3, 5 => 0xcccccccccc00cc00cccccccccc00cc00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaffcfc0000fcfc0000cccc0000cccc0000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ccccc8c8ccccc8c8ccccc8c8ccccc8c8fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 3, 6 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5cccccccceeeeeeeecccccccceeeeeeeeffff0000ffff0000eeee0000eeee0000ffcc0000ffcc0000ff000000ff000000ffff0000ffff0000ffff3333ffff3333cc88cc88cc88cc88cc88cc88cc88cc88ffc00000ffc00000ffc00000ffc00000ffff0000ffff0000ffaa0000ffaa0000
  | 3, 7 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffff0000f0f00000f0f0ff33ff3300000000ff33ff330000000033337777333377773333777733337777ccccccccc0c0c0c0ccccccccc0c0c0c0ffffaaaaffffaaaaaaaaaaaaaaaaaaaafffa0000fffa0000fffa0000fffa0000fafafafafafafafaf0f0f0f0f0f0f0f0
  | 3, 8 => 0xcccccc88cccccc88cccccc88cccccc88ffffffff55550000ffffffff5555000000000000ffffffff00000000f0f0f0f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa000000000fafafafa00000000fafafafaaaaaffff00000000aaaaffff0000000000330033003300330033003300330033aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 3, 9 => 0x5555000055550000ffff0000ffffccccccccccc0ccc0ccccccccccc0ccc0faf0faf0faf0faf0faf0faf0faf0faf00000eeee0000eeee0000eeee0000eeeeffffff00ffffff00ff00ff00ff00ff00ffff0033ffff0033ffff0033ffff0033eecc0000eecc0000eecc0000eecc0000a0a0ffffa0a0ffffa0a0ffffa0a0ffff
  | 3, 10 => 0xffaaffaa00000000ffaaffaaffffffff00005555ffffffff0000555555555555555555555050505050505050ccccddddccccddddccccddddccccdddd0000000000000000fff0fff0fff0fff0000000ff000000ff000000ff000000ffaaaaaaaa88008800aaaaaaaa88008800ffff000fffff000fffff000fffff000f
  | 3, 11 => 0xffffffffcccc0000ffffffff00000000ffffffff05050505ffffffff05050505ff00ff00ff00ff00ff00ffffff00ffffaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaafcfcccccfcfcccccfcfcccccfcfccccc22222222000000002222222200000000ffffffffccccccccffffffffcccc0000
  | 3, 12 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffff0000ffff0000cc000000cc000000ffffffffcc000000ffffffffcc000000fefe0000fefe0000fefe0000fefe0000ffffffffcccccc00ffffffffcccccc00fcf00000fcf00000fcf00000fcf00000ffffffff000000003333333300000000000000003f3f3f3f000000003f3f3f3f
  | 3, 13 => 0xffff0000ffff0000ffcc0000ffcc0000ffffffffffffffff0000555500005555ffffffffccccc0c0ffffffffccccc0c0ffff3300ffff3300ffff3300ffff33000000000000000000fafafafafafafafa0000ffcc0000ffcc0000ffcc0000ffcc0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eccccccccccccccccccccc0c0ccccc0c0
  | 3, 14 => 0xf3f3f3f300000000f3f3f3f30000000000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00ff000000ff0000ffffffffccccccccffffffffcc00cc00ffffffff00000000a0a0a0a000000000ffffffff00000000ffffffff0f0f0f0ff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050
  | 3, 15 => 0xffffffff00550055ffffffff0055005500000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff00ee00ee00ee00ee00ee00ee00ee00ee555f555f555f555f555f555f555f555f0000000000000000ffffff00ffffff0000000000ffffaaaa00000000ffffaaaa
  | 4, 0 => 0x550055005500550055005500550055333f333f333f333f333f333f333f333f0000000033ff33ff0000000033ff33ff0000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff33333333ffffffff3333333300000000eeeeeeee00000000eeeeeeeeccccccccccccccccc0c0c0c0c0c0c0c0
  | 4, 1 => 0xaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8eeeeeeeeccccccccaaaaaaaa00000000ffffffffffffffff333333333333333333333333333333330000000000000000ffff8888ffff8888ffff8888ffff88880f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0acccfcccfcccfcccfcccfcccfcccfcccf0000000000000000eeeeeeeeeeeeeeee
  | 4, 2 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccceecceecceecceecceecceecceecceecc00aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa0000000000000000005f5f5f5f5f5f5f5fffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 4, 3 => 0xffffffffff000000ffffffffff000000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f800000000555555550000000055555555000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f00000000000000000cccccccccccccccc
  | 4, 4 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 4, 5 => 0xffff0000ff000000ffff0000ff0000000000000000000000aaaaaaaaaaaaaaaaffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000f0f0f0f0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa000000000000000000ffff0000ffff0000ffaa0000ffaa0000ffaa0000ffaa0000
  | 4, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaffff0000ffff0000f0f00000f0f00000000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0
  | 4, 7 => 0xff000000ff000000ff000000ff0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffff
  | 4, 8 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa0f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ffff000000000000ffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000
  | 4, 9 => 0xffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaa
  | 4, 10 => 0xfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafa0000000000000000ff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00cc
  | 4, 11 => 0xfcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c000ff00ff00ff00ff0000000000000000ffffff00ffffff00ffff0000ffff0000
  | 4, 12 => 0xffff0000ffff0000aaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888ffffffff0000ffffffffffff0000fffffafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00
  | 4, 13 => 0xf000f000f000f000f000f000f000f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0
  | 4, 14 => 0xfffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaafffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00ffaaff00ffaaff00ffaaff00ffaaff00
  | 4, 15 => 0xffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xd0300b302801024c0801c0630140400cc02004003
  | 4, 0, 0 => 0x140c02c2540342403000408c0208800401408010214014080801f401408078064074150300940701b0381a403419030094014080441840480801c1740581503000403c0a038094020140001340480504410403c02038004
  | 4, 0, 1 => 0x140c0b42c40140c00c2b40a00a030094048020040940480d0301a40700d0a81a4020070002940a0020300040200100027408c0a08809408c0d0981a408c0d0380b4
  | 5, 0, 0 => 0xe80c024320c54050200c0003c50700f038090ed412020010242750d4390200c001423034190380950143a030000b9439020000e02e501408030000dd4050d80c0002e501419030090954350140c000345070230340e069405020330002e50200c000320c54300bc0c0242e5
  | 5, 0, 1 => 0x14080300004d4120a0020300950d4390e80c0254051200c11c2e50e446030090b94450200c0002e50e43a024380b9405030001102e501408080430b9405020000e03150142f030091094081040c0002e503c0203809101408030000fc2e50700f008090f94050200c0003d5
  | 5, 0, 2 => 0x200c154320b94051500c0243150200c000530b9405020010002e508c1d0540e0254520200c0002e50480801c090a540f0200e00027501408144000b94500200c13c2e508c081380013544c014080300050143a024380c54230340e0684b501408030001294490200c0242e5
  | 5, 0, 3 => 0x140803000175412014080445f50142403000095408030070002e5178080380017543a0300914c2e517008030000b94230345b0381a5014080300007d41c03c020385a50140803000165458020140002e508c300bc570b94051580c0002e50140c000100b9405020040002e5
  | 5, 0, 4 => 0x3c021ac0e02540503009184315014081a8000b9439030000d02e5014691a0000b941c19c1503866503408030000b94650200e0006450d4050200c155408030000c82e508c0d0900e00141c0080e02463505862030000b9439030091842e501408030600b9405020550e02e5
  | 5, 0, 5 => 0xe80c000320b94051c80c0b42e501408030001c541203c0203809508c050981a095435014080300050140c000340c5405020000e02e50e408030700b94051bc0c0002e5070230340e1b94230340e1001a5070230341a0f94050206d0002e508c050380b09541c1b00d0381a5
  | 5, 0, 6 => 0x1446030000b94790200c0002e50200c138000b94050e8000e02e50e43a030090c54050e80c02474502078030000b94050200c000775070020380102541c0340e0301a50142f030000b9412014081d81f501408030750014390200c00031501408030001d14050200c000735
  | 5, 0, 7 => 0x48160540c0254050200c2042e50140c154340b9405020800302e51fc050200c0014051f80c0002e51f408030000b94050200c1f02e5048080500904d4051500c0002e501408030001ed4230a00203800501408030000b14050200c1e82e501408030060b94350143a030005
  | 5, 0, 8 => 0x2030030000b9405030000d02e501408030550c5405020860002e5048050301a0954050201e00029501408030850b941c0140e044105070050a81a09547f0143a03009503c02038092114390200c1542e507462030090b94050e80c20c2e504805030471cd4820200c0002e5
  | 5, 0, 9 => 0x1408234000b94050200c00042508c080880009d408000380c82e50700d2300e06948b0200c2282e5014080540c0014050200c024895070230381a2214230140e00c2b508c280280e0254390200c0002e501408030870c541208c0d0381a50140c000610b94050080c0002e5
  | 5, 0, 10 => 0x70230549319941c03c020380950d405020000e14120140c0409250143a030090c54650200c0002e50e43a030000b94052440c0002e5070080380705d4230140e0b42c501490030000b941c0340e0688f50e43a030090b94050200c0003150d408030000c94050200c0008e5
  | 5, 0, 11 => 0x1408270000b949b0200c0002e50149a030000b94050200c00095504823008220254050200c1542e501408264000b941c08c980381a50701603c0e0694230340e06884502097030000b9423020960009550143a030000c54050200c0842b50140a030090b9405020940002e5
  | 5, 0, 12 => 0x14a2030000b94052840c0002e501408044000b94050e80c1542e501408030000b94a00200c0002e526c3a030090b94050200c0009f5014080300027940c000340c82e50e43a0309d0b94050300000c2e50a0080300009d4050206d2042e50480d0900c02542305815038005
  | 5, 0, 13 => 0x50200c060925014000e0340b941c03c020389d529408030000b94232901524c095014080300028d412014080781750143a0309d0c54050200c02c2e5
  | 6, 0, 0 => 0x70821bc0e2a42e608c050380918431607023020a80242e6070230140e1b825608c280080e024846048390200c0002e6048050200c0248e6048050208d0242e608c050384006825629c050200c0242e60001c08c0d0381a50200c024322982e6070230141a0f8256070232600e040926048230202202427604808024380c82e6
  | 6, 0, 1 => 0x8c051bc0e0002e62ac08038000c82e6014080380c0002e6070050380c11c7362b4050200c0002e6048052400c0242e62b0050200e0002e6000050e80c0002e52ac05020000f82e6070160540e0300962a8050200c0242e60e4080380023c2e6070230381a0c8256048050200c1c02e6048050200c0243160d4120200c024326
  | 6, 0, 2 => 0x48050200c00031608c082d03015c2e608c052d0570d02e6048052440c0242e608ca4188930242e608c050e8000f82e62cc05020090e02e6070230080e024b2601408024000e02e62c4050200c0242e608c05038000d03162c0050200e2bc2e601408030092b82e629c050200c0002e607008030000c82e608c390200e1c02e6
  | 6, 0, 3 => 0x14082d05723c2e608c050200e0007462d8050200c0242e60e43a0380923c2e601408024382982e6014b50200c0002e6048650200c0242e608c050200e000736014080380023c3160d4050200c02400608c3a038000c82e608c051c80e0b42e608c050200e000716048390e80c0242e60d4230140803800601408030002bc2e6
  | 6, 0, 4 => 0x8c050200e0007760d4050200c0002e601408030092f02e6048050e80c02431607005020000e02e6014082ec0c15c2e604805020940242e608c05020002e82e608c05020b90002e608c050bc0e0002e6048052e00c11c2e60d4050200c024a660d41201408024386070050380c0682562dc050200e0002e608c390200e000316
  | 6, 0, 5 => 0x70230140e024bf608c790200e0002e608c080384e0002e62f8050200e00064608c390e80e02431608c050e80e0247460d41c014080300060143a0380c0002e60700f0200e27427601408038092f42e60d4ab014080380060143a0380923c31608c05020b415c426014080300011c2e6048230209602495608c081e00e0002e6
  | 6, 0, 6 => 0x160050200c0002e608c050200e0002c608c050200e1e82e6070230140e3102e6014c30200c0242e604805020990242e608c0503840040926070230340e024c2607023014100f8926014390200c0002e60d4230143a03800608c08030000c82e608c051180e0002e6014c10200c0242e6014083000c15c2e608c05020220002e6
  | 6, 0, 7 => 0x700f020090f827632c050200e0002e601408038003282e622c050200c0242e601408030093242e608c051500e0002e60702803c02038096070230200e3202e601408030002a42e608c050200e0007b6014080800c0242e60140831c4015c2e608c05020c60002e6048050309d0d02e607005020093142e607023038100c8926
  | 6, 0, 8 => 0x14080800c0002e60489b0200c0242e6048052680c0242e608c05020000e02e608c0d0905b038096048050200c024956070050200e024cd6330050200c0002e60705e0200e2745d6048390200c2742e61fc230140803800608c051f80e0002e608c7d0200e0002e6014390e80c0242e603c080380910027608c050200e1f02e6
  | 6, 0, 9 => 0x350050200c0242e634c05020d22a42e6070050380c0409260482305815038096048050200c1542e6344050200c0243160d423014080300061f408030092982e6048050209c0242e6014083400c0242e608c050200e2042e6014082d00c0002e6048050200c33c2e608c05038550d02e6070230140e33892601408030000d02e6
  | 6, 0, 10 => 0x48050200c27431608c390200e1542e608c1d1880e0242e6048050200c21c2e607065020d20242e608c050e80e20c2e6014480200c0242e6048230140e11c736070650200e274646014080385523c2e6014080300015c2e629c050200c2742e6048280200c0242760140c100570d02e607023034240389d608c820200e0002e6
  | 6, 0, 11 => 0x2ac050200e3602e608c080003e0c82e635c050200e0002e60705e020090f85d6358050200c0242e6048050200c0242e6048a00200c0242e60700503c080381a607023058280381a6070230140e11cd56048050200c0249e60480c024340c82e600008030000c82e51fc230143a038096070050202a0242e62a8050200c2742e6
  | 6, 0, 12 => 0x1408348402a42e607023014db0381a608c080c00e0002e608c05038000d02e60e4080e80c0242e608c050200e154316048052880c0242e601408038003682e6048052840c0242e601408030092f42e6048230140e06825604805020110242e6070050200c3602e6014083640c0002e608c082d04e0242e617808038091005d6
  | 6, 0, 13 => 0x374050200c0242e6014080380023c2e6070050384723c736194080380910064608c050200e21c31607065020090f8646048050200c0002e601408038dc0242e608c0d0900e02440608c05038001842e607023034240243e6070160540e0248f608c05020572f02e60700f0200e02477608c050080e0002e60140c024000d02e6
  | 6, 0, 14 => 0x14080e80c024316070671880e1982e60d4120140c024346000350140803000508c050200e02489601408030000f82e60702337c0e0242e604808030090c83160e408030090002e6378050200c0002e608c390200e0002e6048050200c1982e60140c024342982e629c08030090c82e604805024380d02e600005020000e02e5
  | 6, 0, 15 => 0xd423014080003e6048050e80c0242e608c050200e000426014080305f0002e62ac05038000d02e60e408030092982e601408030680002e604839020090e02e60200e030000c82e608c8b0200e2282e6384050200c0242e608c0502015038006048050200c024376070230080e088096048050d80c0242e608c05020e00002e6
  | 6, 1, 0 => 0x48050200c0243c601408030090003160700d0900e03009608c390e80e0242e6388050200c0002e608c050200e0003160d4230200e0003260d4120e408030096070230581524c0960a0050200c0002e608c050200e0008e6014080640c0242e607005030000d02e6070050381a23c2560700f00808038096070231e0a215c2e6
  | 6, 1, 1 => 0x4805020090e0316048050e80c0002e604805020092f42e6070390200c0002e6070650200e0243c6048081040c0242e6070080380918c27604808030090fc2e6394050200c0002e62ac390200e0002e6014083900c15c2e608c052400e0002e629c05020090e02e608c05020e30002e608c05020930002e608c05020b415c2e6
  | 6, 1, 2 => 0x14082d0ea15c2e601408030403a42e608c160540e024846014082d00c2742e601408038000e02e608c390e80e0002e6048450200c0242e60700f020e803809608c052440e0002e60143a0380023c2e601408030000b86460d4a701408030096014080300929831604805030091102e639c050200c0002e601408038e60002e6
  | 6, 1, 3 => 0x3b4390200c0242e6070390e80c0242e62ac390e80e0242e6070050200c000316048230140e040926070230a0020389d62ac050200e0003160d4050200e0300062d8050206d0242e608c05038472107363b01c17808038096388050e80c0242e608c050e80e02431601408030000b831608c05020eb0004d608c650200e0002e6
  | 6, 1, 4 => 0x3c0050200c0002e60480f0200e0242760143a030090b831608c05030000d02e604805020510242e6014083bc0023c2e608c050e80e00031608c050200e0842b6048230204e0244d608c050280e0242e607005020ee0242e60484c0140803009601408030000b82b6070050200e078176048050200c0244a6048050200c024136
  | 6, 1, 5 => 0x70230a0020243e6048080300914c2e6048050200c2742e604805020010242e60700803807024646020b4030090c82e608c390200c0002e601408030f115c2e6070230a00e0243b632c05020000f82e6048520200c0242e6070050e80c024316014080300023c2e62ac050e80e024316014083700c0242e608c050381a210256
  | 6, 1, 6 => 0x70230140e0401a608c05038f7040926070053d80e0242e604858020140242e60700f038090d027601408030000b82960702301408038f560700803801024276344050200c0002e604805030090402e6014f40200e0002e601408030f30002e6070050381023c92607023034050381a608c280080e0244060705e0200e024f26
  | 6, 1, 7 => 0x350050200e2a42e6048050200c0245d62f8050200c0002e608c9b0200e0002e6014082d0090e02e6048050900c02425608c050200e00095604808030070242e60485e0200e0245d601408030091542e6014082d0e60242e608c050200e1542e608c390e80c0242e608c050200c000316048050200c0241f6048050200c024596
  | 6, 1, 8 => 0x48050e80c2742e601408030001542e63f0050200c0002e6070230580e024fb604808030090c82e60482303424038096014240200c0002e601408030000e02e6048161880c0242e60d405020b4030096070050200e3e82e63e4050200e0242e604805020dc0242e6070280080e0300963e0050200e0002e600005030000d02e5
  | 6, 1, 9 => 0x4839030090d02e6000390200c0002e50140f0200e0002e6048051a4680242e601408030cf2982e601408030000b892608c05020fd0002e60145e0200c0002e608c050003e0d02e6058050200c0002e608c050380000c2e60480d0200c0242e608c050e80c02431608c05020d20002e6048650200e02464608c280200e000276
  | 6, 1, 10 => 0x8ca00200e0002e6070080380702429604808030000c82e6014080003e23c2e608c9b0e80e0242e608c050200e0009e6014b40bc0c0242e6070050200c1542e6070230900e02488608c0e000340c82e60702303c0203809601408030002282e60140831c0e0002e60705e038090d05d608c390e80e2742e62ac050200e1542e6
  | 6, 1, 11 => 0x8c052840e0002e607065038090d06463fc050200e0002e629c05030090d02e608c050e80e1542e60200e0003223c2e62cc050200c0242e6048050206d0242e60700d2302403809601408030090002e6014080e80c0002e608c05020b43f82e608c39020000f82e608c050381021092608c052d4f30002e608c050200e0002e6
  | 6, 1, 12 => 0x14084080c0002e6070230a0020385a6000390e80c0242e507023015010242e608c050e80e27431601408030092982e6070230540e02500604805030090d0316000050200c00031508c050200e02c2e604805020090e02e6140050200c0002e607023034240381a608c052880e0002e6048051bc0c0242e6014080300013c2e6
  | 6, 1, 13 => 0x8c05020000f83164145e0200e0002e60483a030090c82e60140e030000d02e601408024382f42e6048050200c02471607023014080250460d41201408030096070230581503866608ca50200e0002e603c0803809210276014f4020b40242e6014083a80e0002e60700d0900e0248f608c050200e000a3640c050200e0002e6
  | 6, 1, 14 => 0x8c05020260682e6048050200c4202e6414050200c0002e608c08038000c831608d07020960002e604805020000e02e62ac050200e0002e608c300bc0e0242e6048050200c1d4096048390200c024316048050200c02474608c390e8090f82e608c050200e06092601408038004182e6048050200c024736014a1030092982e6
  | 6, 1, 15 => 0xd4050200e0008f608c050e80e0002e601408300c715c2e6014083ac0c0002e60d41201408030006014081880c0002e6000050e80c0243150e4080380c0002e608c082d0570c82e6070230200e0250a6070230340e0241a608c050640e02425608c05020bb15c2e608c05020b44242e60d4230140e00034601408030002982e6
  | 6, 2, 0 => 0x1408030960002e60d4230e40803800608c050e8090f831607023014084382e6048081e00c0242e601408030210002e6048050200c0247760001c03c02038095434050200e0002e608c050210c0002e60143a030090002e6070230140842c2e6070050200e0445f601408030000b827608c050200c1542e6014081d80c0002e6
  | 6, 2, 1 => 0x14080380c00031608c050bc0e02442617808038092105d608c08038000fc2e608c280086b0380960143a030092982e6048790200c0242e608c050200e0003d608c3a038090c8316048080304e0242e601408030140002e608c050200e0003c6048050e8090e02e6049100200c2282e643c050200c0002e6014690200c0002e6
  | 6, 2, 2 => 0xd4230e43a0380962ac050e80e0002e608c051200e11c2e608c05020ef0002e608c391180e0242e601408030000b84d6448054080e0002e608c450200e0002e6444050200c0002e601408030000c82e6014082d00c15c2e608c05038001102e601408030090602e60d4120143a0300960e43a0380c0242e6048051180c0242e6
  | 6, 2, 3 => 0x454050200e0002e6048051500c0242e608c050200c0002e6014080300010c2e6070230140e025146048050200c0247b6048230a00203809644c050200c0242e641c050200c0002e619408038092106460d423014082d05763b4050200c0002e608c050381a12c256070050e80c0002e60701603c2403809608c0d0900e024846
  | 6, 2, 4 => 0x448050200c0002e6048080309d0c82e601408030000b42e60705e0200e02413608c500200e13c2e61fc120140803009601408030403f82e608c052d02f15c2e613023014080380060487d0200c0242e607023188931982e6048050200c20c2e608c050200e0004a6014720200c0002e608c490200e0242e60143a0380c024316
  | 6, 2, 5 => 0x1408030002742e608c051500e024316070280080e0248f608c080380014c2e62ac050200c0002e608c05020550f82e608c520200e0002e6048820200c0242e607023058150389d607005020760381f6458050200e0002e60140803009128a66000050200c1542e52c0050200c0002e6020b40c00c0242e6014b4030090d02e6
  | 6, 2, 6 => 0x8c054700e11c736048050201e024296014b80200c0002e608c05020b446c2e608c0516c0e06825608c162901503809608c050211a0002e608c05038000402e6071190200e0242e6460050200c0242e645c1c08c05038476074050200c0242e6070230140e0687760701619c15038096048050200c3602e608c08038550c82e6
  | 6, 2, 7 => 0xd412014080309d608c5c0200e0002e6070050202a0682e6480050200c0002e608c050200e000596070230591f038096048050200c17c926478050200c0242e6014080309d2982e60700803809474646014082d00c02442608c050e80c0002e619c050200e0002e6048050209d0e02e63e405020090f82e60200c100570c82e6
  | 6, 2, 8 => 0x1408030000b825608c050200e0005d607023014470f873604805021220302e6484050200c0242e6014080380c1542e608c050900e000256048050200c0682e608c160540e02440604805030091842e6048050200c05c2e607023058150243e6048050080c0242e608c3a0380914c2e604805030090d02e6000050200c0002e5
  | 6, 2, 9 => 0x48c050200e0002e608c0d0200e0002e608c05020932042e60200c024000c82e60d4230140803855601408100570e02e604805030000d02e608c08038000c82e6048050207610c2e607023038470c873608c161880e0002e6048390200c0242e608c39038091842e6440050200c0002e608c050384011c73608c05020000f82e6
  | 6, 2, 10 => 0x8c39038000d02e601408370092982e60d4050200c1005760706c0140e068256014080780c0002e608c05021250002e6070050200e4902e604805020150300960140e0003423c2e60700803814024136
  | 7, 0, 0 => 0x70230a00e0243409dc1c2b0050200e2742e70001c19408038091918123fc050200e0242e708c050200e025290b9c230140e025280d02e7000a701408030090b9823014240380910025707023014080389d49dc00070230342403809608c050200e025260b9c1c014080380923c95707023014240243e095c1c08c050200e3602e708c05020d9038000b9c120200e0243223c2e7
  | 7, 0, 1 => 0x4b423014080389d0b9c050200e030093c42e7070230900e02432095c230e4080e80e0242e7070050200e0309d0b9c1c01408038010242e70702317808038091ddc1c4b0050200e0242e704823014a2038090b9c2301408038091005d70d4230140816c0e025c1208c052840e0242e7070230140e0252b0b9c1c08c05020090f85d707023014d2024340b9c1c08c050212a0242e7
  | 7, 0, 2 => 0x1408038094a08f0b9ca708c05020090f82e708c161880e024400b9c1c08c080243e0c82e70700503c0e024340b9c1c08c08038090c85d7070d701408038090b9c12014084080c0242e707023058620243e0b9c230140e024000d02e707023014084c12f0b9cd308c051bc0e0242e707023014084b8090b9cd3014080380c0242e70001201408030090c581c08c051bc0e2742e7
  | 7, 0, 3 => 0x8c0d0200e024400b9c120140e030090d02e73842301408348090b9c00014080380c0002e607123014080243e0b9c1c01408038094c82e707023034080243e0b9c1201408030090002e708c05020d915c840b9c1c378820200e2a42e707005020d20248f0b9c050200e030094c42e7070280200e0248f09dc1c0140e030090402e70700531c0e024340b9c1208c050200e0002e7
  | 7, 0, 4 => 0x1408038090008f0b9c1c08c050200e4cc2e7070580200e050090b9ca708c08038090c82e7048050200e025060b9c1c01408038093682e70d4d308c050200e025c12378050200e2a42e70140e024400d08f0b9c1208c05020090f83170151c0200e030090b9c124145e0200e0242e748c050200e024400b9c3507023014080389d70700523008038090b9c1c014090f83423c2e7
  | 7, 0, 5 => 0x48ab01408038090b9cde08c050200e0002e70d41c08c0503809041c1c038090d03223c2e7070050200e03009165d3608c05020090f82e7071230200e024320b9ccb014080243e2102e70702301535038090b9c050200c0243e4a02e70482301408038660b9c230140e024342982e7071234d008038090b9c1c08c050200e2747372cc050200e0248f0b9ca4014080380c0242e7
  | 7, 0, 6 => 0xd4230151c0200e025c35070670140803809708c050203a038090c5c2301408038664e42e74e023014080243e0b9c35048230140e0243470003508c050200e00182301408038000f82e7048050200c024a60b9c1c08c050200e0682e7070050200e0300907dd37014080380c0242e70490501408030090b9c1208c08038090c83170482341c08258090b9c230e408038090002e7
  | 7, 0, 7 => 0x3842301408038090b9c1c014081d80c15c2e704805020eb030090b9c12014081880c0242e708c0547008038091cdc3508c05020090f9287014f40200e024840b9c1c378050200e4f02e7048390200e030090b9c23014084ec0e0242e74e8230140e024340b9c1c014b53cc0923c2e70d423290050200e025c050200e0248f2982e7070a00200e0248f0b9d3608c08038090c82e7
  | 7, 0, 8 => 0x7023015400389d0b9c1c08c05038000d02e72b0050200e024400b9c12014081d80c0242e7070050200c0253f0b9c35048050200e0248f7048230143a038090b9c1c2b005020090f82e708c050200e17c000b9c230e408038092982e7070050900e03009095c23014082d00c0242e70702301408038093edce508c050200e0242e707023014084f93d0b9c1c0200e030070242e7
  | 7, 0, 9 => 0x48ab01408038000b9d3a014080380923c2e708c2801408038000b9c1c014a20380923c2e7070230146f0243e0b9c1c41cd7020960242e7070050200c0243e0b9c1c08c05021410242e70490d01408038090b9c1c014080380c0245d70482301408430090b9c1c08c050200e23892708c050389d0d0840b9c1c014083bc093282e708c0502019038090b9c1201408030090b8277
  | 7, 0, 10 => 0x8c050200e024000c5c1c08c05038660d02e75082301408038090b9c12014690200c0242e7070161880e030090b9ce208c050200e0002e70702320808038090f1c1c37805038a90d02e7070ac0200e024320b9c12070050200c0002e7071051780e024340b9c1c08c081e00e2742e707023014080389d1ddc1201408030960242e70d41208c390200e025c230146f038091002e7
  | 7, 0, 11 => 0xd41c08c05020090f9c1c08d07258090d02e7070050200c024ca0b9c1c2f8050200e274647070ab0140e024340b9c1c08c05020090f9447014080389d23c840b9c1201408030140242e70482301408038090f1c1c014080380023c2e7070231bc0e024320b9ca7014080380c0242e708c050200e025430b9d0f048050200c0242e708c05020d9300570b9c1c0200e030090c82e7
  | 7, 0, 12 => 0x394050380c024340b9c23014080380910073708c050200e02484255c1c19c050200e024777048230143a038000b9c1c08c05020090f8737048050200e030090c5c1c08c390200e0002e7070be01408348090b9c1208c08038090fc2e708c050200e101450b9c1c32c050200c0242e708c05020b4024570b9c1c08c080384e2742e707023058050381a0b9c1c034080380c0242e7
  | 7, 0, 13 => 0x7023520050200e025d4708c050200e2742e7048050200c024320b9d36014080380c0242e708c050200e0002e191c3529c230140803809708c050200e024a60c5c1208c05038091102e70702301408038700b9c35070230200e02432708ca401408038091ddc1c014080386623c2e739c2301408038000b9c350702305862038097070051a40e1a0090b9d46014080380c0242e7
  | 7, 0, 14 => 0x4823014083bc090b9d38014080380c0242e7070050200e0254d0b9ce52ac050200e0242e70d41c0140e0243423dc1c378050200e5302e7070230140824c090b9c1c08c080380952c2e7048050200c0242e135c12448054080e0242e70482311408038090b9c1c0154a038095242e7070230200e024321cdc1c41c082580923c2e7070230207803809165c12444050200c0242e7
  | 7, 0, 15 => 0x7023014080381a135c2301408348092102e708c280200e0248409dce208c050e80e0242e7070050200e1b4090b9c2301408038000b83173b41201408030090b9c12070050e80c0242e70700517808348090b9c1c08c08038960247770714f014080243e0b9c2301408038403a42e7048ab0143a038090b9c1c08c05038475382e708c05020b40389d0b9c1c2ac390200e0242e7
  | 7, 1, 0 => 0x70051bc0e030090b9c1208c050200c0242e70715301408038090b9c1c08d52020090f82e7544230140e024340b9c1c08c050200e0003170d53808c050200e025c1c015500200e024647070230140e024340f1c12014080300910c2e7070050e80e0248f0b9c23014090f8342102e7070e701408030090b9c1c01408038e60242e70d53608c050200e025c1241c050200c0242e7
  | 7, 1, 1 => 0x70050200e274ca0b9c23038090d0322102e7048230140803809129c05020c7038092102e708c081e00e024400b9c23014080381a12c2e7070230580503809239c230140803809100777070050200e024380b9c1c554050200e5502e73b4230e408038090b9c1c08c390e80e0242e70491501408038090b9c0503c08038092102e707023020780243e0b9c1c08c05020090f8777
  | 7, 1, 2 => 0x2f8050200e02440191c2344008038402282e7070230204e0243e0b9c1c014080380923c3c7070be014080243e191c1c08d100208a0f82e7070230200e024321ddc35070ac014080380970484c08c050200e025c05020090f88f2102e75602301408038090b9c1c08c161880e02477708c050200e0002e0adc1c08c050205755c2e7070cb014080389d0b9c1c08c05021560242e7
  | 7, 1, 3 => 0x70230140803809571c08038090c88f2102e7070050200e030091cdc12448050200c0242e7070230140824c660b9c00014082d00c0242e6070050200e0255b0b9c35070230146f038097070ab01408038090c5c23014b53cc092102e7070230200e024b209dc2328008038092102e70d41c014080380c025c1c014085680c0242e708c080384e024400b9c1c08c05021590242e7
  | 7, 1, 4 => 0x70230143a038090c5c23014080380023c2e708c05020b40243e0b9c1c08c050200e5842e708c052880e024840b9c00070230a00203809632c05020090f9280b9c1c19c050380911c2e7070050200e03075025c1208c050200c0002e70716017808038090b9c1c01408038a957c2e73c02301408038000b9c1c08c05578095742e708c050e80e0242e0c5c1c2f808038090c8647
  | 7, 1, 5 => 0x8c050200e025650b9c050380c024342102e70702301408364570b9c1c08c053cc095902e7048230200e024530b9c1208c050200e2742e708c082d00e024320b9c122ac050200c0242e7070050200e025630b9c23014082ec0e0242e7070050200c15c9d0b9cd308c820200e0242e70700502162038090b9c1c08c820200e2742e70482314808038090b9c1c01408364c715c2e7
  | 7, 1, 6 => 0x140803809100ca0b9c1c32c05020090f82e707005020090f8ca0b9cd108c050200e0002e70482301408468090b9c1208c05038090402e708c050200e198840b9c1c020780380c0242e708c05038090d1660b9c1c014080380c02477701408300c7038090b9c2301408038f30002e7070050200c024fe0b9cde01408038a92102e74145e0200e024840b9c1201408030092742e7
  | 7, 1, 7 => 0x70d7014080389d0b9c1c0200e024323282e7070080380c138090b9c230145b038090d02e7071100200e0308a0b9c3508c05038090d084707023014080396a5a5c1c08c05364a215c2e7048230143a030090b9c1219c050200e0242e708c05020402743e0b9c1c08c050200e02568732c050200e024400b9c2341c08258092102e70702301567038090b9c12014b80200c0242e7
  | 7, 1, 8 => 0x70050200e07809191c1c0140f09008038097070052d4f43cc090b9c1c014f40200e0242e708c050205b0381a0b9c1c01408038095b42e708c0803840274320b9c1c08c160a0240380974801201408030090b9c1208c050200e0245970d41c08c081e00e025c1c014080316c0242e7014080380923d660b9c1c08c082743e0c82e7070050200e5ac090b9c1c32c08038090c82e7
  | 7, 1, 9 => 0x14082d00e030090b9c1c0140f0200e02492707023014020389d0b9cd308c05038090d02e7070230140e274340b9c35070230200e138097070230140803970249c3507023440080388a708c050200e024550b9c1208c050216f0242e70140816c0e0248f0b9c1c08c050385f0409270d4050200e0248f211c23014c02880e0242e70716e01408038090b9c00048050200c0242e6
  | 7, 1, 10 => 0x4823014080243e0b9c1201408030090b8257048230140803809175c050200c0244015c2e70700517808038090f1cbe08c050200e0002e70702301408038095d1c1c01408030095cc2e70481c014080309d0b9c2320808038091002e7070055c808038090b9c1c5c4050200e0242e707023208080243e0b9c1208c050900e024257048ab014080389d0b9d3608c050209d0f82e7
  | 7, 1, 11 => 0x8ca40140e024340b9c1208c161880e0242e739423014080389d0b9c3508c05020b403809729c050200c024570b9c1c0200c024570c82e708c054700e024340b9c1c19c05038090d02e734c050200e0248f0b9c1c08c05021760242e7070050200e2748f0b9c12440050200c0242e74d8230200e274320b9c0008c05038000d02e65d42301408038090b9c2301408038092103c7
  | 7, 1, 12 => 0x70050200c2743e0b9c1208c0d0200e0242e70712c014080243e0b9c1c08c05038090d059707005038090408f0b9c1c01408038095e42e7048230143a0389d0b9c2301408038001542e73f02301408038000b9c1c5e0050200e0242e708c050243e4a0340b9c00048050200c0002e6048230200e024320b9c1c08c390200e2742e708c05021770243e0b9c23014240200e0002e7
  | 7, 1, 13 => 0x8c050200e33ca60b9c1c08c050200e33c2e7070f801408038090b9c1c35c05020090f82e708c050200e0002e249d1201502038092102e70151c0200e0248f0b9c230145e0200e0002e70702803c080380909dc050200e030402742e704805038090d08f0b9c00014080380023c2e60717a01408038090b9c23058050200e0002e70492301408038090b9c2301408038f72742e7
  | 7, 1, 14 => 0x702301408038550b9c2301408038002282e708c050200e17c40249c1c0200e0309d0c82e708c05038093dc100b9c23020091003e0c82e704823014080003e0b9c1c08c05020150389d7014080243e4a08f0b9c1c08c050205f0f8927048230e40e024340b9cd701408038091002e7048050201e030090b9c0008c390200e0002e6070050217b030090b9ca4014080380923c2e7
  | 7, 1, 15 => 0x70230200e17c32249c3508c050200e1009d7070230200e024880b9c1c08d81020096002e70702301408348090b9c1c35c08038090c82e7070230140e0243b0b9c3507023014082743e70d41c32c050200e025c2301408038095fc2e7070230157e3cc090b9c35070050200e024ca75f42301408038090b9c1c014080380923c5970702301408038095f1c23014b40bc0e0242e7
  | 7, 2, 0 => 0xd41c08c080389d0c9c2301408038090002e708c050203a038000b9c1c08c05008090f82e7048390200e0248f0b9c1c08c050200e21c2e7070230140e024471cdc1c1b0050200e0682e707023014240381a095c1c08c050243e0d02e7070050200e025840b9c1c08c050200960c4d7070230140e02434175c1208c08038000c82e70718208c050200e025c1c08c050200e2389d7
  | 7, 2, 1 => 0x7023038090d0320b9c122b0050200e0242e708c050200e1001a0b9c1c08c821bc0e0242e707005020c7038090b9c1c014240380923c257070820200e030090b9c00048050e80c0242e607023014080683e0b9d36014080380c2742e70700503c08038090b9c1c08ca00200e2282e708c050080e024400b9cb308c050200e0242e707023014080389d0c5c122ac05020090f82e7
  | 7, 2, 2 => 0x702301408039860b9c1c48c05038090d02e7048230146f038090b9c122ac08038090c82e708c050200e0004f0b9c1c014080243e23c2e7048050200e030090b9c1c01408024570e02e7070050200e0248f175c1c44805020d20242e707023014080386e0b9c1c08c05020932742e729c230140e024340b9c23281850200e0242e72b41201408030090b9c1c0348c0200e0242e7
  | 7, 2, 3 => 0x70e7014080309d0b9c1c058620380923c2e7070050200e3989d0b9c354d823014080389d70702362008039870b9c0008c390e80e0242e6070230e4080243e0b9c2301408038092982e7070cb01408024ba0b9c1208c05038090d031739423014080243e0b9c0008c050200e0003160702341c0825809255c1207008030090c82e708c5001408038000b9c1c08c080381a0c82e7
  | 7, 2, 4 => 0x482301408568090b9c1c37805020d22a42e708d8a014080389d0b9c1c19c05020930242e708c05020093dc3e0b9d3608c05038090d02e70d41c014080300915dca7014080380923c2e700023014082d0570b981c0200e0243223c2e762423014080389d0b9c1c08c160540e0242e70700531ca2038090b9c350702320808038097048230143a0243e0b9c23014084080e0002e7
  | 7, 2, 5 => 0x7023014a1038090b9c1c014080389d0e02e7070230140e0241a095c1c08d8c0200e0242e7048230e80e024320b9c1c08c05038470b87370718b014080243e0b9c1c014080381e02429708ca40140824c090b9c1208c050200c2742e7070ff01408038090b9c1208c050200e0247170700d0200e0248f0b9c350482301408038097394230200e024320b9c050200c024400f82e7
  | 7, 2, 6 => 0x702364008038090b9c1c014080380c17c92708c050201503809101c1c08c05020eb2744d707023194080389d0b9c1c08c050200e2758f708c08038093dc320b9c1c0200c0243e0c82e70718e0200e0258d0b9c12014b50200c0242e70702301408054090f9c1208c050200e0247374e0230140e024340b9c1c08c050380911c777048050200e0248f0c5c23014a1038092982e7
  | 7, 2, 7 => 0xd41c014080380c275c2301408038002982e70d42301408024400f9c050200e024384c42e70482301408039080b9d0508c050200e0002e76502301408038090b9c23014080380964c2e74d8050200e0248f0b9c122dc050200e0242e7048230e408038090c5c1c648050200e0242e70482301408038091d1c1c644050200e0242e70200e03009100320b9c12014080380c0002e7
  | 7, 2, 8 => 0x70050200e025060b9c1c378050200e2a42e7000230143a038090c581c08c05020090f83170d41c08c080243e0c9c1208c05020b90242e765c23014080243e0b9c35070d701408038097070230200e025960b9c1c0140e030090d02e74e0050200e0248f0b9c1c01408038096542e7070050200c024000b9c2301408038091008e707023014080248e0f9cab01408038090002e7
  | 7, 2, 9 => 0x719a0200e0248f0b9c1c014086640c0242e7070050200e0301a0b9c1c08c050200e1982e70702328008038660b9c1c08c080380923832766023014080389d0b9c230140e024102102e7070050200e030170b9c1208c05020092e82e708c05020eb038000b9c3508c0803809100327070051a502038090b9c35048230140803800708c0502062038000b9c1c014020380c0242e7
  | 7, 2, 10 => 0x482301408038091ddc35070230140e024347070050200c024a60b9c1c678050200e0242e767423014080389d0b9c230143a038090002e70d41201408030090b9c6701408038092102e7070230200e024320c5c1c014084880e0302e708c050200e0002e09dc230140824c091002e72ac050200e024a60b9c1207005020090e02e70700567008038090b9c1c015020380966c2e7
  | 7, 2, 11 => 0x70390200e030090b9c35048ab01408038097070230140e024341cdc23014080380921059707005020e60243e0b9ce5014080380c0242e70702302093024320b9c2301408038960002e708c052e11c038470b9c1c014085880e2742e7048050200c024470b9c1c08c16188930242e70482302078038090b9c2301408038210002e70719f01408030090b9c1c0146f0380923c2e7
  | 7, 2, 12 => 0x8d8a014080243e0b9c122f8050200e02464704823440080388a0b9c1c08c050200e025a270702301408025a10b9d0f08c050200e0002e7070050200e025a00b9c23014080304015c2e70d412070050200c025c1c014081d80e10c2e7048050e80e030090b9c3507023014080381a739c050200c024400b9c050200e398091002e762423014080243e0b9c1c08c05020d20243c7
  | 7, 2, 13 => 0xd4e508c050200e025d0d01408038092982e70140803809100380b9c1c434050200e0242e7624230200e024320b9c1c01408024380f82e70482301408088090b9c35070050200e0248f70702368c08258090b9c1c39c08030090c82e707008038e6024320b9c230143a038092982e7048231e408038090b9c050200e030093dc2e7048230200e138090b9c1c08c050200e040927
  | 7, 2, 14 => 0x48230200c024320b9c050200e0300950c2e708c05020eb02440135c1c08da50200e0242e708c650200e024400b9c2301424038092102570d41c08c390200e025c1c014080540e03009708d8a0200e024320b9c1c2ac050200e0002e7070cb014082743e0b9c1c08c05020d93f82e7071a401408038090b9c1c014080380923c7370482301446038090b9c1c08c65020090f82e7
  | 7, 2, 15 => 0x7023020eb02432135c35014080380c0244074442301408038000b9c3508c050200e024f770d41c01408030090f9c2301408038092105d708c050200e000320b9c23014083000e2742e7070230200e0880909dc1c0200e024380c82e708c05020b4038570b9c230140869c0e0242e7070230140803809699c2301408038090602e7048050e408030090b9c35048230143a038097
  | 7, 3, 0 => 0xd41c0200e030090c9c1c08c78038090d02e7070230140e024341ddc1c08c05021a90242e708c161880e024840b9c23014b80384011c2e7070230200e0243f0b9c1c08c05020d915c597070053d0080389d0b9c1c08c052e0470f82e75442301408038090b9c1c6a0054080e0242e708c050200e0002e135c1c014080380c0248e7070050208d038090b9c1c01408024383282e7
  | 7, 3, 1 => 0x48c050200e024840b9c1c0580f0200e0242e744c2301408038090b9c1c08cb8038470c82e7070230140e024440b9c2303408038092102e707023014020385a0b9c1208c05020c60242e708d0701408038000b9c00048050200c2742e60485801408030090b9c1c01408039ab0242e73b42301408038000b9c1c08c050e80e0002e70702301408039aa0b9c1c014080380c024317
  | 7, 3, 2 => 0x70081e00e0248f0b9c1c014080380923c7770482301454038090b9c23014083000e024597071ad01408038090b9cb608c05020930242e7070051940803809191c1c08c0e138090d02e70702301408039ac0b9c1c2f805038090d0647070234400e228340b9c1201408030092a42e70140e0243423c840b9c1208c050200e0247b707023034050900e025c1c01408030930242e7
  | 7, 3, 3 => 0x4823014086bc090b9c23014083644015c2e70d41c08c0502093025c1208c7d0200e0242e7070e701408024380b9c1c378050200e6b82e7624050200e030090b9c1208c050200e20c2e704823014082743e0b9c1232c050200e0242e7070ab0143a038090b9c1c01408030094f42e708c051c808038000b9c2301408030090002e7048050200e024ca0b9c2301408038404bc2e7
  | 7, 3, 4 => 0x8c052d00e024340b9d1208c050200e0002e707023014080389d255c1c08c08364570c82e70482301408024380b9c1208c080389d0c82e7048cc01408030090b9c1c378050200e2a43c7070080384e0248f0b9c2301408038000b42e7071100200e2288f0b9c7f0482301408038097628050200e030090b9c1c6c4050200e0242e7071b001408038090b9c2301408038403f82e7
  | 7, 3, 5 => 0xd58908c050200e025c0008c050200e1542e6070230140e02410249c1c454050200e0242e707005020eb03009135c35070e7014080300970d41c01408038e6025c1c6cc050200e0242e72c02301408038000b9c1c194080380c0242e732c05020091003e0b9c1201408030090d02e708c050200c024a60b9c1c01408031b20242e729c2301408364570b9c23020b40c00e0242e7
  | 7, 3, 6 => 0x7005020c7024570b9c1c08c056dc0e0242e708c051bc0e024840b9c3504823014080300971301c08c050200e025c1c32c080243e0c82e708c05021b6038090b9c3508d8a01408038097070051786f038090b9c1c014084c00c0242e707005021b5038090b9cac01408038092102e708c05020c00243e0b9c230140803809128a67070230140803809129c1c015b40200e0242e7
  | 7, 3, 7 => 0x7023014083489d0b9c1c08c280200e274277048050200c024570b9c2301408039ba1002e7071b901408038090b9c1c08c056e00e11c2e708c050200e275280b9c350702319408038097014f40200e024400b9c1c014b80380c11c2e70482320808038090b9c23020c0038090c82e7000050200c100570b9805020b40380923c2e7070053d0080243e0b9c35070050200e024387
  | 7, 3, 8 => 0x70230140824c091ddc1c08c5e0200e1982e708c050200e0009d0b9c1c08c050200c0002e708c0503840274340b9c1c01408038940242e7070f40200e024320b9c236f405020090f82e708c05020b43ac090b9c232ac050200e0002e7070230149d0f8340b9c1c32c05038090d02e70702301408025bc0b9c1208c05021bb0242e734c2301408348090b9c1c0140e024343282e7
  | 7, 3, 9 => 0x14082ec0e030090b9c1c08c050200e7002e7070230200e25809255c23014021ac0e0242e7070230389d0d0320b9d1808c050200e0242e708c1d01408038090b9c1c0140831c0e2742e70d41c08c052e00e11dc236fc050200e1002e708c050200e024841cdc2301408100570f82e7000120200c024320b981c014080380923dbe70700503c080389d0b9c1208c050200e3602e7
  | 7, 3, 10 => 0x8c05020b403809109dc608c050200e0242e701408038402748f0b9c230200e100570c82e707005020d9030570b9c2301408038097142e7070050209d0f88f0b9c1c08c050200e7102e708c052e008038000b9c12014080380c2742e708c050200e025c30b9c23014082d0960242e708c050200e101090b9c050200e7080923c2e707023014b8038471cdc1c08c08258097042e7
  | 7, 3, 11 => 0x8c050200e02440255c1c0200e2743223c2e70001c08c160540e02581c08c05020090f895704805020d9030090b9c1208c050200e17c927070050200e025c80b9c1208c080243e0c82e708c050200e024f10b9c1c08c052d4f32742e7048d701408038090b9c23014080389d2982e707023014080389d0b9c1c08ca00200e2742e7070230140871c090b9c23014080393e1002e7
  | 7, 3, 12 => 0x7005020c703809165c05020c00380c0242e70001c08c05038471cd8234418a0200e2282e7048050200e024da0b9c350702301408364577070050300915c340b9c1c01408038097302e7071cb17808038090b9c3504823014080389d7070232080e024340b9c1c728050200e0242e707005021c9038090b9d3608c050389d0d02e707008038e6138090b9d2008c050200e0002e7
  | 7, 3, 13 => 0x70be1940803809191c1c014080380973c2e7048230140e024610b9c1c648050200e2742e708c081e00e024840b9c2301408038092107770702301408738090b9c1208c050080e0242e7000050200c024000b981c19c050200e0242e707023015cd038470b9d3a08c050200e2742e707023014a20389d0b9c1208c05038090d02e70002301408038000b981c08c08038090c8957
  | 7, 3, 14 => 0x8c050200e025d10b9c1c08c050200e0241f74dc2301408038090b9c2301408348091002e74842301408038090b9c230a008038091002774801c01408030090b9c1c01408038990242e7070230a0080243e09dc1c208080380923c2e7480ab01408038090b9c1c08c083ac4e0244d70d41c32c05020090f9c1208c050200e0682e7071d001408038090b9d36014080389d23c2e7
  | 7, 3, 15 => 0x8c05020090003e0b9ccb65c050200e0242e708c08038094a0320b9c23440050200e0002e7394050200c024570b9c1c0140e0309d0d02e70001201408024380b98230200e138092102e70705e0200e025d20b9c23014091003e0d02e7048050200e0248f0b9cbe014080380921064708d100200e228840b9c1c08c08038090c97c708c050200e0002e095c3508c05020c0038097
  | 7, 4, 0 => 0x70230243e0d0320b9c1c08c0503809040277014080380c100570b9c1c08c050200e7542e70702301408750090b9c35070053d00803809707005020c70243e0b9c1c35c05038090d02e70702374c050200e025c1208c390200e0242e70140f0200e024400b9cde34c050200e2a42e70700503c080243e0b9c1c08c08348090c82e7000050200c024a60b981c4145e0200e2742e7
  | 7, 4, 1 => 0x706c01408038090b9c000d412014080300960702301493024470b9c1c08d07020962742e708c0803809000320b9c1201408030090f82e7070ab014080389d0b9c23014080380975c2e708c0e024400d0320b9c1208c05038000d02e707023014a203809165c1c08c050385f0d09270140831c0e024400b9dd608c050200e0242e7048de01408030090b9c1c08c050207615c2e7
  | 7, 4, 2 => 0x4823014080540e025c23014b53cc091002e708c05020090f9d90b9ce5014080380c2742e708ca00200e024400b9c1c08c083647815c2e708c05020090f8a60b9c1c08ca0020090f82e70700831c0e024320b9dd808c050200e0242e70d41c08c050389d0d1c230140816c0e0244d7070de19408038090b9c05020091003e23c2e70700f0200e024320b9c00070230140e068256
  | 7, 4, 3 => 0x70052680e030090b9c1c01408348092a42e7048050200c17c090b9c122ac05038090d02e7070050200e771db0b9c002ac050200e0002e60700576808030090b9c08038091003223c2e7048050200e0008f0b9c1c014080380c0249570706701408038660b9c1c014080385f23c9270d423014080384015dc1201408030680242e7070080243e0c88f0b9c120200e030090c82e7
  | 7, 4, 4 => 0x7023014020385f025c1c08c05288090f82e70702377408038090b9c1208c390200e0002e7048230140803809239c35070050200e2748f7070230143a0389d0b9ca708c050200e0242e70481c0140c024340b9c355d42301408038097070230140e068340b9c1c08cb53cc090c82e708c08038090c8a60b9c00070050200c0002e60d41208c05020090f9c23290050200e1982e7
  | 7, 4, 5 => 0x8c05020090f9e10b9caa08c050200e0242e70482301408038700b9c1208c050200e0243170d41208c08038090c9c1c014080389c0242e708c050200e025e00b9c1c08c050200e17c1a708c050200e17cf7249c1c0140e0243423c2e777c050200e030090b9c23020c01e00e0242e708c052880e024400b9dde08c050200e0242e70482801408030090b9d3a08c05020090f82e7
  | 7, 4, 6 => 0x32c050200e024840b9c0008c050e80e0002e6070050200e0688f0b9d3a08c08038090c82e707023014080003e0b9c1c08ca2038090c82e7014080380c025280b9c1c08c39038090d02e70140803809328840b9c1c08c08038961982e778c2301408038090b9ce508c05038090d02e70705e0200e0242e175c1c015e20200e0242e7070050080e0248f0b9ce2048050200c0242e7
  | 7, 4, 7 => 0x48e501408030090b9cd308c050200e0243c7794050200e030090b9c1c015e40200e0242e7048ab0e408038090b9c1c08c050200e2743c72b42301408038000b9c1c08c051bcd20242e70482301490038090b9c1208c05020e30242e74d82301408038090b9c1208c05020930242e707005020d2030090b9c1c0a0080380c02427708c050209d0f8840b9c1c08c28014080381a7
  | 7, 4, 8 => 0x8c080389d0c8840b9cde01408038402a42e7070230200e000320b9c050200e030090002e707023014087a0090b9d0517808038091002e7070de014082a43e0b9d9408c08038090c82e707105178080243e0b9c050380c024400d02e70702301408039e70b9c12070390200c0242e7071051780803809175c1c01408039e60242e708c05038093dc340b9c1c0140c0243e0d02e7
  | 7, 4, 9 => 0x70ab014080243e0b9c120143a0380923c2e70700e030090d0320b9c3508c050200e025287048050200c0242e191c1c08c05038097a42e7070390200e0248f0b9c2301408038401982e7048e701408030090b9ce5014080380923c2e7048050200e398090b9cb108c050200e0242e7070231880e025000b9c1c08c05020660f82e708c050200e024ae0b9ca708c050200e0002e7
  | 7, 4, 10 => 0x48050200e024380b9c3508c050380910034707112015020389d0b9c1208c390e80e0242e7070050200e025ea0b9c1c08c08038660c82e70d41c08c050243e0d1c2301408038002bc2e701408038093dc8f0b9c1c08c161880e1982e70482301408038000c5c2341c08258091002e72b4ab01408038090b9c1c37808038a90c82e70d41c08c05020d2025c1208c052440e0242e7
  | 7, 4, 11 => 0x719e0200e024320b9c23014b50200e0002e7048050200c0242e0c5c1208c05020eb0244d70482319408038090b9c350700503c08038097070ab0200e024320b9c1c014b5030f30242e7014080380c024a60b9c1c014080380c0242e70d4230140803809001c1c08c050200e068647070a00200e030090b9ce501408030090f82e707023015eb0200e025c1c08c0f0200e024277
  | 7, 4, 12 => 0x48ab01408038090c5c1c7b005020090f82e70d41c014080243e23dc35048050200e030097394080380c024320b9c1c08c050e8090f82e7070050200e044090b9c050200c024572102e707023014080388e069c1c08c05038090d03170d41c08c0e024340c9cb608c050200e0242e729c1c01408030090b9c3507005020c703809708c820200e024840b9c1c014080540e0248f7
  | 7, 4, 13 => 0x7023015f1039f00b9c1c7bc050200e0242e7070230e80e024320b9c23014080384046c2e70702301408038097b9ded08c050200e0242e70d41c08c052d4f3025c1208c052e00e11c2e70d4230140803809299d3a014080380c0242e70d41c08ca00200e025c1c014a20380c0242e7070050200e0248e23dc12070050200c0243170d4050200e0244023dc1c08c0524c090d02e7
  | 7, 4, 14 => 0x8c050200e024bc0b9c1208c050e80e02431708c050200e0248e7cdc2301408038091003c7070b701408038090b9c1c0140824c0923c2e7070230e408038090c5c050200e0309d2102e707023014080243e0f1c1c014080380c0002e707005021300309d0b9c1c39c05030090d02e707005038e6024340b9df208c050200e0242e7070050200e0248f0c5c3507008038090c88f7
  | 7, 4, 15 => 0x8c050200e000470b9c23014080385f210927070de0146f038a90b9c1c0140e024380d02e708c080243e0c8840b9cd701408038092102e708c050200e275660b9c1208c05030090d02e70002301408030000b983507023014a203809704805020ef0248f0b9c3508c050200e0002e70702301408039080b9c2362805038090d02e7070230200e025f50b9df408c050200e0242e7
  | 7, 5, 0 => 0x8c050205b0389d0b9c1c41c08030960242e70d423014080389d211c1c020c71e00e0242e7070230200e025f60b9c3507023014080380070482301408364570b9c1c014081d80e2a42e7624050200e0248f0b9c1c08c2800808038097070050200c024e90b9c1c08c053ac090d04d73c01201408030090b9c1c08c65038090d02e7070050200e030660b9c1c08c08038090c83c7
  | 7, 5, 1 => 0x8c050200e025f80b9c1232c05020090f82e708c050080e024840b9c23014083000e15c2e7070050d80e030090b9c35070de01408038a970001c08c05038102498350710517808038097070230140e024c2095d1201502038091002e708c057dc080243e0b9c12014080300923c2e70d41c0140e030090d1c1c44805408090f82e7628050200e0248f0b9ce539c050200c0242e7
  | 7, 5, 2 => 0x70050e80e030090b9c350702341c0825809771823014080389d0b9c35070ab0140803809708c050e408038000b9c1c44902038090c82e707023014080385a0b9c1c08c5e0200e0245d708c050200e068840b9c1c014083ac0923c4d7394050200e024380b9c1208c390200c0242e7070050200e030090ddc1c194080380923c2e70d41c08c050200e199c1c7e42301408038097
  | 7, 5, 3 => 0xd41c08c050e80e025c1208c050389d0d02e701408030090f8840b9c1201408030090b82970001c03c080380909d81c08c08038097ec2e7070050200e024630b9c1c08c050200e7e82e7070230140e0409d0b9c1c08c782880e0242e73441201408030090b9c1c014b80384723c2e70d4e5014080380c025c12014f40200e0242e7048050200c3cc090b9cd308c050200e2742e7
  | 7, 5, 4 => 0x8c05020090f9660b9c1c01408032000242e708ca4014080389d0b9dff08c050200e0242e7070050200e025fe191c1c08c050200e7f42e708c050200e000a90b9c1c01408038097f02e7070231940803809191c1c08c051bc0e0243c708c05470080389d0b9c1c19c050200e2742e707023014d915c340b9d4708c050200e0242e7070050200e030090f1ca708c050200c0242e7
  | 7, 5, 5 => 0x14083900e030090b9c1c32c050243e0d02e708c8b01408038090b9c2301408038093242e70482301408030090c5c1c08c050200e27459708c050905b03809095c080380c024322102e78081c01408030090b9c23014080540e024847070081040e030090b9c2301408038098042e70705817808038090b9c1c0140824c6d0242e708c050209d0f9280b9ccb01408038094a02e7
  | 7, 5, 6 => 0x702301408026030b9c1208c050200e0249573302301408038000b9c23014080380c0002e72906701408038090b9c1208c390200e2742e708c050200e0248e211c23014c0038090d02e707005020d915c8f0b9c23014390e80e0242e72cc050200e024ca0b9c230140816c090f82e708c08038090c9660b9c3508c05020090f88470702301408038661ddc12014080389d23c2e7
  | 7, 5, 7 => 0x7023014080389d175c230140824c092102e70000001408030000b9423014b5020b40242e708c050213e1003e0b9c1c01408038093282e708c050200e000340b9c122f8050200c0242e7070053d00e024340b9c1c08c050900e2742570482326c08038090b9c1c08c05020098182e708c050200e026050b9c230205b038090c82e7070050200e026040b9c3508c08038090c8847
  | 7, 5, 8 => 0x8c7d0200e024a60b9c1c08c7d0200e0242e70702301408824090b9cd308c05020090f82e707023014088200e025c1c014083ace60244d7014082d0ea038090b9c23014082d00e0002e70482301408038cf0b9c123e0050200e0242e70702301408038830b9c1c08c050209d0f82e7014083000e0248f0b9c1c08c080388a81c2e7070cb01408038090b9c0004805030090d02e6
  | 7, 5, 9 => 0x39c050200c024840b9c230140e100570d02e701408038e6024840b9c1c08c05024100f82e73f01201408030090b9c1c08c161880e2742e73502301408038090b9c2329008038960242e7070230140e0260a0b9c1c08d100200e1982e70480509008030090b9c1201408030090e02e70482301408038550b9cd108c050200e0243170702320808348090b9c350711201502038097
  | 7, 5, 10 => 0x480517808030090b9c1c08c0d0200e2742e704823014090f8340b9c23014480200e0242e70481601408030090b9c0008c05020000f82e60720b01408030090b9c1c35c050200e02495708c050200e000570b9cd308c08038090c82e708c0503809100100b9ca708c050200e2742e7070050200e0300904dc1208c05020d20242e7048230a0080380909dc1c08c080389d0c82e7
  | 7, 5, 11 => 0x1408038090e0840b9caa08c050200e2742e708c050200e0260e0b9c2329005020090f82e704823014080389d0c5c1c08c0e024100c82e719c050200e024400b9c1c08c080384e0244d7048050200c0242e249c1c0140e2743423c2e70482301408038870b9c1208c05020fd0242e708c05470080243e0b9c1c19c05020090f82e707023014080260d831c1c48c050200e2742e7
  | 7, 5, 12 => 0x70230140e02434255c23014083ac092104d70700502051038090b9c1208c050200e0249e70701619c62038090b9c2319408038092102e707023014080243e165c050200e1005723c2e704823038090d0320b9c1201408030092282e7000230200e000320b98120140831c0e0242e7014080380c025660b9c000705e0200e0245d6000120e408030090b98120140f0200e0242e7
  | 7, 5, 13 => 0x4e023014080389d0b9c1208ca00200e0242e70140816c0e030090b9c1c01408038098461070d4050200e03009211ccb65c05020090f82e708c080243e4a0320b9c1c08c050200e83c2e7070050200c024570b9c2329008038090c82e704805020090f88f0b9c23058a41880e0242e74d823014080389d0b9c2347008038090c82e7070670200e024320b9c230140803809100597
  | 7, 5, 14 => 0x23014b8038472102e70d4230140803809599c1c08c050200e026127048050203a030090b9c1208c39020090f82e704823014b53cc090b9c1c08c08038090c8597
  | 8, 0, 0 => 0x7023014b8038090d02e80001c014080380c2742e707058014080380c0242e80002301408024400f82e70482301408038090b825808c050200e0244015c2e8070236fc050200e0242e80702301408038095cc2e80702301408024570f82e80481c08c050200e2742e8070050200e7700923c2e808c050200e258092102e80702301408038098502e8070230140e0249d0d02e80721308c050200e0242e8070230200e024340c82e8
  | 8, 0, 1 => 0x702360405020090f82e8000230200e024400c82e70001208c050200e0002e70001c08c050200e17c92707023014088540e0242e807023014080393e0242e80001c08c080243e0c82e729c23014080380915c2e80001c35c050200e0242e7070050200e0249d23c2e8070230200e024570c82e8070050200e030092a42e80702301408038094242e804823440050200e0242e807023014083640e0245980702301408038c60242e8
  | 8, 0, 2 => 0x7023014085ec0e0242e80d41c08c050200e024a980702385c050200e0242e80001c08c05038090d02e70702301408039af0242e808c050200e024840b84d8070e708c050200c0242e80702301408038e60242e8070052e0080380923c2e8070be08c050200e0242e80003507023014080389d707023014080389d0f82e808c050200e024322102e807023016160200e0242e8378d308c050200e0242e8070de08c050200e2742e8
  | 8, 0, 3 => 0x702301408038097f82e808d0701408038092102e8070050200e030090d02e83f01c08c050200e0242e807023014080385f2742e800012070050200c0242e7070230140803a180242e80001c08c050200e0682e7070050200e0248f76c2e807023014240200e0242e80702301408038090e02e808c05020d9038091002e8000122ac050200e0242e73301c014080380c0242e80702301408364090f82e80001c08c050080e0242e7
  | 8, 0, 4 => 0x481c08c05020090f82e807023014080380986c2e80001c08c390200e0242e7000e508c050200e0242e70d4cc07023014080380980702301408038095c02e80d41c08c050200e030098070230140e17c090402e80702344005038090d02e8070230a0050200e2742e80001c014080380923c2e70721a08c050200e0242e807023014080260d0f82e807023058050200e0242e807023020d9038090c82e807023016190200e0242e8
  | 8, 0, 5 => 0x1c0200e030090c82e70001c08c05020150380974482301408038092102e807005528080380923c2e80702301408038098702e80702301408038098442e80481c08c08038090c82e807110014080380923c2e8000050200e030091002e7070050200e0248f0b82580702301408039bb0242e80001c01408030090f82e7070050200e0300915c2e82b41208c050200e0242e80d41c08c050200e0243480001208c050e80e0242e7
  | 8, 0, 6 => 0x7023058050200e1982e8070de08c08038090c82e80001c08c050200e0248e70003508c050200e02440708c050200e024400f82e80702301408038094002e80003507023014080243e707023014080389d0b9698070230161e0200e0242e807023058050900e0242e80d41c08c050200e0245783782301408038091002e8070230161d0200e0242e807023014080389d0b8648070de08c05020090f82e8070e708c050200e2742e8
  | 8, 0, 7 => 0x70230140803a200242e808c2801408038091002e808c050200e0249d2102e8070230a005020090f82e80702301408038090002e82b41c08c05038090d02e80001c08c05020930242e7070cb08c05020090f82e808c050200e17c091002e8070230140817c090f82e807005020d90380c0242e887c1c08c050200e0242e80001c08c050200e02431700035070230200e024327070230200e0243e0c82e804823014b50200e0242e8
  | 8, 0, 8 => 0x7023014088880e0242e80718e014080380923c2e80702301408038091982e808c052e008038092102e8070230a008038090c82e807023014086640e0242e807023014f40200e0242e80481c014080380c0242e80018908c050200e0242e7070de01408038092a42e80001c39c050200c0242e70001c01408038e60242e70d41c08c05020d903809807023014240200e0244d80722108c050200e0242e8070230200e17c090c82e8
  | 8, 0, 9 => 0x1c08c05020eb0244d707023015f10200e2742e80001c08c650200e0242e7070e708c05020090f82e804823014080380911c2e80702367c050200e0242e80001c01408038090e02e70722608c050200e0242e80702301408038092982e80001208c050200c0242e70722508c050200e0242e80d41208c050200e0242e80710508c050200e0242e807023014088900e0242e888c1c08c050200e0242e82b41c014080380923c2e8
  | 8, 0, 10 => 0x7023014081d80e0242e8070e708c08038090c82e808d10628050200e0242e84e81c08c050200e0242e800035070050200e030097070050200e030090f82e8070de08c051bc0e0242e808c050200e024400b8648070de014080380c0242e807023014083ac0e0242e83c01c08c050200e2742e80d412070230140803809807023014080243e0b864807023014b5038090d02e839c2301408038091002e807023014080389d4bc2e8
  | 8, 0, 11 => 0x70050200e0305f0242e807023014690200e0242e807023020d91e00e0242e80702301408038098a82e807023014080380946c2e80d41c378230140803809804823014390200e0242e8070050200e030680242e8070052d4080380923c2e80d41c08e29014080380980001c08c052e00e11c2e7070230200e024320b864807023014080389d23c2e80702341c050200e024958070238a0050200e0242e807023014080380989c2e8
  | 8, 0, 12 => 0x702301408038930242e80001c08c05020d915c2e70d41c08c050200e17c0980001208c050200e2742e7070230585e0200e0242e8070238b4050200e0242e80702301408038f32742e80d41c08c05038090d02e807028014080380c0242e807023014080380966c2e808d1001408038092102e80702301408038098b02e80702301408038093082e808c050200e024840b82580d41c08c050200e0243e80d41c08c050222b038098
  | 8, 0, 13 => 0x702301408038098c42e8070e7014080380c0242e80702301408038094f42e80702301408038095a82e88c01c08c050200e0242e80001c32c05020090f82e7070050200e0244723c2e807023014080243e2e82e807023034050200e0242e8070238bc050200e0242e80702301408038098b82e80d41c08c28014080380980d41c014080380923c2e83941c014080380c0242e80482301408038092a42e80702301408038e30242e8
  | 8, 0, 14 => 0x1c014f40200e0242e708c050200e0244023c2e808c050900816c0e0242e83c01c08c08038090c82e807023014080380910c2e8048cc08c050200e0242e80702301408038094f02e807023014080243e23c2e804823014080380c0242e80702341c050200e0242e8070230140831c0e0242e8070050200e030090b86483b41c08c050200e0242e807023014088c80e0242e83c01c08c05020090f82e8070230140f0200e0242e8
  | 8, 0, 15 => 0x7023014084c00e0242e80001c08c050389d0d02e7070230200e0243223c2e800000048050200c0242e6070be08c050200e2742e80702301408038098e02e807023014083ac0e0244d80d41c39c2301408038098070230140e024348dc2e80482301408038090d02e80723608c050200e0242e80702301408039b20242e88d41c08c050200e0242e8070230140803a340242e8070236a0050200e0242e807023016330200e0242e8
  | 8, 1, 0 => 0x70230200e3cc090c82e80001c014080389d23c2e707023058050200e2742e88e81c08c050200e0242e80702301408038095382e80001208c05020090f82e70711208c050200e0242e804823014080380915c2e8070050200e0248f5242e808c050200e3cc091002e800023014080384015c2e707023016390200e0242e807023014240200e2742e8070230140e024a90d02e807023014083cc090f82e80702368c050200e0242e8
  | 8, 1, 1 => 0x3c01c014080380c0242e8070230200e024328502e80702301408039dc0242e8070de08c050200e2a42e80710508c5e0200e0242e807023014080388a2742e83301c08c05038090d02e808c052d408038092102e80001c08c050200e024957070230140e030090d02e807005020ef0380923c2e80001208c08038090c82e7070050200e024a923c2e807023014080389d0b89288ec1c08c050200e0242e8070230145e0200e2742e8
  | 8, 1, 2 => 0x1c08c05020d20242e70001c08c280200e024277070be08c05020090f82e839423014080380c0242e8070cb01408038090f82e83301c014080380923c2e804823014083640e0242e80702301408038092742e8070050200e0300923c2e807023014084f8090f82e808c16290050200e0242e8070232ac050200e0242e80702301408038095302e807023014083640e15c2e80701619c050200e0242e807023015500200e0242e8
  | 8, 1, 3 => 0x1c0140f0200e0242e70702301424020090f82e80d41c08c050200e0248f8070be08c08038090c82e80702301408038095902e80002301408038090002e70d42301408038092102e807023014080380960c2e8000230140e024400d02e70702305808038960242e807023014b80200e0242e80001c08c050243e0d02e7070230140e024570d02e80d4f007023014080380982f82301408038091002e8070050200e0243423c2e8
  | 8, 1, 4 => 0x702309008038090c82e8070230145e020090f82e80001c014080243e23c2e70702305805020090f82e800012014080380c0242e7070050200e0245723c2e807023014080380976c2e84801c08c050200e0242e80001c08c0e024340c82e707023014084080e2742e80001c0140831c0e0242e708c0509008038091002e8070050200e030f30242e808c050200e024472102e80702372c050200e0242e88f01c08c050200e0242e8
  | 8, 1, 5 => 0x48de08c050200e0242e80001c0200e0243223c2e707023014080248a0f82e80702305808038090c82e80d41c08c050200e3cc0980001c08c052d4f30242e708c050200e024400b89280002301408038092982e7070238f4050200e0242e8070de08c820200e0242e80001c08ca00200e0242e707023014080243e0b892808c0517808038091002e8070050200e030090b8298000050200e0244023c2e708c1601408038091002e8
  | 8, 1, 6 => 0x724108c050200e0242e807023440050200e0242e80013a08c050200e0242e7070050200e0248f6342e80001c08c052880e0242e7070230140e024340ba4080702301408038098fc2e8070052d4f40200e0242e80710508c050200e2742e80003504823014080380970482301408038090f82e8070230200e024320b89280702301408038097482e807023014d9038090d02e80702301408038098f82e808c050200e024402282e8
  | 8, 1, 7 => 0x48230a0050200e0242e80001c0140e030090d02e707023014080389d0b827800023014080389d2102e70481c08c05038090d02e89081c08c050200e0242e8070be014080380c0242e80001c08c050200e0002e704823014080385f0242e80702301408038097042e807023015da0200e0242e807005020d90380923c2e807023014083ac0e2742e80711208c054080e0242e807023014081880e2742e8070230154a0200e0242e8
  | 8, 1, 8 => 0x70230140e024349142e80481c014080380923c2e808c0502102038091002e807023014080381e0242e80702301408408090f82e80001c08c050200e1982e707005090080380c0242e8070050200e030090e02e83881208c050200e0242e80702301408038962742e807023910050200e0242e80001c378050200e2a42e70001c4145e0200e0242e707023620050200e0242e808c050200e024a92102e890c1c08c050200e0242e8
  | 8, 1, 9 => 0x70050200e030090b89280702301408038fd0242e80481c08c390200e0242e80702302102038090c82e807005178080380c0242e800035070230140e02434707023918050200e0242e8070230140e0243e0d02e807016014080380c0242e80715508c050200e0242e80001c08d07020960242e7070de08c05038090d02e80702301408038d20242e843c1c08c050200e2742e80001c2ac050200e0242e70d41c2f82301408038098
  | 8, 1, 10 => 0x70230140e17c090d02e80001c08c050e80e0242e707023014080389d0c82e80710508c05020090f82e80710508c050200e0245d8070de014080380923c2e89201c08c050200e0242e808c050200e024342102e8070050200e030092282e80482301408038090b86480d41c08c050200e860098048e708c050200e0242e80d41c08c0509008038098000e5014080380c0242e791c1c08c050200e0242e808c050200e030092102e8
  | 8, 1, 11 => 0x710508c08038090c82e807023014089280e0242e807023014080396a2742e8070230a005038090d02e807023014b5038f30242e807023014080389d0b84d80d41c08c051780803809807023014080380981c2e807023016490200e0242e807023638050200e0242e800035070050200e0248f7070230157e0200e0242e80d41c08c1601408038098070050200e0243e23c2e84142301408038091002e84441c08c050200e2742e8
  | 8, 1, 12 => 0x8c050200e024400b827807023014080243e0b82780001c08c050200e0243c7070050200e0248f3282e8070050200e17c0923c2e800023014080243e2102e70702341c050200e2742e808c050200e024572102e808c05020eb038091002e808c0502062038091002e80d41c08c050200e0248a829c1c08c050200e0242e807023014083ac090f82e80702301408188090f82e80482301408038090b8318070230164b0200e0242e8
  | 8, 1, 13 => 0x43c1c08c05020090f82e8070e708c05038090d02e807023014b50200e0242e807005021020380c0242e808c050200e17c093dc2e84d81c08c050200e0242e808c050200e258091002e807023938050200e0242e8070230164d0200e0242e80702301408038095142e8000230200e024322102e70702301408038099302e80702301408258090f82e807028014080380923c2e807023020eb038090c82e80481c08c050200e024318
  | 8, 1, 14 => 0x7023014089500e0242e808c05020d9038092102e80711208c050200e2742e80702319c050200e0242e80702301408038470b892843c1c08c08038090c82e807023058050200e0247780725308c050200e0242e80001c448054080e0242e70d41c08c05948080380984e01c08c050200e0242e89441c08c050200e0242e80702301408038099402e8070230140e024340b864807023014084c00e2742e80724f08c050200e0242e8
  | 8, 1, 15 => 0x7023014080380957c2e8070de2f8050200e0242e804823014080380923c2e807023014080243e0b84d807105014080380c0242e808c050200e024400c82e80702341c08038960242e84441c08c05020090f82e807023014080243e0c82e8070050200e0248f0b864807023014080388a11c2e80702301408038093a42e83c01208c050200e0242e807023954050200e0242e8070e7014080380923c2e80d41c08c0502102038098
  | 8, 2, 0 => 0xd41c414230140803809808d0701408038091002e8070230140896c0e0242e807023059100200e0242e80702341c05020090f82e8070230200e024320b84d80725a08c050200e0242e807005020eb0380c0242e8070230200e024320ba59807005020620380c0242e84441c08c08038090c82e80725808c050200e0242e807023014080243e4f42e895c1c08c050200e0242e80702301408038099582e808c050200e024400b84d8
  | 8, 2, 1 => 0x70051a4080380c0242e83782301408038092102e80d41c08c05020eb0380980d41c08c0502062038098070050200e030960242e8070de0145e0200e0242e83441208c050200e0242e89701c08c050200e0242e80702344008038092282e80702341c08038090c82e80002301408038095982e70482301408038f30242e807023014080390c0242e8070050200e030090b827807005020760380c0242e8000050200e030092102e7
  | 8, 2, 2 => 0xd41c08c050200e2580988081c08c050200e0242e8070230140e0243423c2e80711208c05020090f82e80712308c050200e0242e808c05020d93000e0242e8070050200e0248f0ba108070230140803a000242e8070050200e030140242e89781c08c050200e0242e83c01c08c05038090d02e843c1c014080380c0242e80003508c050200e02484707023974050200e0242e808c050200e0243e2102e807023014b80200e2742e8
  | 8, 2, 3 => 0x70050200e030090b84d808c2801408038092102e84441c014080380c0242e80711208c08038090c82e80001c08c050200e2742e707023160050200e0242e8070050200e030090c82e80d50f070230140803809808c052e11c0200e0242e807023058050380911c2e83c01c014080380923c2e808c050200e17c092102e80702301408038098dc2e807023980050200e0242e84482301408038091002e8070230140897c0e0242e8
  | 8, 2, 4 => 0x7023440050200e2742e80001c19c050200e0242e70d511070230140803809807023014080389d0b82580001208c05038090d02e70d41c08c050200e02432807107014080380c0242e80000008c050200e0002e6070230140803a630242e8070230140803a620242e8048be08c050200e0242e80001c08c05038090402e707023014083bc0e0242e8070230155e0200e0242e80702301408038092a42e80726108c050200e0242e8
  | 8, 2, 5 => 0x702301408038099942e807023020eb0384e0242e839c2301408038092102e80001c08c050200e0245970700517808038090b86483f01208c050200e0242e807023014080380c0242e8070050200e3cc0923c2e800023014080243e4a02e704823014240200e0242e89901c014080380923c2e808c050200e024402742e8070050200e0300910c2e80d41c08c050200e0262e8070ac08c050200e0242e807023014080249d0f82e8
  | 8, 2, 6 => 0x7023014080380955c2e80001208c390200e0242e707023014020200e0242e80482301408038090b89280702301408038099982e807023620050200e2742e8048230145e0200e0242e808c052e008038091002e80d41c08d070140803809800012014080380923c2e704823058050200e0242e807023014b8020090f82e80720b08c050200e0242e8070230200e0249d0c82e80702301408038092c82e808c050200e024840b8648
  | 8, 2, 7 => 0xd41c44823014080380980001c08c161880e0242e704823014080e80e0242e807023014080380999c2e80702301408038095502e80001c08c05020090f82e70001c08c050200e0245d707023014080380915c2e8070be08c05038090d02e84d82301408038092742e80702301408258f30242e80715508c050200e2742e80001c08c050900e02425707112014080380c0242e80482301408038092282e8070232e008038090c82e8
  | 8, 2, 8 => 0x7023014240200e17c0980702305805038090d02e80702344005020090f82e808c050200e024400b825807023014240200e0682e80001c48c050200e0242e707005020d931c0e0242e80001c08c0d0200e0242e707023014080243e0b82582b41c08c050200e2742e8070be014080380923c2e807023604050200e0242e80726808c050200e0242e8000a708c050200e0242e70001c08c08038090c82e70702301424038090d02e8
  | 8, 2, 9 => 0x702344008038090c82e807023014084680e0242e80013608c050200e0242e707023014083640e0242e80726908c050200e0242e8070230200e024320b8258070230a0050900803809807005090080380923c2e804823014084080e0242e8070230200e024328fc2e8070230140e024340b8928070050200e030092742e80001208c050200e02431708d1001408038091002e8070230145e038090d02e80001c0140e0243423c2e7
  | 8, 2, 10 => 0x70de08c05020d20242e8070be08c050200e0246480702301408038098342e8070230a0050200e0249280d41c08c050200e0249d808c050200e0248f2102e8070050200e0248f0b89280013808c050200e0242e707005178080380923c2e807023015b80200e0242e807016014080380923c2e8070052e0080380c0242e80482301408038090002e807023014080385f0249280702301408038096b82e8070230140e0248a0d02e8
  | 8, 2, 11 => 0x70050200e0261123c2e80001c014080380c0242e707023014240200e0246480702301408038090682e80d41c08c052e0080380980482301408038092982e80001c2b0050200e0242e707023014080243e0ba0c80490508c050200e0242e89ac1c08c050200e0242e8070050200e0248a23c2e807023014d92880e0242e80726a08c050200e0242e807023014b50200e2742e808c050200e0243e4a02e84d81c08c050200e2742e8
  | 8, 2, 12 => 0x3507023014080380970702301408038090f82e8070050200e030090b82580482301408038090b82780702301408038094fc2e8070de08c050200e0242e82b41c08c05020090f82e80702301408038099142e8070239b0050200e0242e8070238a4050200e0242e804823014083ac0e0242e804823014081880e0242e808c050200e3cc092102e80001c08c051bc0e0242e707023014080396f0242e807023014b80200e024738
  | 8, 2, 13 => 0x702301408038093282e807023014080385f0242e807112378050200e0242e80702305805020930242e8070239b4050200e0242e843c1208c050200e0242e807023015cd0200e0242e807005021020380923c2e8070280140f0200e0242e82b41c08c08038090c82e80702301408038472742e80001c08c050200e0247370481c08c050200e0002e80482301408038960242e807110014080380c0242e80d41c08c050200e2742e8
  | 8, 2, 14 => 0x482301408038090c82e807023014eb038090d02e82f82301408038092102e83881c08c050200e0242e807023014080389d7c02e808c052d408038091002e8070050200e0780c0242e807023014b5020090f82e80481c2ac050200e0242e8070230a0050200e0242e8070be08c650200e0242e80d41c08d1001408038098070cb08c050200e0242e8070230140803a6e0242e80710508c05038090d02e807023014080389d61c2e8
  | 8, 2, 15 => 0x3b41208c050200e0242e80481c08c050e80e0242e808c0509008038092102e80001c08c081e00e0242e70001c08c050200e024777070230200e024329402e8070239c0050200e0242e83941c08c050200e0242e8070230140e0243489c2e8070230140e024340b82780482301408038090b84d8070232d408038090c82e8000230140e024342102e707105014080380923c2e8070230200e024329bc2e80491108c050200e0242e8
  | 8, 3, 0 => 0x1c08c080384e0242e707023014080300915c2e80001c2f8050200e0246470001c08d100200e2282e708c0517808038092102e82b41c014080380c0242e843c1c08c05038090d02e8000050200e0248f2102e708c1601408038092102e8070e708c050200e0242e80482341c050200e0242e807023014080540e0242e807023014080385f02427807005020eb0380923c2e807005020620380923c2e8070230140e258090d02e8
  | 8, 3, 1 => 0x70230200e024470c82e8070230140e024340c82e80d4ad070230140803809843c1c014080380923c2e8070230140e024349c42e80d41c08c08038090c82e808c050200e0248a2102e808c050200e0244011c2e8070050200e2580923c2e80702301408024470f82e80702301408038092382e80d42301408038091002e808c050200e024840b89280702301408038a92742e80d41c08c05020090f82e8070050200e0248f0b8278
  | 8, 3, 2 => 0x7023014080389d0d02e80702335c050200e0242e807023280050200e0242e8070239d0050200e0242e8070052d4080380c0242e8070de08c050200e0243c89cc1c08c050200e0242e80491208c050200e0242e800023014082d00e0242e73301c08c050200e2742e807023016720200e0242e8070230140e024340b84d807023014080380c2742e807023014080395a0242e84441c08c05038090d02e80710735c050200e0242e8
  | 8, 3, 3 => 0x702301408038092e82e807023015f10200e0242e80702301408038572742e80001c01408038093282e76241c08c050200e0242e807023014082e40e0242e808c0502102038092102e80d41c08c052d40803809807023580050200e0242e807005178084080e0242e8070050200e0248f0b84d88081c08c05020090f82e84441c014080380923c2e80702341c05038090d02e8070050200e0243223c2e807023014b80380911c2e8
  | 8, 3, 4 => 0xd41c014080380c0242e8070230155e020090f82e89dc1c08c050200e0242e80702301408024a90f82e80482301408038092742e807005020eb038e60242e807023014080389d5502e80481c08c050200c0242e80002301408038402742e707107014080380923c2e8048232ac050200e0242e80702301408038094bc2e80702301408038099d82e807023016750200e0242e80001c08c050209d0f82e70001c32c050200e0242e7
  | 8, 3, 5 => 0x702301408030090f82e80702301408038099ec2e84142301408038092102e804823014b80200e0242e8070230200e024a90c82e80711208c05038090d02e80727a08c050200e0242e8070050200e0300911c2e807023014080243e6002e807023014080380923c2e80702301408038099e42e80001c08c080389d0c82e79e01c08c050200e0242e80702301408038093f82e807023014083640915c2e808c050200e024402a42e8
  | 8, 3, 6 => 0x9f41c08c050200e0242e807023014080243e0d02e80001c08c820200e0242e708c05020eb038092102e807112014080380923c2e80727c08c050200e0242e808c0502062038092102e80d41c08c050200e0244780013608c050200e2742e707023014083640e2742e84801208c050200e0242e89901c08c050200e0242e807023014080396c0242e808c050200e030091002e80702301408038220242e83301c08c05020090f82e8
  | 8, 3, 7 => 0x8c050200e024840b82780001208c050200e0242e73301c08c08038090c82e80702301408039ba0242e807023014080243e5742e8070230200e030090c82e807023058280200e0242e808c050200e024400d02e83441c08c050200e0242e80001c014080300915c2e7
  | 9, 0, 0 => 0x43c1c08c050200e0242e80702301408038960242e80702301408038090b82780002301408038092102e707023014083ac0e0242e807023014081880e0242e80710508c050200e0242e807023014084080e0242e80702301408038092282e80702301408038090b8928070230145e0200e0242e80001c014080380923c2e707023058050200e0242e807023014240200e0242e80001c08c05038090d02e7070be08c050200e0242e8
  | 9, 0, 1 => 0x702301408038092a42e80001c08c050200e2742e707023014080380911c2e80d41c08c050200e0242e807023014b50200e0242e82b41c08c050200e0242e807023440050200e0242e80702301408038090b82580001c08c050200e0242e707023014b80200e0242e80702301408038092742e80711208c050200e0242e80702341c050200e0242e80702301408038090b84d84441c08c050200e0242e80702301408038090c82e8
  | 9, 0, 2 => 0x70e708c050200e0242e8070230a0050200e0242e807023014080385f0242e80003507023014080380970702301408038090f82e8070de08c050200e0242e80001c014080380c0242e70481c08c050200e0242e807023014083640e0242e80001c08c08038090c82e70002301408038091002e70001c08c05020090f82e707023014080380915c2e80702301408038090d02e83301c08c050200e0242e807023014080380c0242e8
  | 9, 0, 3 => 0x1208c050200e0242e70702301408038f30242e807023014080380923c2e83c01c08c050200e0242e80702301408038090b8648
  | 10, 0, 0 => 0x1c08c050200e0242e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xf2afc57e2bfc2ad2a6c0f458d0fffffffffffff7af5f7fabe7eff2afc57e2bfc2fd2bfe1f45ff0fffffffffffffafba6c0fef8d0cd5e3af1d7c3d52d593f8ba72fffffffffffffff3d7d7fcfafafabc92036fe2208f2a280fc58505736dfedb1ddf78f5f7fa3e7ef
  | 0, 1 => 0xfff9207ffe220ff2a281fc5850abcdb636ff7778fbb794fefdfbfffffffffffffff2bfe1fc5ff0abc92036fe2208fba280fef8505736dfedb1ddf70d5d7f83a7afffffffffffffff3d7d7fcfafaf5736dfedb1ddf78f5f7fa3e7efcd5e3af1d7c3dd3d793fcfaf2f
  | 0, 2 => 0xfffffffffffff7af5f7fabe7efffffffffffffffffffffffffffffffffffffffff303d61cc0fa0a28900362a2008d2a280f45850fbefe57efffe22200440080080fffffffffffffffffffffffffffffffffffffffafba6c0fef8d0cd5e3af1d7c3d52d593f8ba72f
  | 0, 3 => 0xfffffffffffff2ab0640aae0c0fffffffffffffafba6c0fef8d0ffffffffffffffffffffffffffffffffc900888fffffff010204fffffffffffffff2bfe1fc5ff05736dfedb1ddf70d5d7f83a7afffffffffffffff3d7d7fcfafaffffffffffffff7af5f7fabe7ef
  | 0, 4 => 0xf2afc57e2bfc22000440000080ffffffffffffffffffffffffffcd5e3af1d7c3d0200000080000ffffffffffffff3d7d7fcfafaffff9207ffe220fffe281fff850abcdb636ff7778f2b780fc5df0fffffffffffff7af5f7fabe7efffffffffffffffffffffffffff
  | 0, 5 => 0xcd5e3af1d7c3dd3d793fcfaf2ffffffffffffff220044008008045161ae191c1d50d593f83a72fdf7efffdf7dff22004400800805736dfedb1ddf2000440000080abcdb636ff7778fbb794fefdfbabc92036fe2200200000080000fffffffffffffff2bfe1fc5ff0
  | 0, 6 => 0xfffffffffffff2200440080080efdf3af7ffe3ddfffbbfffff7f0000000000000ddffbbff7ff7f32a1c50e283c22c286c03050d0fff9207ffe220afba280fef8500d503a81d403d02d401e0ba00ffffffffffffff2200440080080f2afc57e2bfc2fd2bfe1f45ff0
  | 0, 7 => 0xd503a81d403d02d401e0ba00f543249c900888704486b010204fffffffffffff72d5d7f8ba7affffffffffffff220044008008000000000000000c28280305050cd5e3af1d7c3dd3d793fcfaf2ff2afc57e2bfc2fd2bfe1f45ff05436dfc901ddf7045d7f0107af
  | 0, 8 => 0x45161ae191c1d50d593f83a72fcd5e3af1d7c3dd3d793fcfaf2ff2afc57e2bfc2fd2bfe1f45ff032a1c50e283c22c286c03050d003000024b000008b0200a2e040fffffffffffff2200440080080f2afc57e2bfc2fd2bfe1f45ff05736dfc90088878f5f7f010204
  | 0, 9 => 0x5226c56c21dc27821f61a047e0f2afc57e2bfc2ad2b7c0f45df0abcdb636ff77702004000800800000000000000ddffbbff7ff7f5736dfc90088870d5d7f010204fffffffffffff2200440080080f7bfdfffbbfdffdffffff7ffffdf7efffdf7dfffbf7f7fefefef
  | 0, 10 => 0x3049624b155708b1714a2e5ebcd5e3af1d7c3dd3d793fcfaf2fa8c920124e220870a0805c1810cd5e3af1d7c3dd3d793fcfaf2f0d503a81d403d02d401e0ba00ff2afc57e2bfc2fd2bfe1f45ff0efd92077fe220dffe281fff850f7bfdfffbbfdffdffffff7ffff
  | 0, 11 => 0xfffffffffffff7af5f7fabe7eff2a9007e2a200fd2a281f45850ffffe57ffffe22200440080080f7bfdfffbbfdffdffffff7ffffffffffc900888f3d7d7f0102045736dfedb1ddf70d5d7f83a7affffffffffffff2200440080080fbefe57efffe2ffbbfe1fefff0
  | 0, 12 => 0xfff9207ffe220fffe281fff8505736dfedb1ddf78f5f7fa3e7eff2afc57e2bfc2fd2a6c1f458d0fff9207ffe22022000000800000006df8001ddf00d5d7e03a7afc00e007003c00d103921c40f2032a1c50e283c22c286c03050d05736dfedb1ddf78f5f7fa3e7ef
  | 0, 13 => 0xcd5e3af1d7c3dd3d793fcfaf2fa8c920124e2208f2a2807c5850abc92036fe2208fba280fef850ffffffffffffffffffffffffffffffffc900888f3d7d7f010204efd92077fe220dffe281fff850efdf3af7ffe3ddfffbbfffff7f89482030d60208392000cea800
  | 0, 14 => 0xfffffffffffff2200440080080fffffffffffffffffffffffffffffffffffffffaf2a6c0fc58d0fffffffffffff2200440080080df7efffdf7dff2200440080080df7efffdf7dfffbf7f7fefefeffffffffffffff22004400800805736dfedb1ddf78f5f7fa3e7ef
  | 0, 15 => 0xddffbbff7ff7fcd5e3af1d7c3dd3d793fcfaf2ff2afc57e2bfc2fd2bfe1f45ff05736dfedb1ddf78f5f7f83a7affffffffffffff22004400800805736dfedb1ddf78f5f7fa3e7eff2afc57e2bfc2fd2bfe1f45ff0f2afc57e2bfc2fd2bfe1f45ff0
  | 1, 0 => 0x5736dfedb1ddf78f5f7fa3e7efefdf3af7ffe3ddfffbbfffff7f5736dfedb1ddf78f5f7fa3e7ef00000036ff7770000000fefdfb5736dfedb1ddf78f5f7fa3e7eff2afc57e2bfc2fd2bfe1f45ff05736dfedb1ddf78f5f7fa3e7eff7bfdfffbbfdffdffffff7ffff
  | 1, 1 => 0x6df8001ddf0001d7e0007affffffffffffff72d5d7f8ba7afefdf3af7ffe3ddfffbbfffff7ffff9207ffe220ff2a281fc5850f7bfdfffbbfdffdffffff7ffff5226c56c21dc27821f61a047e0fffffffffffff72d5d7f8ba7af000000000000000d401e03a00f
  | 1, 2 => 0xf2afc57e2bfc2fd2bfe1f45ff0a28d84362b7428d2b780f45df0fbeff77effff72200440080080abcdb636ff7778fba680fef8d0abcdb636ff7778fbb794fefdfb5736dfedb1ddf2000440000080cd5e3af1d7c3dd3d793fcfaf2fcd5e3af1d7c3dd3d793fcfaf2f
  | 1, 3 => 0xfffffffffffff2200440080080fffffffffffff2200440080080a8c920124e220870a0805c1810abcd3236ff6358fbb394fefd7bf2afc57e2bfc2fd2bfe1f45ff0cd5e3af1d7c3dd3d793fcfaf2ffff9207ffe220afba280fef850ffffffffffffffffffffffffff
  | 1, 4 => 0xffffffedb1ddffffffffa3e7ef00000000000000000000000000f2afc57e2bfc2fd2bfe1f45ff0ffffffc900888fffffff010204fffffffffffff2200440080080cd5e3af1d7c3dd3d793fcfaf2fcd5e3af1d7c3dd3d793fcfaf2ff7bfdfffbbfdffdffffff7ffff
  | 1, 5 => 0x5730006db000078f4201a3e040000000124e22000000005c1810fffffffffeaa8ffffffffffa54ffff3affffe3dffffbbfffff7ffff9207ffe220fffe281fff850ffffffffffffffffffffffffff5730006db000078f4201a3e040a69d8cb72b74a8d6f78af55df4
  | 1, 6 => 0xfff9207ffe220fffe281fff850ffffffffffffffffffffffffffefdfbef7fff7fdffffbfffffffffffffffffffffffffffffffffffffffc901ddffffffff0107af000000000000000d401e03a00fffffffffffffffffffffcfafafffffffffffffffffffffffffff
  | 1, 7 => 0xfffffffffffff72d5d7f8ba7afffffffffffffffffe6c1fff8d05436dfc901ddf7045d7f0107af00000000000000000000000000fffffffffeaa8ffffffffffa5454300049000007044001010000fffffffffffffafbb7d4fefdfbdf7efffdf7dfffbf7f7fefefef
  | 1, 8 => 0xfff9207ffe220fffe281fff850abcd3236ff6358fbb394fefd7b543496490155770455150105ab65971ae399e1d54dd9bf93b73fffffffffffffffffffffffffff00000000000000c28280305050ffffffffffffffffffffffffffffffffc900888fffffff010204
  | 1, 9 => 0x5736dfedb1ddf78f5f7fa3e7ef32a1c50e283c2ad2a6c07458d0fff9207ffe220220193e08072fffffffffffffffffffff090284fffb69fffeaa8fffeaebfffa54000496000155700015140005ab000000000000000000000000005a66e56c65de27a21f61a847e0
  | 1, 10 => 0xfbe9207efe220ffba281fef850ffffffffffffffffffffffffffdf7efffdf7dff2200440080080ffffffffffffffffffffffffffffffffc900888fffffff010204abcdb636ff7778fbb794fefdfbffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 11 => 0xc00e007003c00d103921c40f20ffffffffffffffffffffffffffffffffffffffffffffffffffffabc92036fe2208fba280fef850cd5e3af1d7c3dd303921cc0f200006df8001ddf0001d7e0007afffffffffffffffffffffffffff5736dfedb1ddf78f5f7fa3e7ef
  | 1, 12 => 0xfffdb67fff777ffff795fffdfbfff9207ffe220afba280fef850fffffffffeaa8ffffffffffa54ffffffc900888fffffff010204abcdb636ff7778fba680fef8d0ffffffffffffffffffffffffffffffffffffffffffffffffffffefdfbef7fff7fdffffbfffffff
  | 1, 13 => 0xabcfffb6fffff8fbbffefeffffabcb69b6feaa88fbaaeafefa54ffffffffffffffffffffffffff00001a800001dddffbbff7ff7ffffffffffffffafbb7d4fefdfbfff9207ffe220fffe281fff8505734966db155778f5715a3e5ebf2afc57e2bfc2f103d61c40fa0
  | 1, 14 => 0xffffffc9008887af5f7f010204cd58e571d61e2d3d6441cfa8805736dfedb1ddfa50a4c0541890efd92077fe220dffe281fff850894c3230d74358393114cead2bffffe57ffffe222004400800805736dfedb088878f5f7fa3e244fffffff9d7cbdfffffffcfaf2f
  | 1, 15 => 0xfff9207ffe220fffe281fff850fcfb69db4eaa8f74e8eb5d1a14abcda436ff7628fbb780fefdf0ffffffffffffffffffffffffff00000000000000cfc29e33f05fa8cfff924ffff870bdfe5c1fbffffb69fffeaa8fffeaebfffa54fff9207ffe220fffe281fff850
  | 2, 0 => 0xfbeff77effff7ffbbff5fefffb0006df8001ddf0001d7e0007afffffe57ffffe2fffffe1fffff0abcdb636ff7775244c2b090284ffff3affffe3dffffbbfffff7fcd582071d6020d3d6001cfa800996c7338d74b5a393154cead2b00000000000000000000000000
  | 2, 1 => 0xffffffff2bfcaffffffff55ff403049624b155708b1714a2e5ebfff9207ffe220fffe281fff850abcdb636fe2208fbb794fef850fcfb69db4eaa8f74e8eb5d1a14f2afc57e2bfc220d445e03a08f5736dfedb1ddf28b1754a2e5eba8c920124e220870a0805c1810
  | 2, 2 => 0x2081000208200ddffbbff7ff7fffffffffffffffffe6c1fff8d0fff9207ffe220fffe281fff850cd5e3af1d7c3d0e28280385050ffffffffffffffffffffabe7efffff3affffe3dffffbbfffff7fffffffedb1ddffffffffa3e7eff7bfdfffbbfdffdffffff7ffff
  | 2, 3 => 0xffffffffffffff303d61cc0fa0ffffffffffffffffffffffffff0d503a81d403d02d593e0ba72fdf7effc900888fbf7f7f01020447169ee5b1d5f58f5f3fa3e7efefdfbef7fff7fdffffbffffffff2a91afe2a21dfd2a29ff4585ffffffffdf7dfffffffffefefef
  | 2, 4 => 0xfffffffffffffa70a4c05c189000000000000000000000f6fd7bfffffffffffffafbb7d4fefdfb5730006db000078f4201a3e040ffffffffffffffffe6c1fff8d0f7bfdfffbbfdffdffffff7ffffffffffffbbfdfffffffff7ffffffffffffffffffffffffffffff
  | 2, 5 => 0xa8c920124e220870a0805c1810abcdb636ff7778fbb794fefdfbffffffdb4eaa8fffffff090204fffb69fffeaa8fffeaebfffa5432a1c50e283c228206402040c0abcdb636ff7778fbb794fefdfb5736dfedb1ddf78f5f7f010284543249c900888704486b010204
  | 2, 6 => 0xffffffedb0888fffffffa3e244ffffffdb4eaa8fffffff5d1a14cd5e3af1d7c3dd3d793fcfaf2ff2afc57e2bfc2fd2a6c1f458d0a8c920124e220870a0805c18100416df8101ddf0045d7e0107af5436dfc9008887045d7f010204abcdb636ff7778fbb794fefdfb
  | 2, 7 => 0xabcdb636ff7770ab1714aae5eb5736dfedb1ddf78f5f7fa3e7ef543249c900888704486b0102045736dfedb1ddf78f4641a3e0c0df7efff9d7cbdfbf7f7fcfaf2fffffffffffffffffffff0902845736dfc90088878f5f7f010204ffffffff2bfcaffffffff55ff4
  | 2, 8 => 0xffffffdb4eaa8fffffff5d1a14fffffff9d68a8fffffffcfaa045326d76cb1dd778b1f75a2e7ebfffffffffffff7244c6b090284000000000155700000000005abffffffc900888fffffff551a14abcdb636ff7778fbb794fefdfbeddf3af3dfe3dd7df9bfdfbf3f
  | 2, 9 => 0xfffb69fffeaa8fffe2c1fff850208100020820004080801010100006df8001ddf0001d7e0007afa8cfff924ffff870bdfe5c1fbf08402000440200200000080000cd5efff1d7dffd3d7d7fcfafaf00061a8001c1d000193e00072f0000000000000ddbbbb5f6ff7b
  | 2, 10 => 0xabcdb636ff7778fbb794fefdfbfff9207ffe220fffe281fff850a8c920124e220870a0805c1810fff9207ffe220fffe281fff850f6bfcdff2bfcafd6ffebf55ff4ffffffcf28bcafffffff3152d4fffffffffffffff2a6c1fc58d0
  | 2, 11 => 0xdd7e7bf9d7cbdf3d797fcfaf2f441208c100808504482b010204fffffffffffff22004400800805736dfedb1ddf2001d7e0007afabcdb624b15578fbb794a2e5ebabcdb636ff7778fbb794fefdfbffffffc900888fffffff010204
  | 2, 12 => 0xcd5e3af1d7c3dd3d793fcfaf2f00000024b15570000000a2e5eb5736dfe991c9d78f5f7f83a72f102041080008020000400000000000c500001c20000440000080abc92036fe2208fba280fef8505736dfedb1ddf78f5f7fa3e7efffffe57ffffe2fffffe1fffff0
  | 2, 13 => 0xabcdb636ff7778fbb794080080fff9207ffe220fffe281fff85000069e8001d5f0001d3e0007af8b4cb634f75778bb3714eeedebfbe9207efe220afba280fef850fffffffffffffa70a4c05c1890a8c920124e2200200000080000fffffffffffff224444a090084
  | 2, 14 => 0x5736dfc90088878f5f7f010204abcdb636ff7778fbb794fefdfbffffffc900888ffffffff7ff7ffffffffffffff22004400800800002498000888000086a000204fff9207ffe220fffe281fff850fff9207ffe220fffe281fff8500000000000000850a080541810
  | 2, 15 => 0x36ff7770000000aae5ebefdfbef7fff7fdffffbfffffffffffffc900888fffffff010204fffffffffffff22d445e0ba08ffffdb67fff777ffff795fffdfbfff9207ffe220fffe281fff8500006df8001ddf5045d7f0107affff9207ffe220fffe281fff850
  | 3, 0 => 0xa08900120a200850a0805418105736dfedb1ddf78f5f7fa3e7eff7bfdfc900888fdfffff0102041026df8801ddf2001d7e0007af0000000000000504482b0102040000000000000ddffbbff7ff7ff6bfcdff2bfcafd6ffebf55ff450224148008807000861000200
  | 3, 1 => 0xfaefe57e6ffe22200440080080f2afdffe2bfdffd2bffff45fff0006c50001dc20001d600007a0f2afc57e2bfc2fd2bfe1f45ff0fffb28fffea28fffeaabfffa54f7bfdfc900888fdfffff010204fffffff9d7cbdfffffffcfaf2ffaefe57e6ffe2ff2bfe1fc5ff0
  | 3, 2 => 0xfffb69c900888fffeaeb0102040d503a81d403d02d401e0ba00f0006df8001ddf0001d600007a0ffffffc9d48bdfffffff0ba20f00000036ff7770000000fefdfbfae9207e6e220ff2a281fc5850fff9207ffe220fffe281fd5850f2afc57e2bfc2fd2bfe1f45ff0
  | 3, 3 => 0xfbedb67eff777ffbb795fefdfbfff93afffe23dfffe29ffff85fffffffdb0aa88fffffff551a14ebc92076fe220dfba281fef8500000c500001c20000440000080f2afdffe2bfdffd2bffff45ffffffdb67fff777afbb794fefdfbffffffd9468a8fffffff4d0a04
  | 3, 4 => 0xf7bfdfff2bfcafdffffff55ff4fffffffffffff220045e08008ff2afc57e2bfc2fd6ffebf55ff4fff9617ffe2a0fffe2c1fff850fbeff77effff7ffbbff5fefffbfffffffffffff26084c0181090543249c900888704486b0102040006df8001ddf0001d7e0007af
  | 3, 5 => 0xabcdb6362b7428fbb794f45df057361aedb1c1d78f5b3fa3e76ffff9207ffe220fffe29ffff85f5736dfedb1ddf78f5f7fa3e7efefd92077fe2208fba280fef8505736dfedb1ddf78f5f7fa3e7efabcdb636ff7778fbb794fefdfbffff3affffe3dffffbbfffff7f
  | 3, 6 => 0xcd5e3af1d7c3dd7df9bfdfbf3fabcdb636ff7778fbb794fefdfbfff9207ffe220fffe281fff850fbe9207efe220ff2a281fc5850fff9207ffe220fffeaabfffa54a38d9636bb7578dbb794f6fdfbfbe9207efe220ffba281fef850fff9207ffe220fffe281fff850
  | 3, 7 => 0xf7bfdfffbbfdffdffffff7fffffffffffffffff2201d7e0807aff6bfcdc900888fd6ffeb010204543249c900888704486b010204abcdb630d74358fbb794cead2bfffffffffffff7af5f7fabe7effff9207ffe220fffe281fff850df7efffdf7dfff3d7d7fcfafaf
  | 3, 8 => 0xabcdb636ff7778fbb794fefdfbffffffdb4eaa8fffffff5d1a1400000036ff7770000000ceadab5736dfedb1ddf78f5f7fa3e7ef00000034f75770000000eeedeb5736dfc90088878f5f7f0102040410088100008004400a0100045736dfedb1ddf78f5f7fa3e7ef
  | 3, 9 => 0x193e00072fabcdb636ff7778fbb794fefdfbdf7efffdf7dfffbf7f7fefefef0006df8001ddf0001d7e0007afffffe57ffffe2ff2bfe1fc5ff0fff928fffe228fffe28bfff854fbe9207efe220ffba281fef8504516dfe191ddf50d5d7f83a7af
  | 3, 10 => 0x36bb7570000000f6fdfbffffffc900888fffffff010204a8c920124e22083020004c0800abcdb636ff7778fbb794fefdfb0000000000000ddffbbff7ff7f00001a800001d000001e00000f5736dfed21dca78f5f7fa147e4fff9207ffe220fffe281fff850
  | 3, 11 => 0xfffffffffeaa8fffffff090204ffffffcb08a88fffffff111214f2afc57e2bfc2fd2bffff45fff5736dfedb1ddf78f5f7fa3e7ef0006df8001ddf0001d7e0007afefddb677ff777dfff795fffdfb543249c900888704486b010204fffffffffffffffffffffffad4
  | 3, 12 => 0x5736dfedb1ddf78f5f7f83a7affff9207ffe220af2a280fc5850ffffffff2aa88ffffffff55a54fff9207ffe220fffe281fff850fffffffffffeaffffffffffff4efd92077fe220dffe281fff850ffffffc9008887244c6b010204000000062834200000003050d0
  | 3, 13 => 0xfff9207ffe220ffba281fef850fffffffffffff2200440080080ffffffffffebdfffffffffff7ffffb617ffeaa0fffeae1fffa500000000000000d9f7b3fe7ef6f0006d70001dd70001d740007ab32a1c50e283c22c286c03050d0abcdb636ff7778fbb794fefdfb
  | 3, 14 => 0xdd7e7bc900888f3d797f0102040d503a81d403d02900140aa00b0d503a81d403d02d40000ba000fffffffffffffffffffffd5ff4ffffffc90088872d5d7f010204ffffffc900888fffffff315254eddf3af3dfe3dd7df9bfdfbf3f884820104602083020004c0800
  | 3, 15 => 0xffffffc9448a8fffffff0902040000000000000000193e00072f5736dfedb1ddf7cfdfffb3f7ff0006df8001ddf0001d7e0007af0d503a81d403d02d401e0ba00fa8c920124e220870a0805c18100000000000000ddffba1f7ff7000000036ff7770000000fefdfb
  | 4, 0 => 0x8402000440200200000080000543249c900888704486b01020400000000d403500000000aa00b0006df8001ddf00015540005ab543249c900888704486b010204ffffffc900888fffffff01020400000036ff7770000000fefdfbabcdb636ff7778393514ceadab
  | 4, 1 => 0x5736dfedb1ddf78f5f7fa3e7effffffffffffff7af5f7f090284fffffffffffff7244c6b090284543249c9008882000040000000fffdb67fff777ffff795fffdfb32a1c50e283c22c286c03050d0abcdb636ff7778fbb794fefdfb0000000000000ddffbbff7ff7f
  | 4, 2 => 0xffffffffffffffffffffffffffebcfb676fff77dfbbfb5fefffbfbeff77effff7ffbbff5fefffb05101a819001d00d401e03a00fffffe57ffffe2fffffe1fffff000000000000008d2a280745850fffffffffffff2201d7e0807af0006df8001ddf0000440000080
  | 4, 3 => 0xffffffff2aa88ffffffff55a54d73edffdb3ddff9f7f7fe7efefcf5ebef5f7d7fdbf7f3fefefef000000124e22000000005c1810000000062834200000003050d0fffff77fffff7ffffff5fffffbefdfbef7fff7fd3d7d3fcfafaf00000000000008dbb394f6fd7b
  | 4, 4 => 0x1220c50c201c228206402040c0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeaa8fffffff090204df7efffdf7dfffbf7f7fefefefffff207fffe20ffffba1ffff70fffffffffffffa393554ceadab
  | 4, 5 => 0xfff9207f2a200fffe281f55850000000000000058f5b3fa3e76fffffffffffffffffffffffffff5736dfedb1ddf7821f61a047e00000000000000d1d793fc7af2f5736c56db1dc278f5f61a3e7e00000000000000ddfe281f7f850f7b9007fba200fdfe281f7f850
  | 4, 6 => 0x22818406283420c286803050d0fffdb67fff777fffe681fff8d0ffffffed21dcafffffffa147e4fffffffffffff7af5f7fabe7efffffffffffffffbf7f7fefefeffff9207ffe220f3d6001cfa80000000000000000000000f6fd7bffffffffffffffffffffffffff
  | 4, 7 => 0xd502001d402002d40000ba0005736dfe991c9d78f5f7f83a72ff3afd77ebbfd7fdbbff5f6fffbffffffffffffffffffffffffffffffffffffffffffffffcfafaffffffffffffffffffffffd5ff4ffffffffffffffffffffffffff000000000155700000000005ab
  | 4, 8 => 0xfffffffdf7dfffffffffefefefffffffffffffffffffffffffff32a1000e282002c28280305050fff9207ffe220fffe281090000ffffffedb1ddffffffff010284ffffffff2bfcafffffff010284ffffbefffff7ffffffbfffffff32a1c50e283c22000440000080
  | 4, 9 => 0xfffffffffffffffff7d5fffdfbfbeff77effff7ff2bfe1fc5ff0df7e3afdf7c3dfbf7b3fefef6f5736dfedb1ddf78f5f7f010284ffffffffffffffffffffffffffffffffffffffff3d6441cfa880df78207df6020fbf6201efe840ffffffffbbfdfffffffff7ffff
  | 4, 10 => 0xfffffff903c88fffffffc50f2400000000d403500000000aa00bfff9206db0000fffe281a3e040f7bfdfffbbfdffdffffff7ffffffffffffffffffffffffffffff0000000000000dd2bba1f45f70ffffffffffffffffffffabe7ef09403200d403502900140aa00b
  | 4, 11 => 0xefdfbef7fff7f8fbb794fefdfbfffffff9d68a8fffffffcfaa04fffffffffffffffbbff5fefffbfffffffffffeaffffffffffff4fbeff77effff7afbb7d4fefdfbfffd327fff635ffff395fffd7b0d503a81d403d0200000080000ffffe57ffffe2fffe6c1fff8d0
  | 4, 12 => 0xfff9207ffe2207af4201abe040fffffffffffff7a21f61a847e0fffffffffffff2ab1754aae5ebffffffc901ddffffffff0107afdf7efffdf7dff7af5f7fabe7effffffffffffffaf2b7c0fc5df0fffffffffffffffffffffffffff7bfdfffbbfdffd2bfe1f45ff0
  | 4, 13 => 0xd503a81d403d02d401e0ba00ff7bfdfffbbfdf78f5f7fa3e7effff92079d6020fffe281cfa800fffffffffffffffffffffffffffffffffffffffffffffffffad4fffffffffffffffffffffffffffffda47fff762ffff781fffdf0ffffffffffffffffffffffffff
  | 4, 14 => 0xffffffffffebdfffffffffff7f5736dfed21dca78f5f7fa147e4df7efffdf7dfffbf7f7fefefefffffffffffffffffffffffffffffffffe991c9dfffffff83a72fffff3affffe3df3d793fcfaf2f32a1c50e283c22c286c03050d0f7bfc57fbbfc2fdfffe1f7fff0
  | 4, 15 => 0xffffffedb0888fffffffa3e244ffff3affffe3dfffe281fff850fffffffffffff7af4641abe0c0ffffffffffffffffffe1fffff05736dfedb088878f5f7fa3e244fffffff9d7cbdfffffff090204
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc07e03fc0000000000000003f007803c00338347660060e1f00fc07e03fc0fc03fe1f00ff003f007803c00303b80000e7000cc0e3871c3c3c0000000000000fc0ff87fc3ffcc3c3819cf8f0e03c000003c0000000000000000033007803000338347660060e1
  | 0, 1 => 0xfff0007ffc000fc00001f0000003cdb6003f33303bb7940e7cf9fc0ff87fc3ffcfc03fe1f00ff003c000003c00003b80000e700003300780300030000000000000fc0ff80003330c3c38180e0c08033007edb0ccf3834767a1e3e7cc0e3871c3c3cc3c3819cf8f0e
  | 0, 2 => 0x3f007edbcccf3834767a1e3e7fc0ff87fc3ffcffc3ff9ff8ffefffffffffffffc003801c00f0000000000000000000000000000f3cfc07e3ffc00000000000000ffffff803f333ffffffe0e7cf903f007edbcccf03b80000e7000cc0e3871c3c3c0000001818306
  | 0, 3 => 0xfffffffffffff0030000006000fffffffffffff03b80000e7000fc0ff80003330ffc3ff80e0cf8ffffff8000000ffffffe000000fc00007fc0cccfc00001f00300033007edb0ccf0000001818306ffffff803f333c3c38180e0c08ffffff803f33338347660060e1
  | 0, 4 => 0xf00fc07e03fc0000000000000003fdb7803f33303bb7940e7cf9cc0e3871c3c3c0000000000000fffffffffffffc3c3819cf8f0efff0007ffc000fffc001fff00003cdb6003f3330003780000cf0fffffffffffff38347660060e103f007803c0033bbc7660e70e1
  | 0, 5 => 0xc30000303003830100e0c08fffffffffffff000000000000000000000000000000000000000cf3e3ff1f3c3f00000000000000330078030003000000000000003c006003c00303b80000e700003c000003c0000000000000000ffffffffffffffc03fe1f00ff0
  | 0, 6 => 0x3f007edbcccf0000000000000cc0e3871c3c3cc3c3819cf8f0e0000000000000fffffffffffff33f1c78e3c3c33c3c7e63070f103f000003c00003b80000e70000ff03f81fc03f03fc01e0ff00fffffff803f3330000000000000000d80000330038037e0000cf0
  | 0, 7 => 0xff03f803c03303fc01e0e7009fc3249ffc0cccfc4486bf18306fffffffffffff0000000000000fff007fffcccf000000000000003f007803c0033c3c7e63070f1cc0e380003030c3c38180e0c08f00fc00003300fc03fe0000cf0fc3fffffc3ffffc47ffff18fff
  | 0, 8 => 0x6180c0c0000001818306cc0e387003c30c3c3819ce0f08f00fc06c03fc0fc03fe1a00ff033f1c7803c3033c3c7e60070f10300000030000003000000600003fdb7803f33300000000000000000006c00cc03800761a003e003300780000003834766000000
  | 0, 9 => 0x38007600000e0f00fc07e03fc00003780000cf003cdb6003f33300000000000000000000000000ffffffe0e7cf903300780000000000000000000fffffffffffff0000001f18306f00fc00003300fc03fe0000cf0cf3e3f8033033fbf7f7e0e6ce9
  | 0, 10 => 0x30006003000300307040060e1000000000000003800000e0000fccff87fcfffcc7cb899ff9f1ecc0e3871c3c3cc3c38180e0c080ff03ffffccff03fc01ffff30ff00fc07e03fc0fc03fe0000cf003c00061bc00003b80018ff000f33fc7fe33fc3fc37fe7f06ff1
  | 0, 11 => 0xfffffffffffff3834767a1e3e7f000007e00000fc00001f00000ffffc07ffffc00000000000000f00fc07e03fc0fc03fe1f00ff0ffffff8000000c3c38180000000000006d80ccc000000181830603fdb7edbffff0000000000000f3cfc07e3ffc0ffbbfe1fe7ff0
  | 0, 12 => 0xfc00007fc0000ffc0001ff80000000006d80ccc3800761a183e6f00fc07e03fc0fc00001f00000fff0007ffc0000000000000000000fff8003fff03ffffe0fffffc00e007003c00c003801c00f0033f1c7fffcfcf3c3c7e7f1f3f7033007803000300307040060e1
  | 0, 13 => 0xcc000071c0c0cc3c0001cf8306fccff8124f330ffffffe7e7cf9000000000000003800000e0000fff007fffcccffffc001fff306fc0ff80000000c3c381800000003c000003c00003b80000e7000cfce3871ffc3cc3fb819cfff0e000000000000003800000e0000
  | 0, 14 => 0xfc0ff87fc3ffc000000000000003f007edbcccf3bbc767aff3e7fffffffffffff0000000000000fffffff1fff3f0000000000000cf3e3ffdf3cff0000000000000cf3e3ff1f3c3ffbf7f7fcfefeffffffffe3fff30000000000000033007ec30cc33834767a063e1
  | 0, 15 => 0x7fc0cccfffffffffffffcc000071c0000c3c0001cf8000f00fc07fc3fccfc03fe1f18ff603300780300033834766000000ffffffffff3330000000000000000000000000038007600000e0f00fc07e03300fc03fe1f00cf0000d806c03fc038037e1a00ff0
  | 1, 0 => 0x33007edb0ccf38347660060e103c000003c00003b80000e7000030006003000338307640060e10000007ffffff0000001ffffff033007e1b0c0f383476781e3e7f000007e00cc0fc00761f003e0033007800000038347660000e0033007803000338347660060e1
  | 1, 1 => 0xfff8003fff0003ffe000ffffffffffffffff000000181830603c00061bcc0c03b80018ff306fc00007fc0000fc00001f00000f33fc78033303fc37fe6006cf10000006c00cc03800761a003e0ffffff803f333000000000000003f007803c00303fc01e0ff00f
  | 1, 2 => 0x38007600000e0000d8000033000003780000cf0f3cff67e3fff3000000000000003c006003c00303b80000e7000000db0000333003837900e0cf8033007edb0ccf0000000000000cc0e386183c3cc3c38198f8f0ecc0e3871c3030c3c3819cf8c08
  | 1, 3 => 0x3f007803c0030000000000000ffffffedbffff0000000000000fccff8124f330c7cb8985e1c1803c000003c00003b80000e7000f00fc07003f00fc03fe1c00ff00000006180c0c03800018f830603f0006dbc00003b80000e7000fc0ff87fc3ffcfc03fe1f18ff6
  | 1, 4 => 0xffffff8030003ffffffe0060e10000007fc0ccc0000001f18306f000007e00000fc00761f000e0fc0ff80000000ffc3ff8000000fff007fffc0030000000000000000c306183c3c03830118f8f0ecc0e387fc3cfcc3c3819ff8f0ef00fc07f83fccfc03fe1f18ff6
  | 1, 5 => 0x33000003000038340000060000000007fcfffc0000001ff9f1efffffffffc000ffffffffff000fff0007ffcc0cfffc001fff306fff000003c000fffc0000e7000ffffff927f333ffffffe5e7cf90330006db00003834001a1e0000c3d8981c330c004778a018cf6
  | 1, 6 => 0xfff0007e3c000fffc001fe7000ffffff8003330ffffffe0e0cf8cfcfbe71fff3fc3fbf9dcfffff03fdb7803f3333bbf7f60e7cf9ffffff8003333ffffffe000cf9000000000000003fc01e0ff00fffffff803f333ffffffe0e0c08fff007fffc003fffc767fff0e1
  | 1, 7 => 0xfc0ff87fc3ffc0000001818306ffffffffffffffffc001fff000fc3fff8003333fc47ffe000cf9fc02487fc0cccc440809f1830603f007803c0003bbc7660e7000fc30007fc0000fc44001f1800003fdb7edbffff03bb7940e7cf9cf3e3ffdf3cfffbf7f7fefefef
  | 1, 8 => 0x3f0006dbc0003bbc001aff00003cc30003f03003bb0100e7c08fc3db67fc3333fc47795f18cf930c1c0638cf0c0408081919316cfffbf803f333fbffffe0e7cf900000000000003c3c7e63070f1ffffff803f333c3fbf9c0e7cf903fdb780000003bbf7f6000000
  | 1, 9 => 0x33007fff0ccf3834767f1e3e733f1c78e3c3c3ffffffe7e7cf9fff0007ffc0000003ffe000ffffffffffffffffffffffe000000fff249fffccccfffc86bfff306000db600033330003794000cf90000006d80ccc0000001a183060cc0386c4ccf03bc8779ae13e8
  | 1, 10 => 0xf3c0007e3c000ffb8001fe7000f3fff7803f333ffbfff60e7cf9cc0e387dc3cfc0000000000000fff007803c003fffc7660e70e1fff0078000000fffc76600000003c006003c00303b87040e70e1fffffffffffffffffffe0e7cf9ffffff803f3333bbf7f60e7cf9
  | 1, 11 => 0xc3fe07f03fc03c03f807c07f01fff007fffcccffffc767fff3e7ffcffe003f333fffbffc0e7cf903c0007ffcccc03b8001fff306cc0e3871c3c3cc003801c00f00000fff80033330003ffe000cf903fdb7edbffff3bbf7f7afffff033007edb00033834767a1e0e1
  | 1, 12 => 0xfffdb67fff333ffff795fffcf9fff0007ffc00003b80000e7000ffffff803c000ffffffe0e700003f00780000003bbc76600000003cdb6003f33303b80000e7000fffffff1fff3ffffffffcfffffffffff803c003ffffffe0e70e103cdb6003f33303bb7940e7cf9
  | 1, 13 => 0x3cfff803ffff03bbffe0e7fff03c249803cccc03b886a0e7306fffffffe3fff3ffffffffe7ff900003f800003fffffffffffffffffffffffffff03bb7940e7cf903f000003c0003bbc0000e70000330066db00033834705a1e0e1f00fc07e03fc0c003801c00f00
  | 1, 14 => 0xffffff80000003834766000000cc01c7f1c03c3c3c07e7cf80f1033007edb0ccfc7cb8985e1c18cfc00071fc000c3f8001cff000000c30000303003830100e0c08fc0fc07fc3fc0000000000000003300780300003834766006000fffffff1c3c3cfffffffcf8f0e
  | 1, 15 => 0xfff0006dbc000fffc001aff000fcfff9ffcfffcffcf8fbff9f1e03cd80003f30003bb7800e7cf0ffffffedbfffffffffffafffff00000000000003ffc7fe3ff0fffcc007924cccfc7c87665e13e7fff249803c000fffc86a0e7000fff0007ffc000fffc0000e7000
  | 2, 0 => 0xf3cff67e3fff3ffbbff5fe7ff9000fffffc3fff0003ffff18fffffffc07ffffc0fffffe1fffff003cdb6003f333fc4486bf18306fff0007ffc000fffc001fff000cc000071c0000c3c0001cf8000303c718e030f03f870723e0c0803f007803c003003c006007001
  | 2, 1 => 0xfffffffe03fc0ffffffff00ff0ff024e1270003c470f0c5060e1fff0007ffccccfffc001fff30603cdb6003c00003bb7940e700000fdb1ed8fffc3b8f0f3af9f1ef00fc07e03fc003fc01e0ff00f033007edb0ccf00307040060e1fccff8000f330c7cb8980e1c18
  | 2, 2 => 0x30c1c0020c300ffffffffffffffff007fffc003fffc001fff000fff00071fc000fffc001cff000cc0e3871c3c3c3c3c7e63070f1ffffff803f333ffffffe0060e1fffe387fffc3cffff819ffff0effffffedb0ccffffffffa1e3e7f33fc7ffb3fcffc37fe7f1eff7
  | 2, 3 => 0xfc0ff87fc3ffcc003801c00f00fffdb7803f333ffff7f60e7cf90ff03f81fc03f03ffffe0fffffcf3e3f8000000fbf7f7e00000003000661b0c0f003070581e3e703cdb661bff3f03bb7958ffffff0003ffe0003ffc0001ff0000fffffff8033033ffffffe0e6ce9
  | 2, 4 => 0xfffffffffffffc403880500c100000007fc0ccc0000001ffffff03fdb7803f33303bb7940e7cf9033ff86db33303837899a1ec18fff007fffcccffffc001fff000033007edb0ccf3834767a1e3e7ffffff8033303ffffffe006cf1ffffffffff333ffffffffffcf9
  | 2, 5 => 0xcdb0000f330038b0900e1c18030db6003333303b37940e6cf9ffffff924f330ffffffe000000fff001fffccccfffc063fff30633f1c78e3c3c338347662060e103cdb6003c00303bb7940e70e103300780300033834766000000fc32498000000fc4486a000000
  | 2, 6 => 0xffffff8030000ffffffe006000ffffff924f330ffffffe5e1c18cc0ff871c3f3cc3c3899cf8f1ef000007e00cc0fc00001f00000fc0ff81243330c7c38985e0c180c3fff81c3fff0047ffe018ffffc3fff8000000fc47ffe000000ffcffe127f333c7fbf9c5e7cf9
  | 2, 7 => 0x3cdb6003f33300307040060e1ff324ffff0ccffc74f6ff1e3e7003001ed80ccc3804063a18306033007edb0ccf3834001a1e000033c3780030303bb77760e0c08ffffff803f333ffffffe00000000000000000003800760000000ffffff8003300ffffffe000cf0
  | 2, 8 => 0xffffff800f330ffffffe0e1c18ffffff8000000ffffffe0e00000300066c30cc33830765a063e1fffffffffffffc040809c183060000007fc3fff0000001f18fffffffff8000000ffffffe5e1c1803cdb6003f33303b87040e70e1fc0ff873c3f3cc7c3899df8f1e
  | 2, 9 => 0xfff249fffccccfffc001fff00030c1c0020c3000408080101010fc0fff9243fffc443ffe500ffffccfff924ffffc7cbffe5e1fff0ff03f807c03303fc01e0e7009cc0ffff1c3fffc3c3fffcf8fff000e380003c3c0003818000f0e0000000000000ffbbff5fe7ff9
  | 2, 10 => 0xfc02481240000c44080850000003cdb6003f33303837900e0cf8fffff87fff330ffff899fffc18fcc000124c000c7c80005e1000fff0007ffc000ffc0001ff8000fc0fc87fc3fccfc43fe9f18ff6ffffff803c303ffffffe0070f1ffffffffffffffc00001f00000
  | 2, 11 => 0xff800033300003898000c18fc3e79ffc3cfcffc787bff8f0ecc020871c0c0cc040809c18306fffffffffffffc440808500000033fffedb3fff0003ffe000fff03cdb6003000303bb7940060e103cdb0003f33003bb7900e7cf8ffffff9240000ffffffe500000
  | 2, 12 => 0xfc0e7873c3c3cc7c3819df8f0e0000006db0ccf0000001a1e3e7033007800000038347660000003030418e000c03c04062300000000fff80033f30003ffe000cf9ffc000127c000c7f80005e70000330006db0ccc3834761a1e3e6fc0fc07fc3fc0ffc3fe1ff8ff0
  | 2, 13 => 0x3cdb6003f33303bb794000000fff0007fc0000fffc001ff8000000fbe0003f3f0003f9c000fff030c36003303303b37140e6ce9f3c0007e3c00003b80000e7000fffffffffffffc7cb8985e1c18fccff8124f3300000000000000fffffffffffff004400a018006
  | 2, 14 => 0xff324f8000000fc74f6e00000003cdb6003f3330033784006cf1ffffff8000000ffffffe0e7cf9fffffffffffff003c0060070010002498000ccc000086a000306fff0007ffc000c3f8001cff000fff2487ffc000fffc809fff0000000000000000c7cb8985e1c18
  | 2, 15 => 0x7ffffff0000001a1e3e7cc0fb871c3f3cc3c3f99cf8ffeffffff803c003ffffffe007001fffffffffffff003400601e00703fdb66dbf3333bbf795affcf9ffc0007ffc000fff8001fff000000fff8003ffffc47ffff18ffff3f0007fbc000ffbc001fff000
  | 3, 0 => 0xf00fc01203300c403880500c10033007edb0ccf3834001a1e306f00fc00000000fc03fe0000000303fff8e03fff3c07ffe300fff0000000000000fc4486bf183060000000000000fffc767fff3e7fc3fc9ffc3fccfc47febf18ff6f002407e00cc0fc00861f00300
  | 3, 1 => 0xfccff87e4fff00000000000000f00ffffe03ffffc03ffff00fff000fc00003fc00003fe0000ff0fc0fc87e43fc0fc43fe9f00ff0fff2087ffcc0cfffc809fff306f33fc78000000fc37fe6000000ffffff8003030ffffffe0e0c08fccff87e4fff0ffcbff9fe1ff8
  | 3, 2 => 0xfff2498000000fffc86a0000000ff00781fc00f03fc0060ff007000fff8003fff0003fe0000ff0ffffff803c033ffffffe0e70090000007fc3ffc0000001ff8ffefcc0007e4c000ffc8001fe1000fff0007ffc000fffc001f00000f00ff87e03ff0fc03ff9f00ff8
  | 3, 3 => 0xf3cdb67e3f333ffbb795fe7cf9fff007fffc00ffffc007fff007ffffff9203300ffffffe500c10c3c000703c000c3b8001ce70000001c780003c300007e60000f1f00ff87e03ffcfc03ff9f00ffefffdb67fff33303bb7940e7cf9ffffff9043030ffffffe4e0c08
  | 3, 4 => 0x33d87800330038377e6000cf0fffffffffffff000001e00000ff00fc07e03fc0fc47febf18ff6fff041fffc0c0fffc063fff000f00ff07e03ff0ff83ff1fe0ff8fffffffffffff0408080101010fc3001ffc0cccfc44063f18306000ff80003ffc0003ff8000ffe
  | 3, 5 => 0x3cdb6000330003bb794000cf00330006db0c0c3834001a1e306fff0007ffc000fffc01ffff00f03f007edbcccf383c767a1f3e7cfc00071fc00003b80000e70000300066db0ccf3830765a1e3e703cc36003f03303bb7140e7ce9fc0e387fc3c3cffc3819ff8f0e
  | 3, 6 => 0xcc0e3871c3c3cc7cb899df9f1e03cdb66dbffff03bb795affffffff0007ffc0003bbc001aff000f3c0007e3c000fc00001f00000fff0007ffc000fffc86bfff306030d8600333030033784006cf1f000007e00000ff80001fe0000fff0007ffc000fc34001f1e000
  | 3, 7 => 0xf33007ffb0ccffc34767f1e3e7fffffffffffff0003818000f0efc3fc98000000fc47fea000000fc3ff9ffc3ffcfc478fbf18f1e03cdb6000303003bb7940e0c08fff007fffcccf3834767a1e3e7ff30007ff0000fff4001ffe000cf3e3ffdf3cffc3c3819cf8f0e
  | 3, 8 => 0x3cd86003f30303bb7840e7cf1ffffff924c000ffffffe5e10000000007ffffff0000001cf8f0e033007ed80ccc3834767a183e60000007df3cff0000001efefef033fff80000003837ffe0000000c300981c000c004400a018006033007edb0ccf3800761a183e6
  | 3, 9 => 0xff800033300003ffe000fff03cdb6000333003bb7940e0cf8cc0e387dc3cfcfbc3f79ef8fee000db78003fff00037f6000fffffffc07ffffc0fc03fe1f00ff0fff009fffc00cfffc00bfff00603c0006c3c0003bb8001ae7000000fffe183fff0003fff818fff
  | 3, 10 => 0x7fb3fcf0000001f1eff7ffffff8003330ffffffe000c18fccff8124f330c3c38184e0c0803cffe003f33303bbf9c0e7cf90000000000000ffc3ff9ff8ffe00003f800003f000001e00000f033007800000038347660000e0fff007fffc003fffc007fff001
  | 3, 11 => 0xffffff803c000ffffffe000000ffffff820c300ffffffe101010f00fc07e03fc0fc03ffff00fff033fffedb3fff3837fffa1efff0000078000ccf00007660003e7cfcdb671ff333c3fb795cffcf900300180000003804062000000ffffff803f333ffffffe0e7000
  | 3, 12 => 0x33007edb0ccf3834767818306fff0007ffc0000000000000000ffffff8000000ffffffe000000cff0007dfc000fbfc001eff000ffffff803f300ffffffe0e7cf0cc000071c0000c3c0001cf8000ffffff8000000fc4486a0000000000007ffcfcf0000001f1f3f7
  | 3, 13 => 0xfff0007ffc000ffb8001fe7000fffffffffffff0003898000c18ffffff803f030ffffffe0e7c08fff2407ffccc0fffc861fff3000000000000000fbf7f7fefefef000ff60003ff30003ff4000ff903f1878c3c3c3383c7e62070f103cdb6003f33303bb0100e7c08
  | 3, 14 => 0xfc3e798000000ffc787a0000000ff03f81fc03f03b80140e70090ff03f81fc03f03fc0000ff000ffffff803f333ffffffe000cf0ffffff80000000000000000000ffffff8000000ffffffe3070f1fccff873cff3cc7cb899df9f1ecc0e381043030c3c38184e0c08
  | 3, 15 => 0xffffff804c030ffffffe0e100800000000000000003ffe000fff033007edb0ccf3c3c7e7b1f3f703ffff803ffff003fffe007fff03f03781bc03f03bc0160ff00fffffff927f333c7ff89e5e7c190000000000000fffffe1fffff00000007ffcccf0000001fff3e7
  | 4, 0 => 0xcc038004c03003c80180e1008fff24ffffcccffc7c86ff1f3070000007ffccff0000001fff30f000fff8003fff0003794000cf9fc02487fc0cccfc40869f18306ffffffffc0cccffffffff183060000006dbffff0000001afffff03cdb6003f33303830100e0c08
  | 4, 1 => 0x33007edb0ccf003070581e3e703fdb7803f3333834766000000ffffffffffffffc4486bf18306fc3249ffc0ccc0000000000000fff0067ffc003fffc705fff0e133f0078e3c0c33c3c7663070e103fdb7803f33303bf7960e7cf900000000000003bbf7f7afffff
  | 4, 2 => 0xffcffe7fffffffffbffdffffffc3cfb6703ff33c3bbf95ce7ff903cdb66c3fff33bbb7f5ae7ff903300781b000f003400601e007fff0007ffccc0fffc761fff3e00000000000000ffffffe7e7cf9fffffffffffff0003ffe000fff000fff8003fff0000000000000
  | 4, 3 => 0xfffffffe00000ffffffff00000c33e07fdb3ccff837f67e1efe7cf0e3e71f3c3fc3f3f1dcfefef000000124f33000000005e1c180000000e3c3c300000003070f1fffff67fffff3ffffff5fffff9cfcfbe71fff3fc3c3819cf8f0e000000000000003bb7940e7cf9
  | 4, 4 => 0x330078c300c338347662060e1ffffc7fffffcffffffe7fffff7ffffffffffffffffc767fff3e7fffffffffffff3bbf7f7affffffffffffffc000ffffffe000000033c37edb3cff3bb7777afefeffffe007fffc00ffff801ffff00fffffffffffff03830100e0c08
  | 4, 5 => 0xfff0007e00000fffc001f0000000000000000003834767a1e3e7f3fff7ffbffffffbfff7ffffff033007edb0ccf3800761a003e00000000000000c3c3819cf8f0e0330006db0cc03834761a1e3e00000000000000fffc001fff000f330007fb0000fc34001f1e000
  | 4, 6 => 0x3c186003c30300387840070f1fffdb67fff333fffc001fff000ffffffec00cc0fffffffa003e003fdb7edbffff3834767a1e3e7ffffffffffffffbf7f7fefefeffff0007ffc000c3c0001cf800000000000000000000001ffffffffffffffc3ffcfffffffff8ffe
  | 4, 7 => 0xff00001fc00003fc0000ff000033007e180c0c3834767818306f30fc67e33fc3fc33fe5f06ff1fffffffffcccfffffffffff3e7ffffffffffffffffffffcf8f0efffffffffffffffffffff00ff0cfffbffdffffffbfffffefffff0000000003fff0000000000fff
  | 4, 8 => 0xfffffffdf3cfffffffffefefefffffffffffffffc37fe7f1eff733f0000e3c0003c3c000307000fff0007ffc000fffc000000000ffffffedb0ccfffffffe000000fffffffe03fc0ffffffe000000ffffbe7ffff3ffffff9dffffff33f1c78e3c3c30000000000000
  | 4, 9 => 0xfffffffffffffffff795fffcf9f3cff67e3fff3fc03fe1f00ff0cf3e387df3c3cfbf7819efef0e033007edb0ccf3834766000000fffffffffffffc3fbf9dcffffffffffffffffffc3c0001cf8000cf30007df0000fbf4001efe000ffffffffb3fcfffffffff1eff7
  | 4, 10 => 0xfffffff003c00fffffffc00f0000000001fc03f00000000ff00ffff0006db0000fffc001a1e000033d87edb3fcf38377e7a1eff7fffe3fffffcfffffff7fffffef0000000000000fc03fe1f00ff0ffffffffffffffffffffa1e3e703c036003c03303b80140e7009
  | 4, 11 => 0xcfcfbe71fff3f03bb7940e7cf9fffffff1c0000fffffffcf8000fffffffffffffffbbff5fe7ff9fffffffffffc0ffffffffffff0f3cff67e3fff303bb7940e7cf9fffc307fff030ffff011fffc080ff03f81fc03f0000000000000ffffc07ffffc0fffc001fff000
  | 4, 12 => 0xfff0007ffc0003834001a1e000fffffffffffff3800761a003e0fffffffffffff00307040060e1ffffff8003fffffffffe000fffcf3e3ffdf3cff3834767a1e3e7fffffffffffff0003780000cf0fffff87fffffcffffff9fffffef33fc7ffb3fcffc03fe1f00ff0
  | 4, 13 => 0xc003801c003c03c00180f800ef33fc7ffb3fcf3834767a1e3e7fff00071c0000fffc001cf8000fffffffffffffffc3ff9ff8ffefffffffffffffffffffffff000fffdb7fffffffffff7f7fffffffffd807fff300ffff781fffcf0fffffffffffffffff819ffff0e
  | 4, 14 => 0xffffffffffc3cfffffffffff0e033007ec00cc03834767a003e0cf3007fdf0ccffbf4767efe3e7ff3ffffff3ffffff7fffffefffffffffe180c0cfffffff818306fffe387fffc3cc3c3819cf8f0e3001c00e003c03c007e03000f0f33fc07fb3fc0fc37fe1f1eff0
  | 4, 15 => 0xffffffedb0000fffffffa1e000fffe387fffc3cfffc001fff000fffffffffffff3834001a1e000ffffffffffffffffffe1fffff0033007edb00003834767a1e000fffffff1c3c3cffffffe000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 638 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 638 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 638 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 638 then wireAt i else 0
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
  | 6 => 44
  | 7 => 433
  | 8 => 373
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfc3a416ff94cd436f6b22716f0f8f879e392bed3e0b8a0f8d9ee5505d3ce640fc99cd16eb77a1789b398443bb1a72306b0e4376ba649dfaca5c85307a5a238e2a2b3650ba2859d92960d161491b392128f8507378ea6f3338d5e3b5485f8cb058457a01b7eab1caf7d38d78c6221c97b4f68d7bc44cfdaf93647522a32abe6ee31a02d052ff8d31d2a0ba35216fa0b4513423d730fc615a70de591430805ba1c0767e006075abee602941f4d013a6b22
  | 7, 0 => 0x26c667ec26bde4b6265d76572604191425e4dc9e23f414232347de0122fe1ce922f79af422ee679720e0c9552093dea72086e9f0205e06a11f57c14d1e8327411e3e88b51dc9027c1bf5e1041bd09ae21a7c3e5219f6988819a372361838238b17c60b0317aac0af1720c06616fa6d0e15e7beba14a557e014a526e3146ac20b137d159a1339c75f127e368512244500120d0f3e1032e0a2102d253b0f582ba20eb4685e0dedc9ef0dac57240d69f8b30c51f0e90c2bd6c40bf4fa6f09d1cbb009bd39680803676207c4f17b06ec47760587632c057f31cc04f4c3f404597f0c04311bd204243801029b16b602608f5601fd467d01c0a2e7006590fa0013caee
  | 7, 1 => 0x4816ac1647c9ec2247c2e0ae47a53b24470d966146ccef2a4606bc534519501c440954f442d1484942c406de42890576418fb1e940f555e240cb0ceb4062af31405479233f6b435b3e02b9c43d3515db3c0f25153bdd40a63adea3863a6dfa2b3a5fb7b839cd456f39a5ec16395d73d238ae67c7377d40033686c1fc33a87e5b33a2557d335a973e334f319c3334c96332f7a62632d18c01321b92e7313979af30f9a46630be6335305d900f2fa98a592dc2dfc42d8fa4172d6203c12cc851652c8ff57a2c5edd722bac78282ba14e5f2b6264c42b41ce8e2aafe87f2a9d14172a2fc90329e3487529689b0729519a2028a985ec2890f6602866c5e2284ff707
  | 7, 2 => 0x709007b36e295eb96e21c6c16e13287e6e1219f96e0ebe566def1a866de45cc86d9071996d53d52f6cf2dada6cf2899a6bbd940c6ba53ddb69c6793a69b5203f69982383695d184866411bde6530fa7364cfab4a647e4f74640b0b2163e0daa363bac07e6351ed8062c734b96298b1d16212ade961c56d4a614341506075211c601628c45fe3ce355f1a0c2a5e0928005dcf6f935d81b6995d35aad35cdd937c5cb7b4485ca815a85c6039bc5acaf7bb5a659f5159beda5659b50b9859b2f5d3583e83c6551ed2a553e2c5295391adec52c2d72051e58c52508cb812505711a44f746b474c30b8a94c2370244b89390949dd75b749c4734949b8a2bf49546457
  | 7, 3 => 0x9181ceca90faa9729021a2cd8fe4f7088e758db28df3f5888c939ae38abfe65b8ab5742a8a965e518a89fb0789e4be1f89c5d390894e59f7890870db88db1f0e88abae2b8698f62585ad787d858d57f88544393085325e86848f9194847892e484554d61842ce847840328a083d55b4e83b3d10983b1fbbd83abaf39832b797f82fc66b882649a20815d8ac980b883f780b0623380761e007fb32b7e7f7740317f172dab7ebd748f7db1c9787cfd474b7cea26557b92d5907b917a6e7ae5581c79f6d08479a807f8786f453978273e62780f5ad777dab3ce7708dc6a75b65fd374ae44da744b2fc673ed8459737a60f972e38dfd71d2b9f471cd02fa716c6be8
  | 7, 4 => 0xbc11ab9fbace1b3bb9eb58bbb9a197a3b7ae08a2b78e6097b777c4cfb73af671b710088cb6b87180b659775cb5a4d64fb46c7d36b398956eb3615525b34f9867b2de4f3db2dc8055b2998481b2754e97b12b8a76b044a1abaee6cad0acd952d5aafa63baaaaa1b96a9769521a8d2b317a890d603a7a3524ca746ebd5a6c33ed8a699e0a7a62ed8f9a610798ba5385ae6a4bc5e18a454e127a43b28cca20951b7a1dd5d1fa1dc9d88a1bba7cca17cfcbda178d46ea05b11eda000a7f39e7462ac9e3831539dbfc3e49d65f69e9cf576d99c54ffba9b983eae9a74c3bf9a552cae9a1ae87b99a96ef698053683966a7ec4948a12059417f1029236fb1a919ee872
  | 7, 5 => 0xdf752a01deea97d0debad3e1de2a1898ddd6df1edcd3cf97dca5f28adc35b434db9571fcdb78bcafdb73c42adb57c61adae8fa02da706628d969bdaed92f797bd8c8f5ffd76808e1d739dc77d72631afd5669d3bd43ee6d4d39c51fed322fe80d17891dad130158dd1233a36d0d7dc28cf5fbe44cf1ff9efce8cb071ce143b7dcdd53e1bcd88a925cd886acdcd3d5fe9cb85af91cb70faafcb4be2eac861f688c7bf2e41c7a5d554c71ad989c6af9efbc6a3567dc59b4121c58e0163c5734682c55a2346c5321e52c490a242c4843f77c47926ecc4418cf6c2ed5498c2931cfdc16ce0f6c1609695c10e3cb7c0dd8786bf9f4a40bf96f89dbe1c142cbd816734
  | 7, 6 => 0xfeff169ffef1cc7bfe45f0f3fe27f3c5fc5978d2fbdf11d5fbb3eaeffb7b65c8fb21ed43f9ff19d6f94e73fef905cab7f55246cef48dc47df3730772f32ad085f19d3487f0980234f03b2250ef2f28daeefdf988ee8acd04ee28c7bfee05c89bedbe51e7ed555438ecb0f16ceb4ff979e991a62be90ad821e8adb58be892bc86e7f9e7d9e7b68715e685074ce618b202e485ba91e3f062c0e3d9d697e3cd5a8ae362e40fe34fb9cce2e25028e182e072e02ea024e0277a65e01c9ac7dfdf8bdfdf7e4a35
  | 8, 0 => 0x2c54b4db2badc3472b6edaf12b61d0852a709c152a2fc90329c146902946da272651bd622603f20d2406283b23c8f7f122a83ace227957f720e76f1520d53b2f1f233dd11f1de2f31dedaf2f1d6cc1251b5837d81b23c1681aea0a4d1a8a871e19d93785194af0fa179e925316fa6d0e168f19c1166637bb165c071915fa284515d5932115c9f8f413d5d67113753dcd134c04e312afea6012859ef01203cd3d1134d98b1133706110fb98ac0fccaf800e0815b50dd52f760d82bce40b0609310ab35a5309d68ccf09b19a3509362f25090539cd07db97c805dedabf0542e9eb0449746d03b7b653039fa6b50335e21d030fadac02364b0c00e490f20028e6e6
  | 8, 1 => 0x58d9d4175709eed656f6dacc56bc14ea561ff84d54faa4b652d9dbb35259d3f65169f3c24fd5168d4d654bd94d1f0d0a4c8095824b7de2204a0329c5493fdda948c49ed0485d335648262bfc479eb2bf475dbbe8455186bb4506208844fac7644464ac9d43007ac4428905764273a13c423f6bc241a5e61040fbaa513ff68f7c3f2081f13eeef4383eaffdf93e95daab3e8e344a3dd5d1c13d5b38783d421e443c82caf53c1a0eb13b7a38d33adea3863ab903833a93fdb63a5d6d8d3958a0f3394fb8b4378e462f36c21e2336b8da2f367490733517af4534f24128343d60ba340a2dc33211bcff31caa44b3157935130f8a76830be63352eaf12402de25075
  | 8, 2 => 0x7cd1c3137c5cd0ed7bf5a68f7be7163e7b9511f57a915ed17a7d51517a73dcc578bbf1df7761408c775fe21d7656ba3b75835276757c98e97546e97a7506df3b74755ecb7432ac4a71246430709f29e06ffb47d66fe334a96fdeeb236ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16ce1db266b75ace06b6945db6992b6f76990f250697fbbe5696c7d4d6905f1de689c77b8687be4eb686b79bd67fd978d6633c4bb661c891c65a9e554658fd8d9657e3cb1653f837664fe0ced640af82f63e0daa362e4a82461ea5a3f619d587e615fcb7161437d3a6067bfc35dfdfb1f5d5d45e55ce1b0ab5cd9d4965ccd19515b4085c15ab1743c5aa50f2359beda56
  | 8, 3 => 0xab8343f3aab749b5aa8f5ebaaa83b7faa8d2b317a87d0737a7b45779a7a3524ca787170ba7451c10a6132c8fa54897d8a4219285a2856c09a1f93924a1dd5d1fa0580e3aa02f27be9fa8003b9f665d639e7fde839e6b37349e2ebeaa9d7dd3be9d74f3089b983eae9b2729919af4a6149a74c3bf9a6fb15599a889eb9953801d988a940b973ed5bb971576b395f6170295cf9faa95beaa369575775e93ed392e92e93b1e924c0e4492271bc39222e77091fccd4b916ac2ce904481bd8e6174548d7050208ca08ee28b313f378a31c07589b41fc087d44ae6874dc0b685618e7785096e75848e73398335bccb8245fc6c81a96b4a805cdfa17f4e6f717d32c552
  | 8, 4 => 0xd64c5e49d5785759d56e1b5dd4950c5cd3360f72d2ef3c3dd2e7ae7fd12c9509cf2bfc21cee4c0d7cdfdc547ccaea0ebcc72b8d1cb56e80ccb4cccc0caea6e3dcad798a1cacc134fcaada87dc93813c2c8056c20c78ef939c74fc98cc5d12534c56e85b2c3c94e1ec397ce49c2f82f95c28895cfc24a4dcbc2054b3fc1162fb5c06a8db6c036677ebffa6377bf932072bf5373f7bf043721be9151c1bca76cc7bc493651bbec2fc5bb73ec4ebac7e909b91526ddb907877eb8d96746b8c5c946b6c6f64cb5f3d32ab46c7d36b43e4dd5b3a73663b36f1e86b359fd8cb34c7600b1b9b89cb1835a13b0ba412eb07cfb78aec60e88ae13f666adb40031ac905a35
  | 8, 5 => 0xff6abe67ff51b11bff4ee851ff42f187ff1600c5fbb07c3ffb0f5a8dfa15893bf98822def9305a69f8213c27f7e6f7f4f7965a78f65a6128f644a5d5f589f083f3f7ad9df3b5534ff1b3c92ff1585dc2f0cb414af0ca0198efced22eee43f5cfec49cb77eb937f53ea6b2033e9ac4e8ae98d012ee90c618ae65b423de54a75efe548998ee4f1973be3e7eb29e39c45fae1c2d238e1b418c1e02ff8c6dfdc66f4df995cf2def13f23deee9fc2dec9a6b6de2301cdde08ce13dd4e61d9db9620ccd9ce1a0cd8a178c2d85ec19bd7202886d70629eb
  | 9, 0 => 0xf98822def7e6f7f4c2f82f957b9511f5475dbbe819d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10020440410800000a08080014101001a8206000000060820100101042000021820440410800006a081901042002020840000200408808210010104200820804000035040c0000001900502000020820000200408000a0808010c102000282020035040c00a0080901042000028020200050404006a08180000001
  | 6, 1 => 0x2182040035040c00860810010c102001a820648130800000a080901042008200840040140800004008100140101
  | 7, 0 => 0x42000000000800000010000000100024200004104000000001001041000000000200018400000000180000001000142000000000400000000000000200000004000384000000001000000010000000400100400000b080000000010000000600018400000000000000003000000000000000c000000080000003
  | 7, 1 => 0x40001840000000010000610000000004000000040000001000000020000000400028400002a08000000000000000060000000c0082080000021000000000200058400000908000000001000000020000000c00000008004010000208200000000000000000000000000000000600310400000000180000003
  | 7, 2 => 0x1420000000004002008000000002000000020000000400000008000000200098200000000000000001000d4103000000040000000c000000100014101000000040000000c008208000000003000000040013040000000018000e10000000000000384000000000800000010002420000000004000000080000003
  | 7, 3 => 0x100400002408000000001000000020000000c000a08080000002000142000000000c00000008000000000000002000000080028080000161000000000400000004000000000054100000802000000000c00000000004010000208200000000080082080000121000000000600150400000000180000002
  | 7, 4 => 0x400410400000000080000000000000040000000480821000000a100000a82000000000c00200800000000000000006000000000001080000000010000000600120400000000180000001000000040050040400000010000000200000002000000000020080000000000002420000048400000000000104100
  | 7, 5 => 0x600008400000000100000003000000000000000000010800000000100080200000000040000001800161000000000000210400000000100048100000000020035040c00000010004c100000000000000000400000008000000000000002000000040000001000121000000000200000008000000180000000
  | 7, 6 => 0x80000001000000000000c2000001840000020800000a100001a820600028400002008000000002000000020000000c0000001000841000000c2000000000c000000100000001000042000000000c000000100000000001002040000000c008208000000000000000040000000c000000100054100
  | 7, 7 => 0x90200000284000082080000000010001c200000000040000000800000000000000200018400002808000040100000000000000000c000000080000003000000000000000c00000010000000000000004000484000007080000121000001c200001004000000001000000010000000600000004000000180000000
  | 7, 8 => 0x218204000000080000000000000000000000200000004000b0800000000100000000000000000000000000000030000000200000008000000000000002002082000000000c00000000008010200000002000000000000000000161000002c200000000080000001000000000000000200410400000000100000002
  | 7, 9 => 0x600000008000000100000001000042000000000c000000180000001000000040000000400000018000000300000000000184000000001000000020000420000000000000000100000000000000020000000c00000010000000000004200000000080003080000000000000000600000000008208000000000
  | 7, 10 => 0x6000000040000001000000020000000200120400000000180002100000000020000000400000010000000100000000004304080000001000000010000000000000000000000180000002000a02000000000800000008000000000000002000384000000001800000000000000000000000002008000006100
  | 7, 11 => 0x600048400000000100000002002082000000000800620800010410000000006000000080000001000000030000c2000000000c00050800000a100000042000000000800000018001610000000004000000080000001000000020000000600000008008208000000001002082000000000800000008000e100
  | 7, 12 => 0x600000000000708000000001002082000000000800000000005410000000002000000080003080001041000002420000018400000000180000000000000000041040000000010000e100000000040005840000000008000000300014200000000040026080000061000000000600000008000000180000002
  | 7, 13 => 0x30020820000000000008208000012100000000060000000400000008000000000000002000000080000000800000030002c20000000000000000100002100
  | 8, 0 => 0x6000000080000000000000020008020000018400000000180000001000000040000000000000000000000100000000000000080000000800121000000000000000004000000000000000000000000000000400000008000000000000002000000040000000000000020000000000000000000000080002100
  | 8, 1 => 0x2c2000000000800000018000000200000000000000000009080000000010020820000058400000508000000003000000020000000400000000000000200000006000000000000000800000020000000200000004000000000000002000000000000000c0000001000000000001c20000000004000000000000000
  | 8, 2 => 0x4002104000000001800000010000000400000000000000080000003000000060000000c0000000800000000000000400000004000000080000003000000000000000c000000000002100000000020000840000000000000000300000004001504000000001800000030000000000000000000000080000002
  | 8, 3 => 0x1c200000084000000000800000020000000400018400000000180000000000000020031040000000000000e10000000002000384000000001000061000000000000000008000000100006100000000000000000400000010000000100000004000000040000000000021000000000000000000000000080000000
  | 8, 4 => 0xc200000000080000001800000000020820000000000000000080000001000000000000000c000000180104100000000060000000c00000008000000000000000000584000000001000000000000000600058400000000180000003000000000041040000000000000e100002082000000000c000000180000000
  | 8, 5 => 0x40000000c000000000000000000000000000000800000000000000100000000000000000000001800000020000000600000004000000100000003000000040000000800090800000610000000000000000040000000000000000002c2000000000000000010000e1000000000600000000000508000000001
  | 8, 6 => 0x200000008000308000000003000000000000000c0000001800000000000000200000000000000100000001000000020000000c0000001000000000000000000000000000000000000002000000020000000c0000000000000030000000200008400000b080000000030000000600000000000000000104100
  | 8, 7 => 0x600410400000000000000000000000000000000800090800000000000000002000000000009080000000030000000200000008000508000000000000142000000000c0000000000000010000000400000004000000000000000000000000000000000000010000e100000000000000000c000000080000000
  | 8, 8 => 0x40000000800000030000000200000004000000000000000000000000000000c0000001800000030000000600000000000000080002100000000000000000400000000000000000000000000484000000001800000000000000400000000000b080000000010000000000000004000508000000001
  | 8, 9 => 0x400000000000000200000002000000080000001000000010001c2000000000000000000000000100000000000000080003080000000010000000600000008000000100000002000242000002840000000000000000100000000000000040000000000000000000000000028400000000100000002
  | 8, 10 => 0x400028400000000100000000000000060000000800000010000000300000006000000000000000800000020002c20000000008000000180000000000000060000000c000000000000002000000060041040000000010000000000000000000000000000001800000020000000600000004000000080000000
  | 8, 11 => 0x80000001800000010000000200000000000000180000000000000060000000000000000000000100000006000000000009080000021000000000200000000000000000000001
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 217 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 217 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_672 : ∀ i, 672 ≤ i → i < 682 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 672 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 682 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))))))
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
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1511 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1504 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1511 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928)))) (range_split (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))))) (range_split (range_split (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split z7_1472 (range_split z7_1488 z7_1504)))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 890 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 880 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 890 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (22759568678310360876215490577868750719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96286__k11_aux

theorem PEqualNP.Outside.V_meta_96286__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22759568678310360876215490577868750719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22759568678310360876215490577868750719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96286__k11_aux.upper, PEqualNP.Outside.V_meta_96286__k11_aux.lower⟩
