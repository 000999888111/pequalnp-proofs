import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129122__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xee22ee22ee22ee22ee22ee22ee22ee22ee22ee22ee22ee22ee22ee22ee22ee22
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xf0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa0f0faaaa
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33cc000033cc000033cc000033cc000033cc000033cc000033cc000033cc00
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x303222203032222030322220303222203032222030322220303222203032222
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x33ee220033ee220033ee220033ee220033ee220033ee220033ee220033ee22
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfaaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa000faaaa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3cc000003cc000003cc000003cc000003cc000003cc000003cc000003cc00
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfa0afa0aaaaaaaaafa0afa0aaaaaaaaafa0afa0aaaaaaaaafa0afa0aaaaaaaaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0a0a0f0faaaa0f0f0a0a0f0faaaa0f0f0a0a0f0faaaa0f0f0a0a0f0faaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff000000f0000000ff000000f0000000ff000000f0000000ff000000f0000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x3ee220003ee220003ee220003ee220003ee220003ee220003ee220003ee22
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfe02fe02ee22ee22fe02fe02ee22ee22fe02fe02ee22ee22fe02fe02ee22ee22
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x303020203032222030302020303222203030202030322220303020203032222
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffa0a000faaaa000ffa0a000faaaa000ffa0a000faaaa000ffa0a000faaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3fc000003cc000003fc000003cc000003fc000003cc000003fc000003cc00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3fe020003ee220003fe020003ee220003fe020003ee220003fe020003ee22
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (2, 10), (3, 11), (8, 9), (8, 10)]
def r1sG : List Nat := [0, 3, 2, 3, 8, 8]
def r2sG : List Nat := [1, 1, 10, 11, 9, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470182657]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb1b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (21, 5), (20, 16), (21, 17)]
def r1sG : List Nat := [0, 0, 4, 21, 20, 21]
def r2sG : List Nat := [1, 16, 5, 5, 16, 17]
def mpG : Nat := 0x3f
def pool6G : List Nat := [23180290883841]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 16), (2, 10), (8, 10), (26, 10), (18, 16), (24, 16)]
def r1sG : List Nat := [0, 2, 8, 26, 18, 24]
def r2sG : List Nat := [16, 10, 10, 10, 16, 16]
def mpG : Nat := 0x3f
def pool6G : List Nat := [28699408732176]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6e92260889112a078668e32
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505202020341400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x110d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7978b1a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xec7138e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 5 := S_26.noCircuit

def isoMv_25 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 1, 3)] (by decide +kernel) (by decide +kernel) low_21

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (3, 1), (2, 10), (3, 11), (8, 9), (8, 10), (25, 9), (26, 10), (27, 11), (18, 16), (24, 16), (19, 17), (25, 17)]
def r1sG : List Nat := [0, 0, 3, 2, 3, 8, 8, 25, 26, 27, 18, 24, 19, 25]
def r2sG : List Nat := [1, 16, 1, 10, 11, 9, 10, 9, 10, 11, 16, 16, 17, 17]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 12
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcdd385ceea815b4cb9141e89ad1e5af99431f209026697068e3f39f4e2633174ca5b1201d66d6de06d8a0f206b77945
  | 5, 0 => 0xfe59022b9d824dfa9babb3e280edf35a7ca810b76a5fbd6e551e2d1139a061351a9db4f6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0ea0a0a0a00f000f0000f0ff0f0000f000f00c0c0c0c1010101
  | 0, 1 => 0xf0f0c0cf0f0f00f000c003030303f0c0f0c0000505f0f0a0af0f0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x932c43d16436c5426c443b274321a4931543715483214271441654432104
  | 5, 0, 0 => 0x326c4f321650932140327143216550316543b2165021644e32165
  | 6, 0, 0 => 0x32164
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xde73294507c07ffe02be05c70863
  | 0, 1 => 0xfe73fe0ae028e3fff006bfe53f9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcff72b5f01c3fdf0083f80d60c02
  | 0, 1 => 0xfd6bffa0d63ca70fe0148fadffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 12
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63e21f77d4c1bc9e2ab50a02139d277db1989f25a8887d7c4586753f2053f91fdd3824976622f3e72c21b3afde
  | 5, 0 => 0xe0c836d4dfc18511de06fcd5c60a764c9dfa85c59d277db17ce430df6a603d985ca6efbe4dec4760256ff9442543baa60650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6101000121010002a1010000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa8889b408
  | 5, 0 => 0x20514902924
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 16, 20)] (by decide +kernel) (by decide +kernel) low_25

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 16), (2, 10), (6, 14), (8, 10), (26, 10), (12, 14), (30, 14), (18, 16), (20, 16), (24, 16)]
def r1sG : List Nat := [0, 2, 6, 8, 26, 12, 30, 18, 20, 24]
def r2sG : List Nat := [16, 10, 14, 10, 10, 14, 14, 16, 16, 16]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [33114702221328]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x673b13c2582883c3417202141b5d5ca4
  | 4, 0 => 0xde2fc112dd7fd24dd3935756d30231c3ada1881b930425066e94a00161c2f0b05c190c1e536ae5e95162e1a13f38351638aa8b413203a91a22c529941ffbce1203f3aa1e03cd2636
  | 5, 0 => 0xc9b6fb73c84f0f7187bfdd215afd4e8e58637236571d9d084f6588613c68d645268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa8aaa910011002aaaa22255005500a8a8000155540002aaa2a8044444444
  | 0, 1 => 0xaaab51415142aa8000044440000aa88aa0141414142a80220054545454
  | 0, 2 => 0x8888880001540156aa22aa250505555000a000a44444446a2a282855505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x125062398ca41988203
  | 4, 0, 0 => 0x12a5642500f428888412016411112415546411280411013411c80422a4f41122048100f4111c041348042914c412d404
  | 4, 0, 1 => 0x111064111574
  | 5, 0, 0 => 0x22280f50088a9200444010552280a02280f41114032888a031444502ca5111405
  | 6, 0, 0 => 0x111404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff850f5a78743d0fe0d6
  | 0, 1 => 0xbd74d40d0be164941f6
  | 0, 2 => 0x34187bf96f20f297d37c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f87effc7e003811f87e
  | 0, 1 => 0x1f87e000001f8641f87e
  | 0, 2 => 0x1fb811f87ee07811907e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x375569e0
  | 4, 0 => 0xe17a4c91c533b860943eba595ccfaaa05b0a0abf3adbffac351f559b24531d1e
  | 5, 0 => 0xe374b20ee17a4c91aeb30c78ad69f7798908f2204f93a7ba4e4a92bb360efcfa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a1000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1889
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (37, 5), (8, 9), (12, 13), (12, 44), (32, 33), (37, 33), (36, 44), (37, 45), (40, 41), (40, 44)]
def r1sG : List Nat := [0, 4, 37, 8, 12, 12, 32, 37, 36, 37, 40, 40]
def r2sG : List Nat := [1, 5, 5, 9, 13, 44, 33, 33, 44, 45, 41, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [40841464840449]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8b512b7f
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000c0c00000c0c330000003300c0c00000000222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc43b6c38384284
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0b36f38b206df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_21

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 16), (12, 44), (20, 16), (24, 16), (32, 48), (36, 44), (40, 44), (60, 44), (52, 48), (56, 48)]
def r1sG : List Nat := [0, 12, 20, 24, 32, 36, 40, 60, 52, 56]
def r2sG : List Nat := [16, 44, 16, 16, 48, 44, 44, 44, 48, 48]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [66229403389968]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 12
  | 4 => 40
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf726b418b4f83775804ddc3c3bbc660f376976cb35d6ae9a2f7931ff289d07d7277fc3241c9df9121ae2dc160fb67288
  | 4, 0 => 0xdcd60f90b5fa2707b38ea90db122e943ad6228dda489255e9ef853249e6391f799859e1597cdba9c93cf20378890cd19872987d57f38ca4e7b30a6027b16a493770a411c729331ec712964656271d72250807914507ca1ab4e8229c14a652f61459578df40b32aea3bbb95d436f13e69340ca7d32e5b6ebd27253feb266ab1361e3c28041dc5ba301ae2dc1619c518d4194e25ad0ca88d4b0532299d007a74cf
  | 5, 0 => 0xd0aeebb59e6391f78a6aa157872987d57f38ca4e789b6152729331ec69d022d767c4e5854a69f4f64211f51b27253feb1edfd11c1b2067e019c518d4037515a8020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008c4004400440000002020202020202031110000111100008080808080800004444000044444402200220022002201010101010101010
  | 0, 1 => 0x8800800088000000044004400444446222202022220001010000010100000000088880000888c440404044404042200220000000001010101000100010
  | 0, 2 => 0x8888888c4444444004400462222222222200010101010000000008888888800000004444404044444042220222022202221000100000000000
  | 0, 3 => 0x888c4440000000000022000000220000000000000110011008888880000000004040400040404002220222000000001111111111001100
  | 0, 4 => 0x4444444440404042000200020002001111000011111111080808088888888c444444440400000000222200000001110110011101100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x11140c4183310120c43c0310038cd04c30432cc428931081cc418531010cc20403
  | 4, 0, 0 => 0x10900744c405a40402d74119040460424044c01cb4101017454400745840074101010400404334c4007454418044c4180404050b44d204c4
  | 4, 0, 1 => 0x4c48004100507454100b410115744c100b454404044c4147410101f458404044c4040455e040410974041010034344040410101c46c40404
  | 4, 0, 2 => 0x4c4465490404040402e1410102341112404884040410102141012404
  | 5, 0, 0 => 0x4049011310100b50130402d0054404044c40405d404c404044c4441015311e0405993101015310101450040405d1310174054d210101404c400744c404095531010075
  | 5, 0, 1 => 0x154c40405
  | 6, 0, 0 => 0x4c40404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4d6c89678c6938eb29a6
  | 0, 1 => 0xa2137eb1841cfaeb01a4
  | 0, 2 => 0x3ff5ff1a0fc3aefb880
  | 0, 3 => 0xf80a200af0186f83fa
  | 0, 4 => 0x3f620b8f97ff41c3ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc74e2c771d38b1d388e2
  | 0, 1 => 0x38b1dffc00388e2388e2
  | 0, 2 => 0x37ffffce2fcbff388e2
  | 0, 3 => 0x31000000fc8e238bf2
  | 0, 4 => 0x3f238b1dc77f2388e2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (3, 1), (2, 10), (3, 11), (4, 5), (7, 5), (21, 5), (6, 14), (7, 15), (8, 9), (8, 10), (25, 9), (26, 10), (27, 11), (12, 13), (12, 14), (29, 13), (30, 14), (31, 15), (18, 16), (20, 16), (24, 16), (19, 17), (21, 17), (25, 17)]
def r1sG : List Nat := [0, 0, 3, 2, 3, 4, 7, 21, 6, 7, 8, 8, 25, 26, 27, 12, 12, 29, 30, 31, 18, 20, 24, 19, 21, 25]
def r2sG : List Nat := [1, 16, 1, 10, 11, 5, 5, 5, 14, 15, 9, 10, 9, 10, 11, 13, 14, 13, 14, 15, 16, 16, 16, 17, 17, 17]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 24
  | 5 => 139
  | 6 => 99
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff530b33fef63727e301480ce0ab298ed979915ed53c3910c59e6114ba1ea194aeb296bda412ae59a3ad25069f90b5d28864fe3c86d70938728b9ab66b63e88365c6e9d263b84c9e572f20da4d7bd16e4447a3b1260d968a25e0739223f581da
  | 5, 0 => 0x75772cbc737c129a72c66e416fe383326cdc628b6c70baf66a6f27f9684073cb65ad979e6586ba40638c7753612db62361047abd5f42ae745e099d335b8117fa5847bbd95624e5655268777d521802ae4eda9d7f4e16ec144da874284c59646c48b8cf65476c8721463dff75431c53583df246a93dab2cbb3bbad83b3b14b67f385ff1a2337c414232bd12e4304b6b902cbaefeb2bfb161827954ee42751080d250bed2624d6381d2305f73f22422195203054331fb097161f73aba31d4ccc6f1bd046801b2f6db21aadf19119aa5aef17a29dc5172a9f4215004ce414d97ee713db9d6b11031c000e138a38097f8b57077df85a062d878c049a70960071f50c
  | 5, 1 => 0xeeb28c62ed24bf5fe9150cfae728020ae5632a44e4b72e13e2385051e0540db7de8cc554dcf1ffe8dc722eb7dc56bdeed9c0b8f7d95045c9d86f55e9d8332f21d68e5ad7d5f1f70fd3f9f4f4d2b0d451d169d9f6cfcd922acb582841cb31a36acb048072cafe893cc91bc2b6c4dd168fc22a65c8be3aa37dbd62cfe7b8fc8189b83e3e13b6377491b28308ebaf1f3709aec732cdaba9ff04a93c842ea33c57eda015c9979eac07da9e7ee4e29c691ec29c3e8d049a9d3da99a660809995943db96f2c7aa96ebc9058f1215608e5be70c8c77e0f08bb52af5832183d27cb24dc47ca585997bd3e4c47b60ca6877f17c8377caae86778cacbd75ac619c758401ad
  | 5, 2 => 0xff757a88fe1f8e3bfc973468fb186d94fb181728fa8c61d6f9dcf8a4f9d935e5f6f65b19f333b5c6f1aba884
  | 6, 0 => 0xa1a761c1a1626ca69ff48b659f7c1bdc9d0fb10898121cf395c46ffb928fa74e8b2aac9d8aaaef8086ee819884c7e0ed84a4b359829cf62f7ffaa54e7fd3d7517f95d58878a547bc7754d6ee764585d575c1bff87479e3c1727850c470e0ba2c6612c5fe64d175ab63f4caac5f2238325e711a685e2e0e30581f17c9573d8064526e3f6d503dad394fb414b64bb0a058472e25f744b93082429994533fd1378639e54d70365280ab32d3405c30b117c62f9e77af2f61f2df2e71161b2e29f9062c90cafa2be8f02a29d57b0527b9bfe1264e27fc2338967d1e69702e1d831f43151f25271463a74f13047959130201850e36b0570a78012a04539c4501e6216f
  | 6, 1 => 0xffde325cff49be24fd9f3052fd6bc8b9fd4ae12ffc25e303f68de2a9f2946868f1e8da02ecfb3426ecad2571ebdd5816e65b22d2e2870527de79b842de766b04db96775bd7d6baf5d6950074d36f260fd33acc35d0e62d29ce52c4facce2aacdc6e5fa4bba91efa4b9d4f5e9b3b327cfb13857dfaf19960baeb972efac12b6d8a99b710ca6b530a5a2c26725
  | 7, 0 => 0xea902df2e39fa026d5d7a2ceceef2316b41bdfa3aacb8ff09dcd98c69a98d01992b4184b7f5dffb96ad88ac662f72036258c480e1e29e5df170d0f420c5cc510
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00ffffeeeefff00000ccccccccffff0000fffcccccff00ff00eeeeeeee
  | 0, 1 => 0xf0f0f0f0000000ff00ff00fffcfc000000003333ff00cc00aaaaaaaaffffaaaa
  | 0, 2 => 0x33333333000300ffffffccccfff0cc00ffffff00f0f0ffff0000eeeeff0000ff
  | 0, 3 => 0xfffffcfcfcfcff00ee00fffeeeee0003333300005555cccc3333ffffcc00
  | 0, 4 => 0xffccffcc11111111f0f0fcfcfff0fff0fcf0fcf0f0f0f3f3aaffaaaafffcfffc
  | 0, 5 => 0xeeaaeeaa000f000f1111555511551155ffff1111cccfcccf03030303aaaaeeee
  | 0, 6 => 0x33332222fff0ccc0ccccddddffffffaaff00aa00cccc0000fffcff00ff00ff33
  | 0, 7 => 0xff00fcfcf8f8fff0aaa0cccc8888fffffff0f0f0f5f5bbbbaaaa0000cccc
  | 0, 8 => 0xfff0faf0f0f0fff000001111f0f0f0ffeeee0000ffcceecc00030003fffaaaaa
  | 0, 9 => 0xff0000ffaaaaaaffffeeaafcfca8a8ff000000cccccc880055555500ff00cc
  | 0, 10 => 0x33330000fff0f0f0fcfcf0f0ffcccccceeeeaaaaffffffccffccff00fffffcfc
  | 0, 11 => 0xffeeffee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2614497406104964060848d42a28609406502094261400440608389402482114203c20940a1048e4101420d4023048b406085094101420740c14084406080804
  | 4, 0, 1 => 0x101409742a3048d406701014060449b40a0421a4023cc8940c5408c430142094
  | 5, 0, 0 => 0x260d00412a2018108a5408f08a0faa7023c01f5023c2263ea05284127d5201125cfa81461049f5060510412a0c7844235418508246aa0021049f52a04f093ea201813c5d43150604f28806747845
  | 5, 0, 1 => 0x60478458a00a8118250c0348104a831e1069a50c0c09e08a4c1a71e0144013c10fa9306904975269028412a181811e5d5583023c228302a82095143c2093ea2008f2e7d498502104a8606287845
  | 5, 0, 2 => 0x2a1408412a2018f2e3549041234fa83480421a5023d7843ea0c7844c354181001172950680089526902093ea0c08f084543011e10fa83023c22d52a0cf091aa0c092001152040e24fa8026142094
  | 5, 0, 3 => 0x6047846ea047802e7d41b602104a8348042265481048d3ea201a002114a880604f2a71e1c49f506047b508a0c092125d5a03663c22811ec848b506c408412a601a71e2544033c106a83603c2095
  | 5, 0, 4 => 0x100c0ba08a042095c7d41811ee4ba830a0400450604f0916a0040502110403143c2286063c20d5000d88412804f093ee1409e0010fa8806900975100c0a308a207841a7d44240a0422830224bae5
  | 5, 0, 5 => 0x2104a93ea0c281125d5204127dfa880605f045100de8108a4c40348114983082572813c24b9f50c0c08f78a201a4081d4303480422834e047a6506103895ca1819d1e115d8502104a88480421f5
  | 5, 0, 6 => 0x6047848aa0c6041235418188104a81240021f50c047c308a201a4083547800834fa88069c78750c0d3811ea201c2023d418108260a8304042095060920112a541813c01419208246a8380900845
  | 5, 0, 7 => 0x6104a91aa90080087d41811e5dba83023c2495063c20990a0c0ba086944038e042283027821a52a0c51e12a0c2840e25408f087c8a83481048e503182093ea18a811ec941811e5cd28006080894
  | 5, 0, 8 => 0x4c1a4001141813c1132cd060478453c1048d3ea5418112a54092125cfa88060422e5100c0cc08b2c784123947892e34fa8806047ca5
  | 6, 0, 0 => 0x6902810825a80302782096300c08f082580011e24b9f5260c09e0825800302104a95260c08f125d84034e047846063c2091b3d808f0824b9f6760d201082580039c047845000c09e125d40030230209500201a40211400302104ae5
  | 6, 0, 1 => 0xea011e2541a4021049f62a0c50f0825830806047846005408f64254003023e9845000c281082549811e1049f60604780861180031e0020d5023c207127da903023c20960004f04127d4a83023c0046063c2091a7d8003a23c2095
  | 6, 0, 2 => 0x3c2091a7d4a811e1049f6100c08f085d89831e1048d60c541811e1180034004209500541813c2541811e002266000cf0412354003023c21a5023c2091a7d8a83027820960681201082580031e24b8d5000d20100114a83023c4976
  | 6, 0, 3 => 0x76008f00118024021049f506047892f5d8303023c0046000eb010825498348042096100c08f081d80080604f045000c50f08254008060479750004904127d400303542095000d3811e014003023c2265000d201125d4003028c2095
  | 6, 0, 4 => 0x604784123980034e3c38952a0d20108258013963c2095260d38f08258403023c20d64e04784127d8003023d7845004c1a408254006060478452a0c784123581811e0021f6002008f087d408f0824fbf6000d2040e25498806047846
  | 6, 0, 5 => 0x2a0d3811e25840302cc784668201811e118983023c0046100c08f08f1800302482095023c2093ee181a002782096069008412b9800302780045002018f083541813c1049f6000c08f005d4a8806047846000d204123541811e24b9f6
  | 6, 0, 6 => 0x11e0021f5100c08f086981811e1048b6
  | 7, 0, 0 => 0xc78412354a83023c2096060658f082581811e1048d60004784127d4983023c209606047840e25800302782095000c08f125d41811e104976000c08f001141811e1049f6069c08f082581811e11909600201811e11400348042095
  | 8, 0, 0 => 0x3023c2095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318003fe73dcdb9c2009c635cff9c203fe73dc93ff0039e73dc
  | 0, 1 => 0x4be0f8000037f6c00ffdbe6080006308e4e7000e294b53fe72d4
  | 0, 2 => 0xd8e728c00037fff9cf736e7080ffff2012f8fff0000d724e737f
  | 0, 3 => 0x63dfdbfe3fc939c003fe73dc006308c018d2b277b08ffe7080
  | 0, 4 => 0xb7ffd70618c234be0ff36fffe04bf8f812f8fe3ee94b53fffffc
  | 0, 5 => 0xe39cb5090001f18634ac718d2bffff28c9c635f900700f8a53dc
  | 0, 6 => 0xd8842036e73c0277bdfffffed4939c0009c6000ffff2024ffc23
  | 0, 7 => 0x63001bfe3f4db9cb009c6254fffff812f8febfa94b5000035c
  | 0, 8 => 0xdbfcf812f8fe0006308d2f83ffe79c202de735c000000fee72d4
  | 0, 9 => 0x6c00203ce72d4ff9cb51be62d4939c0009c62540c634adb003dc
  | 0, 10 => 0xd8842036ff3e06ff8f82de735ce79cb53ffffdcb7ff003fff3fc
  | 0, 11 => 0x3dfffdc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ac63ffffff00000000d6b18fc000080d6b1803ffc638ffffd
  | 0, 1 => 0x3e0f800000e5fc0039c00000000a53940d6b18e2b5bd7fad6f7
  | 0, 2 => 0xfca539ff000e7ff5ac680d6b18ffffc680ffffd03ffff40000e5
  | 0, 3 => 0x3ffff40febf803ffc638ffffdfca539c05290800a5397fd6b1a
  | 0, 4 => 0x3ffc6070000203fafe00ffff803fafe00f97e5feb5bdc0ffff8
  | 0, 5 => 0xe3ffff7f000071d4a428700002fc0000bfd6b1ffc0501f8ffffd
  | 0, 6 => 0xfca539c0d6b18035ac63ffffff02b584000000003ffc600ffffd
  | 0, 7 => 0x3ffc600fc3f002b5bc0084210fffffe80fabe8feb5bdc0d6b18
  | 0, 8 => 0x3f5fc00ffff800000000f83e5e0000000fff18fc0001f8ad6f5
  | 0, 9 => 0xfc0000b8ad6f5ffffffc0ac2f000000000d6b181d4a42bf00002
  | 0, 10 => 0xfc000080f83e003e0f800d6b18e2b5bd7ffff1a03ffc63ffebfa
  | 0, 11 => 0x38ffffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 89 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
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
  | 4 => 40
  | 5 => 343
  | 6 => 285
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6bfcc7ef0e25737f04365d7e7b472f8d8332f21d02a0656cdfe767fc867d852c085c0b3b6eea123a2f450faa00cecaf8dbc38728bb52af57f8991e07f3e93fb7ea525577ca5859976776faa749c5cce7456e1a57270ccf76eaecf676d38d6b7664e2cad56c997d2548506444e9778dd4182cbad4003215b3d1f9997330b8db430dffddd2b731877294788a01e0e5af11a81fae01711ee5511ab2d2f02fe1c4e
  | 5, 0 => 0x262fb06e2620d03b259338c52569bf0d25500662253ca26b24d030c923f5406423990dae2330bb7523049b382290e44621a9b33f20bf2424202628b01ff598921f2021331f16380d1de835521dd4c7581d85073f1d7d61551d0cb6cc1b8596241a5310e31a4bda7f1a1517b319cd888319ccd16819b971a2191062061903dddb18fc1ca917c271a2170d0f4214392a9912a81bdc10ad9146103905f4103326670fe7c4f40ed24f560e6f08b40dc07dda0c5cc5100b5b531b0b12f7dc0b0745190a78012a09b3068008d8769f0871e9ba06aea45606ad44a90689a401066065ac060979b106034f090401f7b5026ed85f01aacc5a00488e880043488800274b65
  | 5, 1 => 0x53f9558e538175ee52e27ebd526e3f6d51cccf36514d1219512cceb85041d6d2501ea93e4fd7d7484ea1d1c04d9dcb3b4d87b32a4d5cb00f4c4c3df54b749b334b4dcd364b46d5f24a6516a249d55d06493f18c848933342483986cb474925b046526cf84637f82145b9be5a446613c7441fe1cb4299945341f0a5384173ee813ff3d9a63fb4cc703f32bcb73f24fd2c3d305f753cf96d553a906b883a63e4013a4233ae392a38fa3864dbb137681c9d36ef2c273646b13635a0f1f135578df53474b2fa33f86b79333888693215589e31ffbd8530a6540f2e369c392e29f9062d72d6272b7398442b3b4b032b0e128c2a7db65b294dc1d9289e77e9274643d2
  | 5, 2 => 0x8a77053888c0f0ca86ee8198869fe1c38673fde4854eebce81c8f21481b3d79c80f5f3fb807718828070fc6a7f3ee2277ee558cd7e15e1687cbeb8227cb9c8f67bcf2fcb7a93284b7a5e7af279ec4bbf787139a077da7a7875c5ecac759f1eaf75611ce67511576371eb405c70fda77370d8325070b681fd706ec0c76f9e87496f8910976f86e1de6efae9366e6c09b66df98a116dd30a816cd11e6c6c1540406ad88ac66a54b96c6a452b1f6915bcce68afaaab6889a6ed6843982265a8344c650c368c64b7f85a638f2f5c624c2041623f718660193ebb5ff83da05d8c59db5d7e29c35ca761985bde0d5c5a67687359f903105641e6f0563a53e3543d7090
  | 5, 3 => 0xc03c367ac03bc88ec01e401fbf2a64febe82b3fdbe2c613abe19dfc8bd22a7d4bce84c33bb9951fdba1b872db85710c0b660c52bb425c8c9b41bdfa3b3429a87b2437e1ab1d518b7b13857dfb00ac050ae8e567cacdfced7abaf82f2aafd79c5a9f060e9a9ac9112a97e6f2da92927c0a807a91ba71b82eca58edca8a53c8c18a5188d9da4f6d530a1c7d9449f7da8c09f5727509c8078039c1b68999a98d0199a037dab99dceece98b3bfd59892219097a761339781809b972db40496d676bb96bc9cfc9506883d9422df48930fec8692f078b092daf86692b4184b9283191b922dcfdc91d6881f8e8499918e7a46388cf61d698cf3f1128b999eeb8b2aac9d
  | 5, 4 => 0xf17dbac8f0324f2aeff14f1eefe6e41def6d1009ef663a3def3950ccee5be27aedd56d1cecece0a8ec5d9d14ebbe0984ea902df2e9eff712e9dfb137e8d203c1e817c3ffe7b42160e773e703e6ce3d2ee698687de67e58b7e67501cae5b85aa6e38b9b62e25781d5de7bf76ada89d9f0da085f0dd9bed818d9b0a63cd9a4241ed9652b0ad79f3be9d6ecff56d54f11d6d50d9a65d4101538d3a11e7cd3319ca1d266901bd08a33a6ce8987c6cda20253cd601754cd2825d5cc3c7f4ecbbcf807cb962a0ac9061393c886b245c6a45370c6805efbc68054f5c65c923ac6499c2fc5edf61ec5b05e42c530a125c41e0c58c32fa09cc2b0be03c23e8e72c0aaa24b
  | 5, 5 => 0xfec88cdbfdf81acbfcf4a344fce92e15fcd0e089fa53c72bf9d71d41f9c4a22cf867350bf865c12bf7b168cdf751c7d7f71e7678f63ad66df4fe7bc0f4cc1b9ff4c7b7bef45aa78ef371b78ff2e603f3f28583b0f277835ef1e8da02
  | 6, 0 => 0x34868e8733d80d6532e588bb319eabda317aad5f3156eaa42ecf4ee82eb518e42e2b57032e0794482d3da6d82d2c60c42cde55712c56ab272c50a23e2c4f21532b00d0ed2aaa705e299942cf2726249d25bdec562515df9724daf21d2216817521f7589221c6893b2199f5871f16380d1e50c9741e50a10f1e3bac671e2ba0b81e2551cb1b578f6c1b2ce8521ab175cf195030d21949af151620bd141495c97613f52d3d12d2d511129dfe451288ee2a116b790410e539891070a54c105d54730fa39d7f0d764c590b7072e20b57e2930ae759fb0a03e2b50974d4bb092faa2e042f0bce03732ac502280c6e019d2ee6010445e900dfd255002ac174001d64ce
  | 6, 1 => 0x75294717736c0bfb7308fdf9716db289714e9ac7712a8d6570300e636f89a1c16f28fa686ca48cbc6b17bd386add4a646ad94e7569ec389869478eab68adf97d65d90366656abff2646fbb5f62f7203662c36fa26029e0ea6011f9b35cc09c6d5c56672d5b4f406c5aedf76b5aeba78859563ae458e6f25c58c2679458af978457f58c90579c512c5606e48855e50f0854cfc16d53d11bc953b9c923522a38b65192c0e7515a3ada4e94281c4e9362c54e436a8b4c6898454bb75dea4ad7f59e4a71bb2249a52f424975830c47bdfd5c4600225244ab08dc43ccde54428d03543f1826db3e4f75373c94afaa388c56a2377f2b043623390135c9c22b35111892
  | 6, 2 => 0xa53c8c18a4a97db2a4249164a365da49a25fa3a0a25ede49a252f922a20ee60fa15198b3a10ee01aa0d53b08a09b4a5ba096d74e9fd341cf9f9ebb499f85df499f5f58909ee863539e13164a9d7cd1db9d4bf3ff9c79c5679bb257629b6bd82d99c05aac99ac7deb992a284c97d8addb959145af9546424993cd9f949398e02491e6738691c7c61d906417778f5b40ab8f4050f28ee03dba8ce78f538b1425c9894af97988dc9416887f5fa986b042d1856553c98508766b840e858a83db8ebf839f2b3c82dce69482ab42da81788a9180f7dc487f5dffb97d809bfb7d2e058d7d1bd78a7cab4ef27c8480f57bcf2fcb7aeff3c27abe023c776eabe0770f4e3f
  | 6, 3 => 0xe73aa1c6e6c98835e5514195e4cc0878e30bcc76e20eb7c4e12fd5ade0ea08dee05b7550de666465de17f42addaf31dbda5fdb7fd96ae784d8d3f1efd8534a6bd55cb1a2d4876499d4201d1ed30707b7ceef2316ce8987c6cdce7a03cd39c9f0cba2ea2ccb3a316acb205272caea9644ca3a6bcec9ea7394c9c36c46c9b67325c4ba6a74c459b9f3c31e2fd1c13b0927bfe4b3a3bce62531bc35b019bbd821fbbb551c26bb336f34b9e3b15eb799c159b6ae09a1b58372c9b53566ecb331484eb32f8d75b2b1ba1eb29d01e9b1ed5575b132508bb066581eb063d173b033639bade2fa2fab95585aaa9dcc29aa41c2bfa9e72701a84eabcda6d50d89a55e3c6b
  | 6, 4 => 0xfe8b380afcd0e089fc4bc64afae097c5fab030a6faa0890df9818a2df7af5776f72948c0f609668af51082ecf414f67ff3515acdf2c3a399f16e564ef16c2f4cf1063df3eea19148ee9983a6ee1efff2ed2257f0ec2e6aa7eba9b53beba23326eb85ca54eb523aeceb156179e9a3dbc4e98feb7f
  | 7, 0 => 0xe5b85aa6e269044ac3e14ac6b98e8086b762f0afa78f0814974979bd8fd54a87599be9b2569c8b90564c935634b0cb8f2c35619121a8620b202fbf561f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x428820000003840c0042908402002140e203002026210080000310404000000000200324c820100000030808000003840400208044060000000006001a02090180000000014002098a40341340853030018262900800c9038804006810a40600320062010018805100800c13208052a6808260600104c82010018a0710080101314805926810a606c134041303000000000100108314804000000000000304c9201
  | 1 => 0xc071008000000840c0020814406000080a203001a003100800c1018804002881c40600404c8201000824290080012104804002081440200404c820300014071018000a0388040060980406001040e2010002460900800003204040000014202001040e2030000000002000060288040048980406000080e2030018205100800d1104804008299040200048412030008203100800c501880400000000060032406201
  | 2 => 0x208808000010440c0000192206000008510300000608808000002840c000910a40600424c120100082649008008502880c004090040600324c8203001a0051008000030440c0042992406002148020300000648808010532080c0082982402003040e2010018a621008010830480c008090840200144c02030010a011018005120080c006281440200000c510100192051008010520480c004898840200104c1203
  | 3 => 0x190206000008410100000428808000020040c000010220600000c0103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x60478e0634083180c58114240810220081021c3010a042010608080
  | 4, 1 => 0x22041810204803
  | 5, 0 => 0x46890a02448112287cf1d386c9193464c012e489160204a812850992
  | 5, 1 => 0x5a040ac560d529246419228541830284a1250513833e8c90124992a4
  | 5, 2 => 0x245178124c40b0501c694321872b24ad08124646ab56bd719569c921
  | 5, 3 => 0x78edd1404e89122461c817050a1228dc0926cd5a3324c908142b891f
  | 5, 4 => 0x571018156055c342e611c825201f740dfac7e189167c05ea856ac192
  | 5, 5 => 0x2451c929850a4b952409b020c0b93d2092b281a3c666489016af1545
  | 5, 6 => 0x46515815f407ac5475500320ce179e0419a573944756c89033e96694
  | 5, 7 => 0x24ac937294c9364e5192b0205992664a92b24ac19924ae8a7025093e
  | 5, 8 => 0x28049394270a1242acbd65aae5925754ca874c19019a09d5402aca21
  | 5, 9 => 0x60df9150640bf240eb86660409224e40ab9884c993204a122404938
  | 5, 10 => 0x481b524b4a1e02055d95961f19829e4ab2464fb9
  | 6, 0 => 0x8984b92565c094c04959256495aebf7095e2e85694bafae14b64ad01
  | 6, 1 => 0x32aef21be66e3ebe655be3c067967c78b619eb4f2db8b4921bc78901
  | 6, 2 => 0x5664be1be5295ab648f5bb679092240493e2e4959224acb2b2e500de
  | 6, 3 => 0x7c596cf258ca1488480815aaca44328721e5a871abc5680992e58f1a
  | 6, 4 => 0x7caef2db77cb944379f5abd695ab2d6819a7cf9f01b85f21e2458b5a
  | 6, 5 => 0x7d70ce43d7df5f2848c99baf95db5a78b1632baf035cac91e5af9f62
  | 6, 6 => 0xb484a1e5650a5bbe5cb943d94f010252dab5b127de5a84a443cfae5f
  | 6, 7 => 0xc08679abe49694b46495bb74ad64b4b50dcb45c097ca5d5992e5ca1e
  | 6, 8 => 0x2b5aad583b8b6d5c02ad0df336ca122c5addac768b122d7892b
  | 7, 0 => 0x3264ca14264ca13264ca142850a14285099
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 5 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 139 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 139 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 99 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 99 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_45

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 1, 3)] (by decide +kernel) (by decide +kernel) low_53

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (21, 5), (37, 5), (8, 9), (25, 9), (12, 13), (12, 44), (29, 13), (20, 16), (24, 16), (21, 17), (25, 17), (32, 33), (32, 48), (37, 33), (36, 44), (37, 45), (40, 41), (40, 44), (57, 41), (60, 44), (61, 45), (52, 48), (56, 48), (53, 49), (57, 49)]
def r1sG : List Nat := [0, 0, 4, 21, 37, 8, 25, 12, 12, 29, 20, 24, 21, 25, 32, 32, 37, 36, 37, 40, 40, 57, 60, 61, 52, 56, 53, 57]
def r2sG : List Nat := [1, 16, 5, 5, 5, 9, 9, 13, 44, 13, 16, 16, 17, 17, 33, 48, 33, 44, 45, 41, 44, 41, 44, 45, 48, 48, 49, 49]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 38
  | 5 => 188
  | 6 => 154
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcf76c9fdfe39236df2aa994c44ef722bbf0c6a3a9b42c0ea8942ba6a47cdb4b9def629b98e52c04965c4f0b953d90f9854c5fe0808b6d576f20ac466ef41998512e6f184575e2374028be0f3daa36c238023bde369e54bc36842230363cd594357cab6d2e4e1b1d28a5bbbc2785bb5421fe943121a0cc2320fd0ad51a9002e01526dd7511432a580e3574b10b781e4109f957e708d9577f
  | 5, 0 => 0x4cd917624c97d10a4b77d0a24ac30f6a4a2d69004a08f71748a73587489d0351477e1268477d02e94591f6a744dacc6b42d29a89426b12b74063a8b63bab389a3b728aac3aa9af3e3a528a443788b22b35da45f235b3b4823517fb4c3285f4c43165f45c30549f552f349eed2bfef5df2b4f98362a2f97ce2953eb3e2771f82227110403267aeb4b2655977525f174d7255aeae323151547231460ce22691fce215461831fe2d2ce1eb7e3b91e82e3861d97e3511d2b08661c2114cf172fcd9a1665bdc9158d886214d96a2f142f20a7142170351175b3f6115e58241155832b0f2f613b0b02f9950ae61d7b0aa448dd0a4148a409c61d1309844875064ac4e1
  | 5, 1 => 0xb636dfd9b62091f0b5216cd4b5015d6ab42b7e81b30b7e19b20a464eada70cb4ad1e433bacee8b2cacdcfce3ac870c4cabbcfc7baa4116eea81217afa5d72280a5a6a055a4869fed9ffb878f9e1fde2a9db7f1b39906510e98a88e9c97e650a6953d90f98f261a108e54202d8e0619a88da9384b8d86a45b8d341fc58b8aca6289604e2e889689fb886945698840a49f87af277c84546dd47d1db9a07c0995e1756d523474b1052b746ede6171f5c533709091936ff894716ae9e32d68b55aec67329c1e6621603a65dd61e264e89eda64e33e5564954d2763c33ded5ff1f7205ed1f6b85d5b6b0c5b482c1a58b80f2958595e7157395e0952223c2451023bbc
  | 5, 2 => 0xfee2bb76fdc2bb0efc896c6ef66f8266f582bcd2f54935d2f4121414f2b06126f15e3fc4ef07009beb43ed36ea6daf8eea537d02ea23eccee9c3cb3ee65da430e3e339b9e28d6eb0e284b193e0346a01dfb45692de0ac5a6ddffba7fdcdfba17dc2087f0dae5e0dada4502ecd6f61e95d6d46918d5f5ba33d4063ec3d3af844cd254eeccd131c019d120ee58d0a3c694d000edf0ccdbae6ecba47410c9fb638bc9891f6ac67bff78c6668796c4e2392dc3e0afd1c360d077c240d00fc223f3f5c1e21f57beb7dc1fbd732eb1bc532e49bc0725a6bbe3ddedb90ec94bb85d0e08b774c78fb76e9528b702e70eb63d4b4e
  | 6, 0 => 0x7234b297704f405f6fbf536a6b5f37666a48090d67f910586685bbcb5f3e9b1059e07bb95832ef735791265b546d3160506ca3405001e8374ff6ba1a4b7b5c0b4af5bcab45ab9a484561747c449839e44441741443e2c35c43bf601d43008fa7413a3cf640bda86c3daba10f3abca6d3399ca66b382135f537bbfe1834d6177a345536ba343d686b3426683c327c7d042f4278dc2e2278742d7c684c2d46cbe42d299f7e2b03e4a926fbef9725a9ce3522023a551eb93dff1e0f59af1c751f171bde04401aa932a11886e88916d8fd21120450360e75550c0dfdc6d60afefb050a972e000a4148a408c106de075297f406c6a995018aaa50006bdb7e003f1008
  | 6, 1 => 0xd8d4ca31d857ce59d7f91da1d734e786d6cd5221d614e71ed5b63666d3d4dffdd1673e23d0ce8f14cee29adbce63bf5dce333d32cd133ccaccb48c12cc37903ac9f4a8ffc9891f6ac8f078f6c7d0788ec04c0e77bfd6be93bf6964e8bdabdc9fbcaa5343bbb03a6fb80761e7b2b79cd3aeea3562a8fc939ca800c496a6e0c42ea5b82e9ea4dc20049fb4e36c9ac0860f9930719f98e0db98986661ce9852f4fe9816f00693f1341093562730918472589130054090b5a53b8e72be008d039d9a8ca4ece28c7e9ded8b84ec7a857113ac856ec4e78499f91a848fb5f980e35f7b7fc35f137cff91f17c198fe07bdf91897b80e0d17aaf7efb79dd851877e32820
  | 6, 2 => 0xfcfcfae5fbdcfa7dfb534a36f908b37af7ac5ee8f68c5e80f66f8266f62dadc8f46c4204f18ea2a4efbcbc5eea6c2061e822043fe72101e6e68852d7e5b63f85e1f29b25e1c2782ee1151e84e0d29abde0632a72dff51e1cdc22d962db02d8fad9f4ca99d977cec1
  | 7, 0 => 0xe8865fd0e335c3d3cd7c0010cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21db479dde1938a29818cff9f0a79ad02ed788d0285782e51cd6c6cc4666921a5eb6888f6dc66c80b75433ec29130ead96726460bbe1acbddc7
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000003003300330033003cccc8888cccc888b333000033330000cc00cc00cc0000030303030303000008888888888888888000333300003333
  | 0, 1 => 0xcc00c000cc00c003333323233332222ccc0ccc0ccc00003000300030003000ccc0c0c0ccc00003330000033300000cc00cc00cc00cc03030303000000000
  | 0, 2 => 0xccccc0c0cccc0003030030330300303ccc0ccc0ccc0cc0323232323232222200cc00cc00cc00003030303030333330000444400004447030303030303000
  | 0, 3 => 0xcc0000cccc0000cf030303030303030000c00cc000c00cc033003300333333cccccc00cccccc03300330033003333c0c00000c0c00000033003300330033
  | 0, 4 => 0xcccccccc0000000333330300404040404044447300330033003000c0c0c0c000c0000333300000000333300000c0c0000cccf300300033000000
  | 0, 5 => 0xc0c0c0c0c0c0cccf333333333330000c0c0c080c0c0c08330033033300330388cc888888cc888b333333333000000000000000000cccc303030303030303
  | 0, 6 => 0xcc00c800cc00c803333333333003300cc00cc0000000000011111100111111ccc0ccc0ccc0ccc3232323222222222ccccc8c800000000000000030303030
  | 0, 7 => 0xc0c00000c0f333333033330000cccccccc0c0c0c0f0303030303020200404040444444447330323033303230ccccc0c0ccccc0c0000000033303330
  | 0, 8 => 0xc8c88888c8c8888b3333333333330300c0c0c0ccccccccf333333303030000cccccc88cccccc8b300220033002200ccccc0c000000003333332200000000
  | 0, 9 => 0xcc00cc00cc008800033003000330030cccccccccccc888b333222200000000ccccccccc0c00003330330033303300cc000000cc000003333333333333300
  | 0, 10 => 0xc000c000c000c000333300000000ccccccccc0c0c0c3333000033333333ccccc8c8ccccc8cb030202030302020cc888888cc888888101111101011111
  | 0, 11 => 0xcccccccc000c000f3333333000003038c8c88888c8c88880030303000303030000c0c000000003333300033333000cccccccc0c000c00303000003030000
  | 0, 12 => 0xcccc000000000000000111111111111cccccccc00cc0002222222233332222cccccccccc0088033330000333330300c0c0c0c0c0c0000000003300000033
  | 0, 13 => 0xc000c000c000c00000000333300000000cc000000cc03333222222222222ccc0c0c0ccc0c0c03000300030003000000c0c00000c0c3330333000000000
  | 0, 14 => 0xcc000000cc0003333330033330000ccccccccccc0ccc3333333033333330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2e2848140e24b01408544944080809340a1049241204900408241114080c8014083c10141c10482408346014082c48140a2848840e1030140a10182406080804
  | 4, 0, 1 => 0x404c004088c0984080ca0244424f01412640a1408080984125010042e80c8140e7cf014082009d4080809c436284014080c092408501184086810142e640984
  | 4, 0, 2 => 0x82412540804918408801014089010141c5c49940a101184
  | 5, 0, 0 => 0x5c1018150a104af02a557041250f280082409240e142095aa1c22c3c0543843cacc2aa08240a850e1018150a1c2895001428412794a85082542752e1049e02a24f0100a5448150013a8412780a65
  | 5, 0, 1 => 0x8cc48202ad82846a79438508dcf284127841156cd4f0100a1c2093cd1570466300a8406780a9512c8f0800a5c2203c054b850824f28e0824f0852e24f0100ac42841279421e0261828410054185
  | 5, 0, 2 => 0x7a1420950a1c20f02a15e8902a002870a104bc50e1049e76a1049e0285438508e84aae0a1048255c2410100a1c284663143b3180402b6082410150e1420904a1c48202015c8412080a8412780b85
  | 5, 0, 3 => 0x82410130ab82843c61571e02600297082591e55c1049002ab820304056204120542c10a1049e50f0c2423cb0449e0201421e0404c2c00a1049e50e1018202a1c49902fd5f0412780a8708254115
  | 5, 0, 4 => 0x5c1121e02a1cdc902a1640412080a8434780a950a1049e60a1c2473c61449e020182850824428512200a800b18209040547170824f2870a78c0050a10f184ea78098009d4284127a2a893c062805
  | 5, 0, 5 => 0xe10f1822a1c25112a14384127a829708240a850e1424f3ca1c2095e0543b91e640a8708780ce59b302093caf421e0261420902a14a800824a0249610f0130a125091005401712640a2e08240925
  | 5, 0, 6 => 0xe142033ca1c19e020142893c013a84127843b50e10601aeb54284122144815002b2d51220080500101013081423312214284127812b312200805a824f0152a1e9841349449e040402ae08257815
  | 5, 0, 7 => 0xe10481b8ab82015061449e0202da87b41198150b502093cb5049e02016c841205428508784185082418202ab820964795705080cf29e1004c0055c0cf0100a104880361420904054a8406781015
  | 5, 0, 8 => 0x5c1079e02a1c28450614381506002843c04c29508054184ea1420911495e850824f2bd12780805083449e02a5c2090405438964780280092840142e1198902a1c209baa143843c04ea871c1049e5
  | 5, 0, 9 => 0xe10481c2a5c21e026143c93c0702870868f015be1049e02ab821e024d4385083cf28412788a750e3cf0100a6c20904056f0412780a87087809350010482028b820928094d8466200aae0824f115
  | 5, 0, 10 => 0x82848802ba049e020157040404c29e02600565ce24f0152a1c20202614384127b32c8080cf015ca10f0130ab82090385400508241200120808040824f644eab821a3c0571850824f2e20824f015
  | 5, 0, 11 => 0x5c1420950ab8481500142091006ba8412780a9500101820281449e100157043c04e2bd080541850ee4c8130a10a8904054284d024f28410640985
  | 6, 0, 0 => 0x1c233180540093c0405650e24f0101a580070824101500d82353c05439b08ccf01600104b23c21438413240a86001c251127940170824f01590b82093c05800412780d650e142093d49a4070824f016001c24a3c05632e0824f016
  | 6, 0, 1 => 0x8cf4093c05839b0878098601042093c0543843c6409860e142093c2183893c2008065c1049e18059c84127840160e1048151a982331278401600f420902a140077224c8155c1049e100580041220c81500b8209040543b9083cf016
  | 6, 0, 2 => 0x5c1049e02a59b0708240a86001c2843c61438412780d76001cf01300140043c04c2750e1049e02a583b908240a86001c26b1205438466240a86001049e031543850824f0c60e24f0c0201802e087809855c1c20902a183843c04c006
  | 6, 0, 3 => 0xee423312058384120545865c6c2093c05970708241016001f604127943893c0405660e10481506183843c05418600bb3893c0543c30a1049e60e5c2093c05838412780e06001049e02c15704120cf0160e166041279800412200a85
  | 6, 0, 4 => 0x142093c9d43843c04c6f60024f01009d5707087809860824f014fb983d30a1049e601542091005402e0a1049e500b849e0201439b0a1049e60824f01009d839b12780806361049e029d800466244015001049e040543893c0406d6
  | 6, 0, 5 => 0x1c2096479404b0824f01501502093c05570412780a860010f0802614007082639e500b82033c056a87087809860fc02093c059cc10824f01600a82093c0543850824f116001c2033c0543b9087809860e1199e026180070a24f005
  | 6, 0, 6 => 0x5c119893c058000082410140e142096a7983896a7808069a1c28412798b84127840160f682093c0580070824f115001c20f3c05570412d4f0160e125093c05b8870824f016001c2015061403d0824f0150e142093ca183893c054006
  | 6, 0, 7 => 0xe24f01009d83b912780806721049e029d838508cc49e600134093c0543b31278080608cc49e029d97550824f0160824f0802018d84127840165cd82093c059704127810165c1c28412799707127808065c1049e029d97390824f016
  | 6, 0, 8 => 0x5c1049e0261802e08240a85001cdc93c054384120540060e6c20902a19707080cf01600142093c21438412780bf6aa1c284127980093c2008050fc82093c05aa87127808066c1c28412799b07127808060e142093c9d83b90a1049e6
  | 6, 0, 9 => 0xe142093c6183893c04c0060e10f0131cda3070824f016001c28412a1400712054005001049e02a54004120542750e1420984798384d624f016
  | 7, 0, 0 => 0xe119893c0597070824f0160e104b53c05838412780a860e104c93c0580070a1049e5001c49e0201400412780a7500b82093c054384127808060e6c2093c0583841278c8160e133893c058007087809850e1049e1805838412784016
  | 7, 0, 1 => 0x38412780986001c20902a1400412784015aa1c2093c059b070824f0160e1049e029d83b90824f016
  | 8, 0, 0 => 0x70824f015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0100c0c383fe53e58fe03e48af82a405c71618ca5325801fc1b7
  | 0, 1 => 0xae02bc0fe73e58fff3e580c00380fe73e58fe03e48af82be05c70010
  | 0, 2 => 0xfe73e585d8d62bfff3ff8de73658507d418a38e9e701ac1a75c71798
  | 0, 3 => 0xae7ea575c7179c007c017507d5bfff83fe8af82be75c01608507d41f
  | 0, 4 => 0x3fef0003fcc218c9a7af82bc05c71418fe001a7018c1a7ae02a40
  | 0, 5 => 0x5c717bfffffe585c51798af8ebe3da53658fffea5000001a7a38e863
  | 0, 6 => 0xae02bc0fffebf0af8000011ac5a7fff3ffcde73258fe70010000178c
  | 0, 7 => 0x18c023fff3e58fffe8735c71618218cda7fe73fdcfe73fdc0003fec
  | 0, 8 => 0xde53658fffffdca38ffeffffe850ffd3ff8ae02a40fe70010ffd0010
  | 0, 9 => 0xaf82a40507141cffffe58fe50010fffd618ff83fe8ae02a40ffffff8
  | 0, 10 => 0xc00301fc010fffd79cfe03feffe73fdc5c51618ee53a5821ac9a7
  | 0, 11 => 0xfffc013fffc033ea53a58018c0230070010fe03fc8fffe870a202840
  | 0, 12 => 0xfe0000001acda7fffd418ca53e58fffea50fe03fcca38e840007c017
  | 0, 13 => 0x507141c0003e4801801a0fe53258fe73fdca3828600070194fff0010
  | 0, 14 => 0x5001408ff83e48ffffffcfff3ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc100fd7ff83fadfefff00bc020fe01000d60100cad72fd0ff43fd
  | 0, 1 => 0xd60380fffffff0fe01000d603800d6010000000000fe03e00d60100
  | 0, 2 => 0xfd6bd0202940610fe03e0cff73fdf01fc02f29feff05201000d60380
  | 0, 3 => 0x1401d0d6039cf01fc1ff01feffffebfe20fe03fd0000000f01fc1f
  | 0, 4 => 0x3eff0003e9e3008c020fe03800d60100f0082fd02942fd0d60100
  | 0, 5 => 0xd603fdffffd020d6039c0ff43e1fadfefffffc10000002fdf29fc63
  | 0, 6 => 0xfe03e0fffc3e00fe01003528d020fe03fccff73fdfffc100000029c
  | 0, 7 => 0x294061ffebd02ffffd630d6039c3008c020fe03fcfd6bf9e00002fc
  | 0, 8 => 0xcad72fdfffff9ef29feffffffd02fffffff0ac02e0fd68100fffc100
  | 0, 9 => 0xfe03e0f00bc1effffffffadc000fffc1000fe03e00000000fffffe2
  | 0, 10 => 0xf01fc030ff4100fffc39cf00befffffffff084029ccad72fd3528d02
  | 0, 11 => 0xffffd03fffc161fadfefff29fc630d60100fd6bf82fffc160f00bc02
  | 0, 12 => 0xf0080000520d02ffffd02cad7efffffc3e0f00be9ef29fc02001401d
  | 0, 13 => 0x1c0003c020fe03e0fadf2fd0d6039c02800600d6039c0fe0100
  | 0, 14 => 0xf00bc02ffebd02fffc3fcffebffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 116 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 116 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 116 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 116 then wireAt i else 0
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
  | 4 => 32
  | 5 => 300
  | 6 => 275
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8ded4cef522569cf156552cefe7c8b5e9755287ddffba7fdcdfba17ccd3a91dcbb3a8b5c9891f6abc9bc670b85d0e08b483aa4dab6ba9f39e9456ed92ba90017f607e42740e2c2c71f5c5336ae9e32d5b6b29714c74bbd148148ec43a6db5b536e87d62288caf071f947d5115344e4b142f20a713c900530a0ae630061f56d3
  | 5, 0 => 0x332fd914320fd8ac3157bfd730f13b0130ead9672f1fcdb62ed5ee352d75a4bc2ce02ac32ba9c4162b755ee629d0e716278802f626fbef9726f70f1d2657b8b625ea870d25c615832594ed4824efeb7b23b78a9923875df723678f5e22db7bff224a2ae1207f591c1e4052c61e0f59af1dfaa2761dedc8ad1db43f671d8f17f51ce9147f1bc933091b3e48db1aa932a118cc957317bbe0f916f1d12816e0379316d8fd211641c39714e2769313c2762b1363c57311e1968a11cd8a8e1030c34a10282af40fbb749a0ef43f040dfdc6d60ceeae850b8311020a105bd40960129e07a2380c07768968075297f405acebbf03a67a4b031b2553012673d0006bdb7e
  | 5, 1 => 0x6c6cc4666b6954fb6b442ed36aa8cf5d69ddd22e68f78fbb68b173b66853051f66ad7399654f8661653667d863fe7eae62e48f46617efe5e5ffc3f905ffc37d55f5e0a175f3b04c55f0a98bf5ef21cee5d5df5db5b7e8693595441f5567eb54d5663afcd5644422755b0d80b5558c17b54ccae1c5490d7a3543226eb52ebad895263b1bf51974264506ca34050679c77504427884aae5a734a7c39b04a2b3b3249cb2fda4870998448148ec44663f08a44a76654446fd07743039db142f70c7241f3526e4175dc70413a3cf63f02724b3ee864643d06ba2c3b35c29d3a20694a394121ba38a1b82a3804c9e837259f0335fc7a9c35adad733592c64e3426683c
  | 5, 2 => 0x9fb4e36c9ea1701f9e9d4b659d61b5239d44ad599c9ac9099a9b36939a69739a9934a1fb98ae2861986661ce9697b70895646c7b9439fa2893e1e0c4935627309158140991300540908fbf90908d531d9003ac318ee8defe8def666d8d84afad8d82ca678d74ee898cf145918bfd22d18b9a53a78b2f1d658a98c3508935482088ccb7fe86f6374e85de074e85da19218563a62b8551f3ef8521803784239c787f1e95597ef74ad87e6b37797e4549697e2d67d57d9ea3ba7d978ed07d3ff3027ad7f2027aaf7efb79dd851879ad02ed788d0285782e51cd76261b9e7517cdda74faf1c074b91d22739f9ca172dcc638717e659b716ca02d6f4395556e5716ce
  | 5, 3 => 0xcfa23d38cef8129ace6bff3bce39afb4cd7c0010cd745d7dcbee4a83cb1ac307ca06cb65c5dd5480c5117cbfc50626ecc502c98bc4838655c425d95dc2cce36ec278224dc26e32b6c0df41dbc0039f3abfc5ac50bf4fc498bf45a2eabcaa5343bc60b320bc371069bbaafd0abb41c5bfbb3145c1bae31507bade275cb9eeb1a5b952bb19b8b01893b839c0e4b832bab1b817f347b6aca54fb2b1d796b225c437afe241a4ae56697bae3da3ddadaa681bac377645abd8c58da97fd52ea8fc939ca7ccc245a7917a23a6acc1dda655fdfea5875ef1a4dc2004a4353d8fa427ef35a394194aa35f62cfa347918da2b587f4a281c3b0a1cad227a14e173ca0173826
  | 5, 4 => 0xffdad9cbfedd4f40fe4ece6dfc989f54fb19ee34f9759d78f93aee55f8ddaf84f8b9091ef868f472f7dce113f7b4fff7f4eff3a7f4bf56f8f499ce99f152569cf1440d38f0c577bff09bc323ef5860cdef18e3f6ee6061f4ecdbb786ec30d88beb1aa93ceadf1ffae8476508e7fb4921e7466b3fe3fc68e4e335c3d3e31d8a3ae159e727dd61653bd9b23865d8e22c96d86beb13d7dfd7b4d7b95473d64b9f8fd4630bc8d3070983d28da145d102774c
  | 6, 0 => 0x473ecbde470002204637ada745e6331444099ede43bc545e438ca306437d8b7f42e5c3df428713274149bbcb40a3b38640455a1f3d7edb8f3bf7aa8e393df5b33848117736c585c0358d480d34e41ba7332976b233054d3b327939dc32624a783260653231a0703c2ff1d6852f9ed8a72ec86fcd2e6acffc2dc3c7bc2d3836de2c9b71eb2c3cc1332ae9efc329aa03b124a78eaa241d2fd823b7f5d721232dd12100ebab207b33cc1cbf76191a81b71a1a404ce9163e719b145db8a3145aaf3b124c7d47121598db0ef334200d14f4620b8b0e640b696a0e0b3dd607094556be08f8b39005304ddc04c36f2003b5e5e901fd7f1b01fcf0900165ceae00006513
  | 6, 1 => 0x7f346c797dffc10e7d9841007d1812c87b3ea68a7aa3c0637a1ea62279bff56a794d838576ade485761bee36747577fd744bcd4e7445d9ac7276daf27058027970235e056ed843656e66862c6dfe68036cb46a0c6c091bb66921a5eb69037428674d25b66711cf2a66096fec653667d8651a2942648c8d7361c1332d5f542ded5e540abd5cb0fdbf5b9ff6d75b4da48d5a663c11595dcf5f58b410995842d63c57b55da656955d3e5684e2c65636ac8654a275ab545cd50b51b16e5150cbf8084ecd458b4e47719d4e2ffb6d4c65983e4c076f6a4c06e7864b29f2c94a9ddf6a4a751f1f499f19ae494068f648cb8ba9489a46fa485063c647dcd74c4779459b
  | 6, 2 => 0xb67a6c83b61bbbcbb5810d73b4e69fc1b447dafcb3a11441b30bcff0b0b46aecb061d295af7648c1af2a4383ad8e852dac092051abd66925abd57362ab845ac9ab5134f3aaf972f6aa5a2e64a9550c6ba8c1066ea7eb2b12a7305970a6821376a66dc3a1a5e25b97a4d17b18a44567b9a1763a1fa15495c9a0ffbe86a05639b79ff788ff9fbd8aa89f9677639f6683e59ed5c8239e8e17399dbc80f79a727f3599574d2198cb39c297d4c16a974433399673bc8796035f119435fb98938a29819360afdc928b07269132a1138e8ba3f68e58c91a8d882dad8cd8e3ec8b7f2d768b14505d8afb7ec68af95795827b89de818a6f76817645f381357f02802e4f70
  | 6, 3 => 0xf1fa7d4df0f73589f0bdfbf4f0bb3d21f09884d1ee3f4a8eee343dd0ee1b43fded448ad2ed04c123eca0c8ddebdda1e5eb0c2bfdeaf833c0e8865fd0e7ad1545e78b0b50e7146636e708ad03e6a9fc4be6804f56e5537acfe4f948cde4d6f76ae4c76770e23bf65ce2065f60e0a604e7df966d64de61866ede4e3a7fdae86ee4daa42842da226944d8b6a7a5d7505545d5fe33e3d5faf238d59c4180d3798aa9d1df93b0d1191397cf0e756bcf0da3adcd5fc17acc3269eec9f928a4c9dab419c99fd69fc7ff5cb2c7a5af52c771c7d6c72d62cfc57e2f84c497efddc1ca31ebc17980f9c13e1e8cc0ca2c5ebe2129a2bb41c5bfbb1f5e62b8be70f9b70e598c
  | 6, 4 => 0xfffcab18ff343c92ff18b6cdfe48f749fbf13dc3fbcfc1b9fb7e49c5fb439ac1fad67edcf71871dff6b9c127f64c7153f5453742f47ae760f3ab496ff34c98b7f34116fef24fe464f22bfdbb
  | 7, 0 => 0xe3c1d732e054aec2dda09adcd3b21256c2a4578ba323d1d6653667d8390efd9136487f012f8f29321944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a4210100000000008006808240400410812020000c07101000020188080068804404000080a202001a24010100091038808006000c4040034484202001800510100104324808000018020400000000030001407101000000000100080192404003400a2020000000002800c1300808000000000295300803028220064981544c0200c082c801926045130080302a019205181500c9018c08000000000000000c4101
  | 1 => 0x4288100000204408000008220400000c4102000006288100000038408000019020400000c9102000004208100000008408000000c20400000851050008260101000c9320808000801c40400300022020019205101001012108080009180404000000a1020019203101000d0204808004090040400300802020008220101000c53108080048980404001448020200004071010000602880800091924040032402202
  | 2 => 0x100408000010020400000c1102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2000011000000000c0810004005001c080060030508041800208080
  | 5, 0 => 0x22408c0254901024048902504931a48591200478e12346011628089
  | 5, 1 => 0x681362409a12040813204681304070e024cb810204b0d022408e
  | 5, 2 => 0x3408e1c40010122468e1a384811a388101c24e0930046801c2c80b
  | 5, 3 => 0x423858e20800803e24f01160481026048091800481022449d022470e
  | 5, 4 => 0x4a8860e00048810290089162468b203809e1e3c098428d10e1238489
  | 5, 5 => 0x160480d50346a718409101a246901c4130d020408920044811c7808e
  | 5, 6 => 0x122c08912ad501124008112047011200490322548e1c04f0b1c2c909
  | 5, 7 => 0x1cc408f2600900602c58102048225e6c49e5c4009016b40ac1c3c700
  | 5, 8 => 0x122c08012b458902048010238090580518e1c2c710640481002385ac
  | 5, 9 => 0x1cd17891c39989163408b
  | 6, 0 => 0x58e88b9202cf363ce058e3c245813cd87016e4448b6c05a8e12d4581
  | 6, 1 => 0x3c39d9174fdf0158e9eb670e088170e008112f008920047093cec5ba
  | 6, 2 => 0x6c05b0b02b0841122458b1605b0e1679aac22ea00112b1d102225e0e
  | 6, 3 => 0x12044b612b04812040f3502404897cd408958056103cd409e2241b0b
  | 6, 4 => 0x1c405b5124408922048b620384b61c247016af4809022cf35222c810
  | 6, 5 => 0x58e883d6c2dc0112d48366ab1c0b7641c353c7858113021011244809
  | 6, 6 => 0x1c4048102b1d10162dd012205bb8203880b02e9e39840408b5840836
  | 6, 7 => 0x20b081e7424f103c2c8093ce1aac70fd63a1d05ab80225d0e02444b8
  | 6, 8 => 0x2c4b61c4008e6a7963a0239c2c742c481
  | 7, 0 => 0x78f1e3c78f1e3c78f1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 4 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 188 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 188 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 154 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 154 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (2, 10), (6, 14), (8, 10), (26, 10), (12, 14), (12, 44), (30, 14), (18, 16), (20, 16), (24, 16), (32, 48), (34, 42), (36, 44), (38, 46), (40, 42), (40, 44), (58, 42), (60, 44), (62, 46), (50, 48), (52, 48), (56, 48)]
def r1sG : List Nat := [0, 2, 6, 8, 26, 12, 12, 30, 18, 20, 24, 32, 34, 36, 38, 40, 40, 58, 60, 62, 50, 52, 56]
def r2sG : List Nat := [16, 10, 14, 10, 10, 14, 44, 14, 16, 16, 16, 48, 42, 44, 46, 42, 44, 42, 44, 46, 48, 48, 48]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [68437050134544]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 16
  | 4 => 34
  | 5 => 86
  | 6 => 70
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf19a496acf776a52ce5d9473b34ddd5f7ebe741079fbfb7765900bbb63e114165318c06c437a16703a6e3ce931cb7cbe2c71a9ff1ecd23781691935f0a92c7c2
  | 4, 0 => 0xfa640678f42d7879ec1512bae483efd8e2a6df6dd60b810ec87c2d3cc6c67e44c3eddbf4c00b417cbbd6cc4fb70d0f66b336cd3cae3245c89d56b69c95ceb5068eac23008ac4a4db870d08b2828277ee7976fd8d77eedef7563c8d8f562d90e4543bb3524ad85af745a6332d2dd8b08a252c195213ca1acf0de0a75108ed0cd80472ce3401d1ff00
  | 5, 0 => 0xb621a880b0d10a65b0449018afc1275aa9e6a521a698f08fa510d1f9a3e7b3dba2548ec4a21ca0d39c421e9a991c601495a78ea5913721508fb230158d79890e8b77d98d8ad5003e88ff49d68897223d83929ac97f0950ca7e5c1ca47968822b74ee438774da822e72ec911372c8262f721ffa406dd10a866909113866a991586616f5f163f654a06084dc615db57ece5ce287be5c1fbaae5a2950b454ff652b541ee8fc5392121650a951c64f70a4d849d2fd1f45b18fe13d13d74d3b029a5338f7a28f3769b7af31cca9f4300ad86e2427cd1b21e332d22074bd42199e689b17ab18fc1622fa6615aac36c157cfb5d0fcb7ece0dd22bef004ab143003c20ca
  | 5, 1 => 0xfd2661ecef94292eea1c87f1e9f272e0e86a544ae5569bbee3da4e9ce1efa2a7e070d86adffddc00ddceb740dc13ce7bda1b39a5d96a3587d41c485fd318a8b1cfc45b79c7d28c00c76f3206c574222ac4b728a5bfb6f982
  | 6, 0 => 0xe3655606e276f2b0e171decddec720cedc8f015fdaa5b390d86d9421d635c815d5cacec8cc76b31ec995b2d9c2a3927fb6cffbabafb786ceaf9bf0daad0c96049f91547c9f2d73bc9e703c399e6b76bc9c421e9a93787a549373b4d791ff33658efe3bb088ff4a6a85d4c82284de9fd17db383d37908649472ba69b970b7961d6db4f8616cd73de55c0800fe555538ef546878094a5d770a4968b5bc46c3f18246bfb8ca4137513d3ea55e6136864a97316c5d4a2d5e13cc2bbf7ee429a42bec28e1c41028d6cd9d27dd5e9b26459eef226651e72078518b1dec134318c456a2143eac4b1102bcb90df60a700a069275087e73df058c53d1005183e9002da568
  | 6, 1 => 0xff679edafeb5ff2afdfd34e7fa9491ece59d7575e36f554f
  | 7, 0 => 0xd1229a47a92b7524a213004790cbb5b285d3f3cd8159b529616ad6cd5f32b75e1a3d9d911a38d814
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa8a8a8aaa888895401540154015402a2a2a2a222a222a00550055005500550000aaaa0000aaab5554000155540002a802a002a8022005454545454544444
  | 0, 1 => 0xa800a800a80088015151500151511002aaaaa802aaaaa80550000005500000002020202020222235551540155515402a2a2a2a2a2a222a5454545444544444
  | 0, 2 => 0xa0a0a0a000a000a11111111111111112aaa2a2a2aaa2a2a5500550055004400aaaaa8a8aaaa88895150000151500000080808088808880d554555455545544
  | 0, 3 => 0xa0a0a0a000a000014141414141400142a802a802a8000005555555500000000a0a0a0a0a0a0a0a00155540001555402aa828282aa800005555555555550000
  | 0, 4 => 0xaaaaaa00aaaaab5555555555555402aa222222aa222225555555500550055aaaaaaaaaa88888954000155540001568282828282800000000000000005555
  | 0, 5 => 0xa0a0a0a0a0a0aaaa00000154000001542828282828282828505050005050500aaaaaaaaaa0000014141415541414156aa828282aa828284444445544444455
  | 0, 6 => 0xaaaa00aaaaaa00aa01540000015400002828282828280005550000055500000aaa0aaa0aaa000015555555400140014000000000002a805050500050505000
  | 0, 7 => 0xaaaaaaaa00000a0b5555555555400002aaa22222aaa222255555555555500550000000000aaaaab54015555540155540002a8000002a800055005500555555
  | 0, 8 => 0xa0a0aaaaa0a0aaab5555555400000154002828280028282d555555500550000aaaaa0a0aaaaa0a00044444400444446aa82aa82aa82aa85500500055005000
  | 0, 9 => 0x555555505555555000000a0a00000a0a001400140014001682aa82aa82aa82ad555555555555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x454a186160cc986246088843044079820c38c68c006085843042801821210c1080860838630a1019860a0cc004066080803
  | 4, 0, 0 => 0x42582034041800b43018003404180204000830b3047cb0441a0830040478b0440418e804386cb1a404180034046431643008004400180033041860042e582034
  | 4, 0, 1 => 0x41800f404180044260830041a3109644c083004300830b40418012404943214480828440494a1b4000828434808305400080043044030044608a8643888d964
  | 4, 0, 2 => 0x41828440c5cb034
  | 5, 0, 0 => 0x4c083212ca0832f2c814e0c3659729c2cb42035380831658aac11b2c114c025218b29c1a094965306cb0406a08d9608814e020ca8b29c5218b035380831b50a001212c110e0d36593a8030083004
  | 5, 0, 1 => 0x38dcd966ca601062cd54e0d686cb2826618d965640831b2ca701294a19410636598a820c84b045460928636a3411d36594c024a18da863a6cb035383412536a71286360d4e0d18c0b29804596845
  | 5, 0, 2 => 0x780831b2ca0831b2ced4e3a3659ca80045cb04448083172ca7068c2cb54c02425822800c84b03404186212ca701302c114e022a9432820c74b2d5383548c2ca0831b2ce14e024a196a981a30d965
  | 5, 0, 3 => 0x418ea12caac1062cb54e027a18daa436582035380949608a603165a0d41062cb502ab04a43165383528c36a9031b2c0d4e025218b2bc046cb045041909606a901172c114000041801ab0c6cb035
  | 5, 0, 4 => 0x474d9608b1010636594e0660581a9c86d03165380831b84a7014180594e024a6c22bf0418d965560928636a901165a1141062e5822a60474d9657c0831b2ca901062cb546820c84b29804197965
  | 5, 0, 5 => 0x23020c6cb2c4046cb045563461b2ca603212c0d41064259029c0418b455
  | 6, 0, 0 => 0x9010636594e0636581b96390c11b2c118c020c6cb03600703165a0d4e020c6cb2e6380830c2cb58e020d1cd96600ac10636594e025218616638dc11b2c1180180c6cb035000831b2c814c020c30d96638dc1063659800004190964
  | 6, 0, 1 => 0x38341062cb58e02826cb046390c1410c598c0d0418d966380a49b2c118e0d0c6cb0363809d0636598e020d24d966300831d36598e024a1861b638083165a0d8024046cb0459060106365980180418b2d5383410660598e0d0c30d966
  | 6, 0, 2 => 0x393010636598e020c6cb276006011b2c114c430418d96600701290c59401c36582035390c31b2c0d8e068e6cb036380861b2c1195820c30d966380831b2d2d8e020c6cb4a6480831b2c118c020c6cb206390c30c3659801804190965
  | 6, 0, 3 => 0x300a0863659801c1a30d965380834036598e0d046cb046383414136598e0636582036390431b2c0d80020c74d965380831b2cd9801c049431b54c6010636598e3a0c6cb03600701165a114e0236582036380831b2ce58e025218d966
  | 6, 0, 4 => 0x3809a0636598e0d0430d96638083165a118e06186cb036300831b2c118e0236582366
  | 7, 0, 0 => 0x38341063659801c0418b2d5380831b2c0d80180418d965007031b2c0d4e020c30d966380831b2c118e028218d966007011b2c114e430418d966
  | 8, 0, 0 => 0x1c0418d965
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcef2d3e13e1f39cb307b0703f0dff81e42702483e7396
  | 0, 1 => 0x1c0120f80e43fc3fc4e04908318d3fe1fe1f39cb3e7396
  | 0, 2 => 0x58c40869465bf3bfb4f8490fcef2cf80e420c634fff7fe
  | 0, 3 => 0x58c400b18a127c2487ff80058c5c8c60da3733487fff90
  | 0, 4 => 0x63f6dfffffe2f2acb7ffb07fffb2d39f25d6314000006f
  | 0, 5 => 0x58c5de01e01e9ce8dd38518fff920b1eb9f7337a1a7997
  | 0, 6 => 0xfcff2ec00c029ce886e0690dfcd21ffe40c000342c02e0
  | 0, 7 => 0xfff017fffa43f2bcb7fff970006df3ff3fc0c034307b6f
  | 0, 8 => 0x5bf5dfffe01c8cc85fffb00fccfe886a9a77f37e4e04f0
  | 0, 9 => 0x7fe7fc03301640640de3df3fffff4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fe1fc3fc3f87f87f700f011fe1fdc03c047f87f0ff0fe
  | 0, 1 => 0x1fe1fc3fc3fbfffff800000e01e023fc3f87f87f0ff0fe
  | 0, 2 => 0x1ac0802b42f87f87f0ff0fefffffe000003807808ff0fe
  | 0, 3 => 0x1ac0803581007f8207ff8401ac1c9fffffc6b0207fff41
  | 0, 4 => 0xfffffffffffc5685f7fff41fff1fc0000006b0200000be
  | 0, 5 => 0x1ac1fc00000394f8df29f1bfff0803583906b0720ad0be
  | 0, 6 => 0xe01e03c03c0794f808000001fe081fffd040005f0d60e4
  | 0, 7 => 0xfff0b5ffe1005685f7fff41000f7e3fc3f87f87f700fbf
  | 0, 8 => 0x1fe1fdffe10394f8dffff41fadfcbd4bd047f87f0d60e4
  | 0, 9 => 0x7fffff052035c03c07eb7f2ffffe5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 77 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 77 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 77 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 77 then wireAt i else 0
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
  | 3 => 3
  | 4 => 26
  | 5 => 171
  | 6 => 195
  | 7 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa59246b58fb2301569104401
  | 4, 0 => 0xf9a364adf97dadc0b4f814b5b0d46e28a7c8104c9fb48e109fab4b649468d4128e0d0e717af29bb672b88a835f41d5194feb97ad4961be7948890a5d3d33d47036a2f9bd2ed0dd6624825dc32343bd831eb21b5f1a79845e130a6aa10b4ae44c07223447002da568
  | 5, 0 => 0x6f2e081f6e1b02926aa22cac6a079e7568182a3662c562405c3df9315bcb937a5802cdb356c622ea55d155f652c745bc52199d7a51a450c54e33bbb84cf4a3434a5e472c4a2dee0b48b25dcc4837852f420539b5412b8d6f3f6de0e93e1b0f663d66a3ce3bbd37f23bb773e53866209638643a2337805e2536864a9735bb2f67359d0d1e355c173c35367c463460b32e32fafaa630529e5a2e4ccf6e2e2480bb2c738fc72b8315912b70de0b29faf6fb28e1c410255adc752506e45c1e9ca3591a3d9d911a0f2277182945ff170f6f1a162f71ee13d47b670dcd66720c99170a0b060f500a3e8ed4082b11ee0541c34803f375cc0299f83e02764b2f000e4d6b
  | 5, 1 => 0xbfda87cfbf4075edbd23431abc078446bb401678bac42631ba9c9256b94b17b8b4f4fd70b448b408b3662a52b30ef4ffaed0d5b3ae78cc3bac4728a7aba433ccab7918dea92b7524a8796f2ea6210e6ca54caabea0ce4d009c8306789c7351509be8f4969a60d600996199a7964b65f194fdd3169477f72f94414ce893a9ad0a921007899181b0db916422c290cbb5b28f9d279e8e6c59458df943978c1d94f88c06e6858bbd13208a32f995893b6e6c87ed768b87a1958d8689eef685d3f3cd81b950a28165eeb180f700db806887ea8054bd107d908d537b96e7e57af29bb6786c19b376b2215a76a8289d745954d174455b1d72a262bf702ae5046fec06cc
  | 5, 2 => 0xff18bc97fb712a51f97dadc0f8d96105f7b24b31f5f32b5cf5d37905f4e7cfe2f4d1c4a8f43e4f42f383ccc7f1020b70f0f2789feef30e80eece5a26ee2b10d1eb817ed4eb689a4fea340595e7cd3f2ce3858180e2a82566e14e87f9dfa3bb41de9797cfdcff6e48dbc13b40d8dec0b7d7a5a397d635c815d541e516cfe1cc20ce5bb87ccca7e5d4cbf5bcabcbb85361c868acb8c7d44f6dc72965b5c409babec2b67932c167ac32bfecbf55
  | 6, 0 => 0x4ce1e6e64cdf4d914ca594904c84981748e9f6c2482ccf6f45cf3fe945631431445e367d420539b54200743841add2ab41782dc63f087e6b3e288b363bba20ad3bb55b303b0dd7453af0c4b7389af75a36fc7e4e3484217c3430462c33f562683330c95131c95a622e5c8bc22d8b32a72d4f1bbe29fd5252270fe1ba259be360244abdba234829b52343643822dd9ca422ae17d32051a90c203b37e81e20ac6f1e19899d1a6ed0471a6a0aca19b565d917b655ee16a63733154376031539161d1355d8d1133c174a1110d12210f81cd210c692c60fcbd32f0f9f7bc20d603d620d4f12330c99170a0b5e997d0b281df30b12039906c6225401dd37550095fe58
  | 6, 1 => 0x9e8d53559dd492579cef1a329ac66fc399ffdb2c99f2e1fe96dfc12d90cb0ee88f166cc68ede7ff18c26b56e8be7ff488b32a04a8ac78e468a64414d8a2be4648a016f89893272f186fa538286d370a88605268384dfda7982e759e981a01bba818ae7df8185187681820d8780af3a7a7d1800dc7b96e7e57b62296b7b35d1fe7a48f0047881bafb786b4f767800731176a859d5725c78906d9d7e926d738d916a7562f168cf3417683d438267ee39f26735fba766a04211655dc8f1650554026304fc6862a5bcad62865e7d619c0983616ad6cd5f63ea145e5d1796582b078f581a250b5520dbb9547c4b6f528e11454eddb08a4e9972aa4e0866dc4d54d3a9
  | 6, 2 => 0xf8ea366bf70f6671f65de482f4d1c4a8f48a2ae5f34d38eef29f1d63f115197fed559ffbed2bffb1e7de3c41e718df22e707fc9ee640298ae5223ad3e3fe4f6be12916b5df87792adacb947ada2d266bd70f1a9dd6177c6fd153ccfdd0f31148cfaf19ffceb91fb0ca011d10c9da9c6bc79a7315c6330426c62e3ea9c5fa2786c5cda1a8c3c15dcbc3b07b47c38f8363c312b038be66fc16bd4a6355b9f5ec8eb81aee53b6cb362eb6ae9b28b511f2abb28a5633b24838ceb2360148ad9b8ff1ad8a966fad39bea2ac1fffb2ac1b3a35ab745361ab1d8c6ba9ad1fc7a921514da90a14a1a75076e9a403bdbda2d63845a292d48aa24432fda2130047a0d445b4
  | 6, 3 => 0xfd38dddbfbc51578fafa2682
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeac872f5e8b9f5ec8eb88e7d9fb0c2758fa4e5cfac9e7b792b9c0899407d2307bf4a8681084a759e843ee011903460b32e2e159a262957f7c720b8053b15a3a32e12ad22850cca49c00c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000c90188000080908400003240a2000002464900000d1018800006490a400000180a2000010a0510000006038808006281c40400000000000019201100000c9320808002881c4040021484200000140710100002028802826810a60485400c93000000005080b24d0214c0a806480c600000000000182a0864980001003248010a8219260000324c42020000003080d00d1018c02806481460105400c9300
  | 1 => 0x4208000000104400000010a2040000006100001920310100100214800002881440400340852020018a42901000c9038808000019020400324852020010a0710100104324808004280c400003140a2020020264101000122148080064814404002400e2020000c05101001043248000042814404002440e2020000007081000020188000082990404000000a1020010a011000000031040800829924000034484200
  | 2 => 0x428800000000840000001922040000081100000006488000000314408000000c204000000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8080
  | 4, 0 => 0x58802180091a30182160850910203830c141820804181
  | 5, 0 => 0x161841f0678e1d0c7071b3460c83305cb1510204142648891201878e
  | 5, 1 => 0x587c40854ad49f34a9488504c4273459325487c7864619121247cd20
  | 5, 2 => 0xc20b1b0c48d083e2058f066c5984e44f883490f885e415105c2169f
  | 5, 3 => 0x4c4d9061e683083038a1d16c430860384203a20c25386c1880c9900f
  | 5, 4 => 0xc21cb828404080c7c91f6ead1363e0da9f3e597b410699a54a7999e
  | 5, 5 => 0xedd0806a8fa43e9d78b
  | 6, 0 => 0x6f2224860e1a71092141802202428fd3882891e241051f3d7891e35
  | 6, 1 => 0x88521bc167e3c52892140830043c8919ec6787e340169d2416a9e2c3
  | 6, 2 => 0x10fe188809c4407901f1f11063c68e2cfa478f53bc490441f3ef53c1
  | 6, 3 => 0x8c7ca3d8c9c4467b0230b8c91f9f8091ec64e21e436a2043e8a7d3c0
  | 6, 4 => 0x81013c086920c68021e43490e3278709e448501e35790043f809e014
  | 6, 5 => 0x8a0d3a77ef23be289044682213c74e7c44710f22c1110c4270692143
  | 6, 6 => 0xf043c
  | 7, 0 => 0xa1f2850414107cf9f2850f943e50f94287ca083e50f94
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 70 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 70 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (3, 1), (2, 10), (3, 11), (4, 5), (7, 5), (21, 5), (37, 5), (6, 14), (7, 15), (8, 9), (8, 10), (25, 9), (26, 10), (27, 11), (12, 13), (12, 14), (12, 44), (29, 13), (30, 14), (31, 15), (18, 16), (20, 16), (24, 16), (19, 17), (21, 17), (25, 17), (32, 33), (32, 48), (35, 33), (37, 33), (34, 42), (35, 43), (36, 44), (37, 45), (38, 46), (39, 47), (40, 41), (40, 42), (40, 44), (57, 41), (58, 42), (59, 43), (60, 44), (61, 45), (62, 46), (63, 47), (50, 48), (52, 48), (56, 48), (51, 49), (53, 49), (57, 49)]
def r1sG : List Nat := [0, 0, 3, 2, 3, 4, 7, 21, 37, 6, 7, 8, 8, 25, 26, 27, 12, 12, 12, 29, 30, 31, 18, 20, 24, 19, 21, 25, 32, 32, 35, 37, 34, 35, 36, 37, 38, 39, 40, 40, 40, 57, 58, 59, 60, 61, 62, 63, 50, 52, 56, 51, 53, 57]
def r2sG : List Nat := [1, 16, 1, 10, 11, 5, 5, 5, 5, 14, 15, 9, 10, 9, 10, 11, 13, 14, 44, 13, 14, 15, 16, 16, 16, 17, 17, 17, 33, 48, 33, 33, 42, 43, 44, 45, 46, 47, 41, 42, 44, 41, 42, 43, 44, 45, 46, 47, 48, 48, 48, 49, 49, 49]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 124
  | 5 => 168
  | 6 => 241
  | 7 => 317
  | 8 => 99
  | 9 => 11
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc747bbb32187abcd
  | 4, 0 => 0x87161de784d1200b834d5783832141ff800f2f987e9124f47c6af0527c54cfc67bc30e9e795567f77815fa27719fdbea705b52f66f19e188695f723d6921f1d965ffa82364a84d7b639ce85d635646a061ea29615efe82535d538b515c421dc25a7e929c59226bb0579eb06e54a751b453b63e0952dd1b8450dc64124d9f081d44f6e727419bcbc1404989ea3e2652753b999c393a0aaefc391a9a023903b9313490cb942f0d736b2eb809d32a9ea91d29209eaf24974daa23502f1f21fc70201e8e9cca1da9500817d7c1451666f0401543204f14376c2b12e94c6f12e801e71135e1bc109dc1090b32379f0a81d22e0a68b85109ab0885017f47ad0075e363
  | 4, 1 => 0xfe591af5fbb040d7faaa64fcfa6e5c68f9601767f8d531f2f4fe57b9f4c1012df41b2bbcef3d012fee3dedeaec21cf52e8eddee6e676d413e262f4c3e00f4007df862821dcb3b119dbb87807d86ca3e2d6aa857cd4110818d0b5792ad08dbc50cf67f2cdccc11008ccaeb4a7c83328cbc4a6a4acc48f8461c369badebec0c7bdb9f63405b8a86cbdb812273db4f50f0aacfea596ac98cf61ac13ef4eaa0e11b9a7c556e3a312b164a1574c44a09666fba059c01e9f4cc3989b01615c9a4a7a2799647271969c6d34935c175593005745901fa0789013f2178e1886e98d663a828cfbde7b8c00152b8ada4ba889568320
  | 5, 0 => 0x5a20a609592f925e574e5e7b562894f855dcf9ab536f56d24da487ad4c21802a4b50268c4b040c834afbb6a74a6188d84a2a5d0949d8ebe945c8a19c442f7e124271baa1402080bc3f3ee1f03e265275380989493801507637ca7286376777b136e3bfc6367382b23653a43035c022bc31c146e92efa15782e831efe2ad2e4172acbe9972ac877b42a08377c2981af882980dd3c286f13f2286d50842248e81121c526552121adca202215df1f8df4361da57abd1d17d98d1c4ed7fa19e8492219b0c0801862a0c417baf797164ab02213d3c50613bc80a6136fafb111b524a10f933e470f245cda0f0152c908447df40635860605ef37b8053f828103fdbe67
  | 5, 1 => 0xcb2c8e92cb18b556ca8b1426ca08d8b6c94f462ec8f8977fc8e30f33c50ee29fc3bdeabbc1458081b18d43a3aef4a935ad092bd3a7932054a74850bf9f2920799cd5ee649cd51c1896bc43799689ef66953f2b3d934ff8d19319831d927532d091f3b99a90d6e42990b317dc90a97f8b8e34fcd58c9915e38c32bec78acc4db588bd2537884ce8238736858e85cd775485b2db6d858fd4ec854f703280f2e57c7f004de97de2bd397d1cd49a7cbeed487b18d7cc7afbd9597a46b5f5767d1fc27208310c71cae70a7080acfb6e487e066cda1c4f6c6d21e46b8c32d96b385d3d6924693a68785ca166608a6d62d583826010ef555f29d78c5d1804c35c67e3ce
  | 5, 2 => 0xffa51372fec9a429fe4e8647fa77c8d4fa2cec47f968b5a3f8c905c6f78f7955f781ed28f4c96db6f10285eaefe4f53aef34dab3ed552b1ded237e41ed1b0fcde9600366e54c267ae4265cf7e3e6bd4be3d3e6a4e3cd1f0be282e4fce11cd7dedd8e6adadd7dc12adb49ea9eda76e034d9af6331d95ad87bd7d71fefd7cee71cd78a079bd684ad0dd19032ebd06f82a0cfbc22aacf4bb2afcdac7d20ccf787cf
  | 6, 0 => 0x430fdb9342c5b7974208604441f0a6d04069cfdc402a4f08401d19283e348aaf3d82dd9e3d7aa4cb3c5d141b3c2e44c23becd7073b3871543a2c1a463a09b28d3a07987e3852e4c93737efa336c74378344f485532fd48fb31fa2d6a304542f630453dec2de6a4d926e126eb26b4be3a269b021f25c7e21c259d9ae02507488b24e544e8247d2856231ecf12230a36b322e41ca922c3483722891e2321ecf833219965b8202215df1fe10dfc1fdc96f41fbde4c81e1c2d021b2342701aef5afc1ad3b63a1935d4fb182be3b617f93c31173011d0160a484d14d689b21396586d0fdfb6380f0d65870e99da950baeda5b0721def6062aac740450e91101af01bd
  | 6, 1 => 0x8bb7bacd8b2c2fc28b0929418a0becac89c4b50a88637a9b8853dca286ee4ce08665b59d829628ef823b0b188238419d81a22ec2815711097fdd4dc87dbf18c67c6d5c417c6ce0547b421bc779cac48376b233c1764451f973c1d25b715d624a6f9881506f0f5e6c6cbf39686a60772067bf2abd67b8508d66d7f99a66b77c8d6589d9de64a32be16422c879628562b1609d83295c4b95f45bdde3885ab50d4659de6297587e52e357cec00f5760c23356ddae785496dcc654067949531670d251c3593450c97ae150c6b34f50a127bd507e37c6507d60d84fa3b15e4bdad7bc4b9917104b75bf614b48ec0449feb1f549bcc2434887d55d45d6ea3a450a37d3
  | 6, 2 => 0xcb0c13beca8836f4ca1b40b9c99be3d5c91579a3c77b07c6c6bed4d6c0bb7900c0b39d79bf73117bbeca2b74bda461f1bd52f0d1bc59c3f4ba5c9b8cb452dfcdb3ccfb3eb3bc93edb32a4890b2d4ab63af138da5ae0b56ecad937e0fad38286fac54da9fab0b184aaa3f3ddda9ed879aa93a27a4a7fed1d9a7f4759ea779f702a747df23a6774de3a656cb78a590e22da58e7514a5288388a4d2bf34a4a274cea2c3ca50a1318290a03d81269ee96b359dd5b16b9d3befb59c8b775c9c6520689892d772985a59b4976d0def9715a3aa96e1244e92f4f2bf91ac131c8faeed338f8bdd228ed541238dee01018d04a9738cafd9e38caaaa8a8c88f5dc8c6af604
  | 6, 3 => 0xfeb47cbdfbe3fa4cfbc6ed0bfacc8115fabc5a1afa2e0d4ffa1cc2c2f7586071f4b61385f3638b33f038f230efc8b51cef4455d9ed221b79ecdea946eb143ad4e9c1dd80e96011a0e82eae49e6962c33e53aec5ce291c940e1c282eee14ebacddff03489df9c6beaded42cd0de692e42dd507444dd483b71dd035bf0dc9e6e22dc6779cfdbfca872db64790dd8524a0dd81076e3d7bbfe2dd7098740d4c50704d4ba5311d4b06ea5d38af43dd09209abd070eebfce364cb6cddf4c90cd2f9a87cb48c4f7
  | 7, 0 => 0x33bd654d3309ff453257ee28322e923b318e383a3146060b30d59b5730a941482ff270ac2d176da32d0620322c316a892bfb65ea2bb7e6892a77ad5e2a6f748b2a2a950a28f04e512854298526de0b2926bbad5025b7331f2514fcae2430c05a210d82f720b22d571e85d81f1dc7c5df1db942c51da1c6791ca1fc5c1c44150a18a288701896abef17af700e162a8e2c15c91828153315f214ab877813e60df013c54b9e12d437f310b5f49d103477ae102c3edb0f45142b0f250b2c0ed4b88e0e60322b0daeef0b0d5babb30d14f5cd0cf1ef4c0c49b2350b7770420afcab140a5b29360893b1490682030e066ef7a704ee497a02fef4f3002644d40024af72
  | 7, 1 => 0x627d29de617ef17b6058ae2e5f5c61925e8606e95dfc82eb5df7a7385dbac3515cf286dd5cda16885c0895695ae82afe5a86b4fa5a4eb54a5a10311b597f058958d61375569e151f55784b9c53d589f4524aa38551af8c1e5115025850c240594fce462c4fb750c94c7de44c4c19d8654bd0c85a4bce7e6f4b18d1074afc9a304abb17904a838c284a2a363749e27c2d49376d6f491466ee483f0bec482a738d47f6dbed47d9b37e4674a0394608c62545192be2447f5f9c441d36e543611f16433a2c4e40a1669c40437f4a3f8979b43eecfcd43e315be63dc733513d9545a13d6e98473bce309f39c89caa3992544436874aba35c3f9ad35277ccd342da261
  | 7, 2 => 0x9d185a189cdf6a7d9ccaea789c7303149b5bb1f19b53791e9a2ec32299179fc897fd6b5a97851a73977c621796e89d93957001b3954be00e9395287593593a8c919631ea8fadb0348f3d9c358f1133548e9d47588aaa16b88aa1dde589844d35891559d087347efa87105d5586a3d11b864a59eb8569583983ad7e4b838b64088287b4c880d5b09b7f1a8fd67eed37017d6c77067b0dddf37a9be3de7a8b32977941415e78e0003d77b386e277540ede762971fb7603a2dd73c23b39722e81a570827fab6e74eb9b6da812376d96c7aa6d11c6576bbb6dc86b1330b16af02a306830186d665d0e15656b230a64b7656c6342ba0462e6278762adb27b628562b1
  | 7, 3 => 0xcb76dadcca511159c8c9026fc7807e31c6f5e952c6af14d6c4901686c4437fc9c3401241c31db646c24efd74c0e90b75bf93dd4dbf54dca4bf131bf8bebb2dbfbe92d5efbb68a802baa765f1b949f23eb8644295b83cd25bb6db23feb57a2c59b4b27f72b371f52cb341a868b2fb45c9b2fb2ce1b1ca64fbb1bf97c7b0846c9fb0790a9aaf66dbefaeba08ffaea79b2dada61f2ead83b775ad81abe0ac40fbe5aa939139aa28bfdca9f37281a927f774a8aba0e2a86a45dba76b4f4da6774de3a63c8e4da47479b5a44fa03fa36c7594a34f05c0a2b5440aa228926ea1fd1b29a0f982e0a0ba24479ff27cac9f0d48339dfb72369df99cab9df0b3fb9da499f2
  | 7, 4 => 0xffe4faecfea4321afea38244fe17ffddfbcde18afb85e278fa6851c8f65591fbf5b24685f5420971f35752b0f21c2967f1c9ade8f1391daef0e298fef0db6dd8eebc20afee507b99ee2d6990ee0d2566ec16262ceae36aa4ead54e4eeace13c6e8d36004e73bd743e6341ff9e5d3fff0e5ba108ce4e6c288e4a63fcce4944709e3d4ca2de3128638e1309fe6e114b5e5e08bcb3fdf96d62fded34c36ded09e9ddd815649d9d712fdd95feaead85368dcd830625bd7de06fad7db0a89d7867838d76f21ded74112a8d69f634ed5f72ec6d572e152d29d8d76d2074659d1840ceccfbd6209cf5f7ab7cf57e870cf21b9ceccf52781
  | 8, 0 => 0xa304b735a04f7c219fab6f719f574e1a9de9797397aac54296f519d991ffdd0791869cbe911bcb6190dbaaa28fbe19f288ad1ada83a643c3824ebd768128f3f380d5b09b79fc07f678684e62719204c56c96dad268bc0e59684ad96a65962e4f60c081b75e4f53365e471a635a0f56b158871ddb574ecf1554aaa4ce52377d0751529dc45111b3844cae6cf64b550f7142d97f9f3cc117773a2919be36c151b13463105d33513a60323532a730b17a1b30a941482ee9e77226ebfa14267c853925e0085924ba3ed623f30f821c02e4e51ae55435162f48f2147387c8116ab8e3108a262d1044ef600ecd7e060e91879907f0d02406d33f740451cc9a0402104d
  | 8, 1 => 0xfc8f5eb8fabb6945f8037aa5f7278333f71c65bbf601b9b0f28c5bebefdc7d24ebf3dd49ebeba476eace13c6e9a376e3e50d18f3e03fa7b4e010dfbade8d3599de6a2f18d5f72ec6d5994774d50030ebce00b9e2cdc8ba32c634e73dc4cca2acbf942fc8bf488357be769f18b9eea521b7f96484b3bd8432b25ec8e9ab1ee052aa014fa2a7376a35a42a80b8
  | 9, 0 => 0xf61649e1d43a869fc02871deb158ad0fb03b1c5fa423463077cbd1826356820c49134c5c17a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaffffaaaaffff00ffffff00ffff00ff00ff00ff00ff0000ffff0000fffcfcfcfcfcfcccccffff0000ffff0000fc03fc03fc03cc33aaaaaaaaaaaaaaaa
  | 0, 1 => 0x303030303033333fefefefefefeeeee00ff00ff00ff00ff0000ffff0000ffffff000000ff000000000000ff000000fffffcfcfcfffcccccfc00fc00fc00cc00
  | 0, 2 => 0x10100001111aaffaaaaaaffaaaa0000555500005555ff00fc00ff00cc00fffcfffcfffcffcc015501550155115500030003000300335555555555555555
  | 0, 3 => 0xfc00fc00fc00ccfffffcfcffffccccfcfc0000fcfc0000ffaafeaaffaaeeaa0003030300033333ff00ff00ff00ee00fffcfffcfffcccccfcfcfcfcccfccccc
  | 0, 4 => 0x202020202022222ff00ff03ff00ff33fffffefeffffeeeefcfca8a8fcfc88880303020203032222feaafeaafeaaeeaafffefefefffeeeee0303030333033333
  | 0, 5 => 0xffff0101ffff1111fffffc00ffffcc0000ff000000ff00000000ff000000ff000101555501015555fcfcfdfdfcfcdddd0101010101011111fcfffcfffcffccff
  | 0, 6 => 0xffff00fcffff00cc0000030300003333fffefffefffeffeefe00fe00fe00ee000000fefe0000eeeeffffff00ffffff00aaaafefeaaaaeeeeff00fe00ff00ee00
  | 0, 7 => 0xffaaaaaaffaaaaaaababaaaaababaaaafffffeaaffffeeaa000300ff000300ffaafeaafeaafeaaeefefe0000fefe0000fefefefeeefeeeee0000aaaa0000aaaa
  | 0, 8 => 0xfcfcfca8fcfccc88fcff00fffcff00ff00ff03ff00ff33fffffcff00fffcff00fffcfefcfffceeccf0f0f0f0f0f00000cccccccccccccccc0055555500555555
  | 0, 9 => 0xffffffffffffff00000000000000ff00ffffffffffcccccc000303030003030300ff00fc00ff00ccffffffaaffffffaaff00aa00ff00aa00fefeaaaafefeaaaa
  | 0, 10 => 0xf0f0f0f000f00000ffffffff00000000f0f0f0f0f0f0f0f0ffffffffffcceeccfffcfefcfffcfefcffffffffffff00000000fcfc0000cccc0300030003003300
  | 0, 11 => 0xffccccccffcccccc00ff00ff00ff0000ffffffff00ff0000ffffffffffff00ffffffffffffffffccffffffffff000000fff0f0f0fff0f0f00303000003030000
  | 0, 12 => 0xff55aa00ff55aafff0f0f0fff00000fffffffcffffffcc0f0f0f0f0f0f0f0f000000000000fffffff0faf0fff0aa00ff00ff00ff0000ffff00ff00ff000000
  | 0, 13 => 0xffaa0000ffaaf0f0f0f0f0f0fff0fefefefefefe0000ff00aa55ff00aa55ffcceeccffcceecc0303030303030000ffffffffffffeeee00000000000000ff
  | 0, 14 => 0xf0f0f000f0f0f000ff55ff00ff55ffffff0000ffffff00ffff5500ffff55000000000000ff55fff0f0f0f5f0f0f0f50f0f0f0f0f0f0f00fffcccccfffccccc
  | 0, 15 => 0xffffaaffffffaaff00ff00aa00ff00aafffcfcfcfffcfcfcfff0fff0fff00000fff0faf0fff0faf0ffffffff00000f0fccccccddccccccddff00ffffff00ffff
  | 1, 0 => 0xfaffaaaafaffaaaaffffffffff00aa000f0f0f0a0f0f0f0aff005555ff005555ffeeeeeeffeeeeee000f0f0f000f0f0ffffffafafffffafafff0aaa0fff0aaa0
  | 1, 1 => 0xf0f0f0a0f0f0f0a0f0f0f0f0f0f000f0fff00000fff00000ffffffff000f000f0000fff00000fff05500555555005555fffffffff0ff00000033333300333333
  | 1, 2 => 0xff00ffffffff0055ffff0055f0fff0fff0ff0000fffffffffff000000f0f0f0f0f0f0000f0f0f0f0f0f0f0fff0f0f0f0f0f0ffff0000005500000055
  | 1, 3 => 0xffff0000ffff000033113300331133ffffffff00000055000f050f000f050ffffff0f0fffff0f0fff0fff0fff0fff0ff00fa00ff00fa00ffffffff00000505
  | 1, 4 => 0xffffffffffff000fff00f000ff00f000000f000f000f000ffffaaaaafffaaaaa0011111100111111ff00ff55ff00ff550000550000005500f0f0f0f0f0f0f000
  | 1, 5 => 0xf0f0fffff0f0ffff00ff00f000ff00f0f0fff0fff0fff0ffffffffff0000000f0005555500055555000000000000fff0ffff000fffff000f00ffffff00ffffff
  | 1, 6 => 0xf0f0fff0f0f0fff00000000f0000000ff0f0f5f5f0f0f5f5f0f0f0fff0f0f0fffffffffffffff0f0fffffff0fffffff0f0ff0000f0ff0000fffffffffffffff0
  | 1, 7 => 0xffffff00000f0f00000f0f0000050500000505f000ff00f000ff00fffafafafffafafaf0fff0f0f0fff0f0fffffffafffffffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4030030201003
  | 4, 0, 0 => 0x218160d4070214034020503174050e0f0c407020f0d40203160d4050b031540214031041308000c402050312402050e11402100f0d40e030d0c40b03000a4020908004070605034
  | 4, 0, 1 => 0x228001f4020905104020f270d402140300402260300425020524402050f2340213052240221090540200200d4020e0d1f41e051d104021c140340205001b4021a0e0340219050e4
  | 4, 0, 2 => 0x7023003402140e03402050f1540213140040503270c40618002d42f0205034020e0f0d40522030c42e021300402030d1540603002d40705032c40205032b402052a034021305294
  | 4, 0, 3 => 0x702180d41403000c41e141d0043703000d4051d00364023534034000f0d0c40218100d42e0b03004020800114020503334250214034320b000f40503290c42502130540503310c4
  | 4, 0, 4 => 0x222030d40213081043d020503402091400402050f3840203003c40209050e402033b0d402190800425053a0340239180d402030d3840706030d425050b0342505030c4251e051d4
  | 4, 0, 5 => 0x5100f0c4070b030d407030d0c405030c33425023003403100d0c4023f050f40203290d402300e034320b03104023f030d40702130840203270d413050e0c402053e0f4020503234
  | 4, 0, 6 => 0x2130e0d40244031041e1d000d4050f0c3840702430542502050f43202130e40221050340214000f4030d0c3842502030d407050b0f407050f0c4044241004070b03084020503404
  | 4, 0, 7 => 0x320b0e034021c050340203004b4050f270c40209000d44a02490340248030d407020547402460300402130e34418000d0c4020300454
  | 5, 0, 0 => 0x24241160d5050b42411555407025305552020e030d500020522034060203000d50503000c51500024403004021905030050b4241000a50205000f5054f02050e035020503004e5070605424154d0205004c50503000f0c5
  | 5, 0, 1 => 0x32070205035025741160d502050e03295070213050351e021305005000205032944f0503000c55202050e0f5022803000d50503000c2c55604554100500023f0503452020503155520213080050203000d1f552045541005
  | 5, 0, 2 => 0x5205000f0c5070205030855a045541005000214030040007050b034070205030d5251e020503556590441005000705030c45203000d0c50205000f5850002000f0d41e021403005563f0455415020503003651e02050e035
  | 5, 0, 3 => 0x64241002d5070542412c502050b000f50205000f0c5001e051d004020b03080055d0218000d51e050b03005020b03000d55c0205030051e0503000c55b0205030050203000d0c50203000f0d52502050e03500250205034
  | 5, 0, 4 => 0x70262054153202050e0350213050e0354f0203000d500020905004026155410050205600e035065741002d502031d000d50002054803452020522035020518000d5025f42000d50203000d5e50242410d155000213050e4
  | 5, 0, 5 => 0x702050f45202000f0d50602050300502130508005070205031550702054903502050e340350209050300502050e030d500050e030c4020503000a5000702030d402050e03635520205032954f0205000f502050300505
  | 5, 0, 6 => 0x70205030f51e0205000f5522502050350218000d2d502052803005070257410d532050b03005070642410d5320503000c51e0203000d552021403005130503000c5026641000d5650205030050203000d2d556044100645
  | 5, 0, 7 => 0x205000f6a50002050315400021308004070b42410d5320213030056902050e0350742410d0c50205030068500020e030d44f070205035023f42410d5520213050e556025541675000218000d4050308000c50503000d0c5
  | 5, 0, 8 => 0x20560000f5565f0455005520702050f5020503002c5026003080054a07020503500320b03004320203000d55c0203000d5021303000d5026003000d552050e030c50002050e0f4520702030d50205424140502440503005
  | 5, 0, 9 => 0x56026c5541507026b054250205000f0d50005000f0c42e0205030050235050e035020308000d50205000f63502050e3a03502050b0e03502050e030c50003000d0c41e070205035320205000f5021305000f50203000d635
  | 5, 0, 10 => 0x56070455415250702050354a0249424155741000d0c507020503245020514030050205030011502050e6d035
  | 6, 0, 0 => 0x520205554140606024241000d656064100642d6520205410071652070b55410d6520755410d0c65202056e4100656027055000d652020503000f6020555411563656070555416f602054241004e652025941000d602056e4100636001e0205030050002660541005
  | 6, 0, 1 => 0x560702055579656065541162d6520205424115656026b05551565d070255410d656067855410065641000d770c6564a02554176675055541006360056045541005565f0b55000a65607740555416070205554173656025f00640d6560241640d1565607020572416
  | 6, 0, 2 => 0x56810280054165602590541406000002050e034567f0255417e64f520205030065607027b410d656025941000a6527505554100632070205424164f054241000c6004d027d05005027c5541000d6054241000c2c6563207027b4167a025541000d600023f0542415
  | 6, 0, 3 => 0x5a02055541156005207020503556070b55410a65207026b0555656020584554165a020555414064d025f050064602605541006860007050b4241507020542410d600070542410c55602835f05646524241000d0c65602590541156560241000d82652070241640d6
  | 6, 0, 4 => 0x5c025541005e6020b4241000d6564a026b4955689025541000d656020500648865c02054241006024241000d0c6024100640d636563f55410d0c6524a0249554160032020503005000213050300556028755410d6860205554115656070205418560002056003005
  | 6, 0, 5 => 0x52050b5541156024241000d5e656070555418b6560b5541000a60002050308005520b5541000a65a5541000d0c656320455410065d025741000d600020503000d5560255418a0d600000503000c4521e0205030060002050300635565941000d0c65207060555416
  | 6, 0, 6 => 0x560702536b05656024955419065607028f410d656590b41000a6564a026b05556864a0249554164f024241000d6563f0b55410a656023f41640d602055741000d68607026b0555652028e41000d656077b8d0541656055541400c652025541160d68c07020555416
  | 6, 0, 7 => 0x5602054164406070205424115607020549424165d5541000d0c6005202050e035520205416415652024100930d6560741640d0c6560204554100602054241000a6520205924100600070242410d55a0b5541000a656027b05411565a024100640d6029141000d636
  | 6, 0, 8 => 0x32050b4241006564a4955410c632054241000c6560796055541656078d55410d65607025f550d6024241000d2d64d027d055500602955541000d656076b05550c65407026b0555656070655412d6060205424100694025541000d656045541000a652029141000d6
  | 6, 0, 9 => 0x52065541002d65607027b0541652070555412c656070205419c65607027b6b056569b8d41000d65607029a99416054241000d0c6025741000d2d6524100640d0c65207027b054169807020555416523202050300600000203000d45202130503006025541000d976
  | 6, 0, 10 => 0x25741000d5565541160d0c652020503080065607026b05646564a027b494165d024100640d6560255410d40652025f55000d65202a041000d652020503000d6520255410d15600520503000c500000205000f400565541009f556070205559e69d07020555416
  | 6, 0, 11 => 0x8607027b0541602054241006865602a455410d65602058f4115656025f0555a36563207026b5564f070205424165602a25541a16070255410d63656025f05004c60002050b0300500020503000c500020503000f5564a0249416465d025541160d686070555410c6
  | 6, 0, 12 => 0x568d5541000a65605045541006860702054164656025f55000a656024116640d602604241000d652070242410d6a7020555410065607026b550d600025f054200500020542411555602a64100a5656040b55410068c055541000c6560b4100640a656020555418a6
  | 6, 0, 13 => 0x4241000d0c556320b5541406024241000d636568d05554115656325541009f6004f02050300556025f055515602054241002c652070655410d64a0702054241656025f055540600320b424100532024241000d65c024241000d6000205031d00556554100a80a6
  | 6, 0, 14 => 0xac0205554100600520205000f55d065541002d6567405554115686070255410d6565f55000d0c6564a02498f4165a070255410d65602055541ab6000007020503400520203000d50205554100aa656077b05410c656070259410d656320b55411565607a90555416
  | 6, 0, 15 => 0x52023f55410d6
  | 7, 0, 0 => 0x94029a05554100756024100640d0c70056025941000d6564a02055541157564a02054955417564a070249554175605ad5541000c756023f0555414070056078d0555416523202054100647565541000d0c2c7005607025f055560056023f55410d6860702054955417005632025941006009402055541006
  | 7, 0, 1 => 0x569b8d054100656079a8d05554175202055541006874f02056055410075202054100640d7005a025541000d60052054100640c64f52070205554175606025541002d75607020555412c7000000020503004005632070b554165632070255410d75607027b055541756025541000dae756020b4100640d7
  | 7, 0, 2 => 0x5c52025541000d756029a5541000a75602055541160d7569b9a8d05410075606055541000c74f02055541006375607054955410c75202605541000d70056020555414060052025f055500656af5541000d0c756050b5541000a700520205554115656028d5541000d756055541000c0a700560755410d0c6
  | 7, 0, 3 => 0x52025541000d6375606029a55410075d025541000d2d756029a05554115756055541000c8b75678055541002c7560702ad55410d75632025541000d756070255410d7e75202055541002c7b05202055541007569b070255410d7524a07020555417565541000d2d0c70052320b55410065232025541000d7
  | 7, 0, 4 => 0x5681070555410c75602054100640a70056070241640d60056323f0b5541656329a0b5541007005602595f0500656329a5541000c7005602a405554165602b15541000d75607027b05494174f5202054241007560702055541a5700525541000d0c60056025f3f0555656029a5f0555007000702055541636
  | 7, 0, 5 => 0x5606020541006470002056042410060205554100634e756027d5f0555007560702054164157560702054941647005207020542416005607026b05556005632590b41006569b02054100a57529b025541000d7005a025f0555006569b07029a0541756b2025541000d7563202ad5541007005d025541000d6
  | 7, 0, 6 => 0x5202055541004e75632050b41006475632054100640c7520205554100a57567f0702055541700564a0249554165207029a0555417003202054241006005a320b554100656024100640d2d7560205ad4100a575607060255410d75602a49a0555417b352025541000d75202ad5541000d7569a5541000d0c7
  | 7, 0, 7 => 0x56025541000d0a75632025f0555007005607025905416529b029a0541007563202055541157560205b455410070002054241000d65632070249554175607020555419070000054241000c556025541160d2d7004f026055410060052024100640d65602785541000d700020542410063656070555410c2c7
  | 7, 0, 8 => 0x56a9020555410075602a205554115700860702055541600565f0555000c60056025541160d656020555410d15756070255410d1575607024955410d7005a070205554165206025541000d756328d05554100756554100a80d0c7000052020503005029a0555410063756054100640d0c700560b5541000a6
  | 7, 0, 9 => 0x56070255410d0c700560259054100656b2320b55410075602785541000a75232070205554174f52055541000c7005202590541006569b0205554115756b28d055541007564a070555410c78c0205554100a5756325541000d0c75602595541000d70056785541002c652055541000c2c70052023f0555416
  | 7, 0, 10 => 0x56025f0500646005602593f0541632020555410063756029a590541007005602054164156005207050b554165207020555410d70052070555410c65681070255410d7008c0205554100600560270055500656029a3f055541756029a5541002c7560205554100b675607020b55410d7560205b55541157
  | 7, 0, 11 => 0x56320b5541000a7564a0702054164752025541000d0c702055541000d6370056320b41006465632024100640d700027c055541006007a0205554100656ad5541000d0c7005a023f055541656b2070205554175a029a0555410078c029a0555410075602709a0555007560702a20555417569b5541000d0c7
  | 7, 0, 12 => 0x5632025f5500656b80702055541756070205ad554175607020555417e75232020542410070000024241000d5560205b75541007568107029a0541756785541000d0c75605554100a50c7005a025905410064f52020541006475602054100642c756079a0555410c752020b5541000d75c5202055541007
  | 7, 0, 13 => 0x560255410d1560052054241000c65602b95541000d75607020555417670056020541008260052070205416460056065541002d6569b9a0541000c7005632554100a860056328d5541006560702800555417565541000d0c0a756070205b555417029a7c05554100700564100640d0c6005607027b05416
  | 7, 0, 14 => 0x520205ad554100756320259054100756070205995541756020549554115756329a8d5541007529a055541000c7005d020555410065607020555410a7560555bb41000c70056025f55000d656065541000d0c75632023f05554175602ba3f055541752025541000d5e752b2020555410075202054241000d7
  | 7, 0, 15 => 0x563207050b554175632070555410c756020b5541000a70056590541000c6560205554115a1756025541000dbd756070255410d2d70002050b42410065a32020555410070002054241000c6560702055541bc74f52025541000d756070602055541700020541006463600563f0555410c6564a070255410d7
  | 7, 1, 0 => 0x564a0702058f4175602af5541000d756070555410d0c75681020555411575606024100640d7563207029a554175602055541000a7004d025f0555006000205554100be65602050b5541157005602835f055565202055541000a70052070255410d6005a055541000c65602050b5541407569a5541000c2c7
  | 7, 1, 1 => 0x56329b029a4100756054100640c2c75232055541000c75607029a55410d70056023f054164600025541000d6360056027d5f0500600560205554116656029a054100bd752025541000d2d7567f070255410d75607026b0549557520602055541007563202554100a57520702055541157520702054955417
  | 7, 1, 2 => 0x2059141006365232029a55410074f520205a04100700560702058f4165632070205416470056029aa6410060056325f0b55006560702055541a175602055541008b7560b5541000d0c75632055541000c75605b75541000c7004f020542410065606055541000a70056020555008865232050b5541007
  | 7, 1, 3 => 0x520205914100656b2055541000c75d02055541000d752029a5541000d70052020541009365607020541640d70056070541640c65281070205554170000070205424150052024241000d6005a02054100646569b029a41000d752055541000d0c7
  | 8, 0, 0 => 0x56029a050b554100856029a055541000c800005602055541156005602054100640d7000056054100640c600000002054241005005678055541000c7005202050b5541007563202055541000a8005202055541000c70056320205410064756b29b02055541008569b02055541000d800569b055541000c70056029a5541000d700560205a65541007
  | 8, 0, 1 => 0x5602ad5541000d7563202055541000c800569b025541000d700560205af5541007000052070205554160000565541000d0c600560205554100bd7005a02050b5541007004f5202055541007005602055541002c700564a07020555417000056320b5541006005632025541000d700560259050b41007000056025f05550060056023f050b55417
  | 8, 0, 2 => 0x56025905410060056055541000c2c7000056023f05554160052029a055541007005606025541000d70000520205424100656029a05554100a5800569b029a0541007000056024100640d60056050b5541000c75602055541000d0c800560205554100a57005602055541002d7005607029a055541700000205554100636563202050b5541008
  | 8, 0, 3 => 0x56025541000d0c75602055541000d2d800569b0702055541756029a8d0555410080052320205554100700520205605541007005632020b5541007005605af5541000c700560205554100a870056028d055541007005607020555410d7000056070555410c600005a0205554100600563207020555417005602050b4100647005602054100640c7
  | 8, 0, 4 => 0x56025f050b55007000052020541006460056027805554100756b2029a05554100800560205ad554100756029a055541000d800b3520205554100700569a055541000c700529b020555410070056b202055541007000056070205416465632029a055541008005202055541000d7000052055541000c6005202055541006370056020b5541000d7
  | 8, 0, 5 => 0x560702050b55417005632029a5541007005607020555410c756b23202055541008000052025541000d6005632050b5541007563202055541000d8005632055541000c7005602590555410070056025541000d2d75602055541000c2c8005606020555410070056070205554115700560702054955417005602055541000a7000056070255410d6
  | 8, 0, 6 => 0x56810702055541756329b020555410080056055541000d0c7
  | 9, 0, 0 => 0x56025541000d6005602054100646569b020555410075602055541000d70056055541000c656320205554100756029a0555410070052020555410060056070205554165602050b55410075602055541000c7
  | 10, 0, 0 => 0x5602055541006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8ab3fe39753ffe3ffff8e7ff93ff0024ffe0024fe3ff938e77f6ff0ff1be31f73ffe000ff8e08003f000c0e3008f8aa2ace28a5d4
  | 0, 1 => 0x900f00e41ce08fbfe3fcef8e7dc6c00ffdb001ffc001fff0071f7f93f80024e380000003ff000077ffff8ff3fe39f700fc000038c000
  | 0, 2 => 0x700c01c608fbaa2acee8a5d4000754c01c68ae4fe000938e000ffffff3fffff70701d531c71a2b000000c000008c755d531d75a2b
  | 0, 3 => 0x6c00ff1b001f73ffe3fcff8e7dc6ff0001be30203cfe2acf38e5d4000700c01c608e4ffc00938e000ffffff3fe39f71bfc3fc6f0c7dc
  | 0, 4 => 0x800800200080024ffc0393ff823fff8ff3fe39f71bfc2ac6f8c5d4900800240080038fe2ace38e5d4fff8ff3fe39f72403c0390f3823
  | 0, 5 => 0xffff00ffffe28fffe000ff8e0806c00001b000200001c000071800100754c41c68adbfdfff6ffdfff100700c41c608dbfc3ff6f8c7ff
  | 0, 6 => 0xfff8ff3fe39f70001c030071823ffffff3fffff720fe000838e0000000ff00001d73fffc00ffff880e2a8ff38a29f724fe000938e000
  | 0, 7 => 0xf3f8ab3ce39753caa2acf28a5d4fff8ab3fe397500003ff000077feea8ff3ba29f73bfe000ef8e080eff8ff3be39f700002ac0000554
  | 0, 8 => 0x6ff0ab1be31751bfc3ff6f8c7ff6c07ffdb1c7ffffffc00ffff880fff8ff3fe39f712f03c84b801802730cd09c31970301d530c71a2b
  | 0, 9 => 0xffffffffffe6000000000071800ffffffede39d70001c0300018036c00ff1b001f73fffeacffffdd493f80024e38003bfe2acef8e5d4
  | 0, 10 => 0x4bc0f212000603ffffff00001004bc0f212fc1f83ffffffb78e75cfff8ff3fff9ff3ffffffff8e1800000ff00001d72403c009073800
  | 0, 11 => 0xb7f8cd2de39971b003ff6c00180ffffffdb000603ffffffff8e7ffffffffffffff73ffffff938e100dbf8f236ff9f824020009002000
  | 0, 12 => 0x6c07ab1b1c77536fe3c8db8e180ffffff3fffff72d0fc37b40f81f000000001c79ff6fe3c8db8e18093ff0024e399fe4ffc00938e000
  | 0, 13 => 0x7ab001c75512f03c84bf1fe0eff8ff3be386024fe153938e22bb7f8cd2de39972403c039002000ffffffffe39f70000000000067f
  | 0, 14 => 0x4800f2121c1f81b01fff6c71ffffff8003fffe203fffc00ffff8800000001b1c7bfd2f03db4bf07ebb43f0ded03e003ffe334ff8e6dc
  | 0, 15 => 0xfff8ffffe39ffdb002ac6c005d4fff8ff3fff9ff36fffc8db8e180dbf8f236ff9f83ffffff000191f2730ddc9c319fe4fffff93fff7f
  | 1, 0 => 0xefe8ab3be29753ffffff938e100b43f092d03e0524ffd5393ffa2bf7f8ef3de39f70901c37240181ffff8fb3fff9fd36fe288db8e5c0
  | 1, 1 => 0x4bc0a212fc17012f03c84b807e0dbf80036e38203ffffff240011f0007f2001c7d80455d531175a2bffffffdbe00601201ccb48719a3
  | 1, 2 => 0x24fff9ffffe153ff8e2ab6fc0ffdbe00603ffffffdb8e180b43f0ded0380012f03c84bf07ff4bc0f212fc7ffc000153000022b
  | 1, 3 => 0x6c07001b1c6201201ccb48719a3ffffffc0000cac901c37240181ffff8f23fff9f836fffc8dbfffe093f80024ff8003ffffff000190b
  | 1, 4 => 0xffffffffe3867e4fe00093fe00024000dc900007fefe2acfb8e5d4080710c21c608e4ffd5393ffa2b000700001c60012f03c84bf0180
  | 1, 5 => 0x4bc7ffd2fc7ffdb003c86c007e06fc0ffdbfc1fffffffff000011f040754c11c68ac0000000071e60fff80dffe3827db01fff6c71fff
  | 1, 6 => 0x4bc7f212fc7f80000037000001f4bc7f6d2fc7fad2f03ff4bf07ffffffffffff9f83ffffc8fffffe06fc0001be00203fffffffffffe0
  | 1, 7 => 0x6c71eff00070dc000607c001c13000180b03c70000fc6003efe3ecfbfe7f46fc0f21bfc1f83ffffecffffff4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfea9abffa6b7dff0000ffc001e703fffc00fff86000000d00001e503f6fc00db5863f00002fc00002fff6ffffdb5fff8aa6ade29adf5
  | 0, 1 => 0xfc0903ff24a79f8ffffde3ffffdfc0003ff00079c0ffffd03ffffd0000000000000000000d00001e503f6fc00db58600fdbf0036d618
  | 0, 2 => 0x3faa6affe9adf7015654005948200fdbf0036d61803fffc00fff8607000021c00002fc0003ff00079c7559521d6520a
  | 0, 3 => 0x3ffdbf2ff6d61a000000000000038ffffde3ffffdfc0903ff24a79c0ffff003ffe1803fffc00db58600fdbf0036d618
  | 0, 4 => 0xe009037824a7940ffffd03ffffdfffffffffffffc0a82a00208410fc0903ff24a79f8ffffde3ffffde3ffff78fffff7f0240ffc929e7
  | 0, 5 => 0xfc0000bf00000bffdbf2ff6d61afc0000bf0000080ffff003ffe181d5654875948280fdbf0036d6181c00008700000bffdbffff6d7ff
  | 0, 6 => 0xfc0000bf00000800240d00929e5e3ffff78fffff40ffff003ffe1803ffff40fffff7fffff2ffffe1ae3ffff78fffff40ffff003ffe18
  | 0, 7 => 0xe2a9ab78a6b7d7faa6affe9adf7fffffffffffffff0000ffc001e7e2a9ab78a6b7d7800000e000000e3ffff78fffff40aa6ad029adf5
  | 0, 8 => 0x3f6fc00db5863f0000ffc001e7fc0903ff24a79c0ffff003ffe1803fffc00fff8600f13c000400000332cc00cb58607559521d6520a
  | 0, 9 => 0xfffffffffff86800000003bfe18ffffffc0db5863f0240ffc02807fc0000bf00000bfffffffffffff02a9a800a6b0438aa6ade29adf5
  | 0, 10 => 0x3c4f000100003ffffff004000003c4f000fc1f83ffffff03ffe1803fffc00ffffe3fffffffc4000203f6fc00db58600024000092800
  | 0, 11 => 0x332cc00cb5863f0000ffc00002ffffffff10000bfffffffc401e7fffffffffff86bffffff004000003c4f000fc1f83f00002fc00002
  | 0, 12 => 0xfd5657ff594fbc0f13c00040000fffffcbffff86bf0ec3ffc0f81f00000000effff40fb7e002dac1003fffc001007940ffff00040000
  | 0, 13 => 0x3ffff40fffff40f13c003ffff8e3ffff781000000aa6a0029ac1003bbec00eff863f0240ffc00002fffffffffffffc00000000001e5
  | 0, 14 => 0x3c4f000fc1f83f5595ffd653effc0000bfeff86bf55952fd6520a0000003f494fbc0f13c003f07e0fc3b0fff03e0680ccb30032d618
  | 0, 15 => 0xfea9abffa6b7dff0000ffc001e703f6fc00ff5fe00ffff0004000003edf800febfc3ffffff004f81d0332cc00cb58600ffffd03ffffd
  | 1, 0 => 0xfea9abffa6b7dfffffff02dac10fc3b0fff03e07c0559500165208e3bbef78effff7f0ec3ffc0f81fffedfbfffebfdc0aa6a0029adf0
  | 1, 1 => 0x3c4f000fc1f800f13c000401e000000000000003fffffffc4000703fffc00ffffe00559500165208ffffffff10000bf334cffcd29e7
  | 1, 2 => 0xeffff7f00002fc00002ffc4f3ff10000bffffff0040000fc3b0fff0000080f13c003f07e503c4f000fffff40000000000000
  | 1, 3 => 0xfffffcbffff86bf1104ffc401e7ffffffc0100003f0481ffc0500fffc4f0bffc1f880ffff003ffff803edf800feb843ffffff0045008
  | 1, 4 => 0xffffffff10001c0f13c003f0600fc0003ff00001f8aa6ade29adf51c4410871000080ffff003ffe18015654005948200f13c003f0600
  | 1, 5 => 0x3ffff40fffff7f00002fc001e2ffc4f3fffc1f9fffffff00400051d56548759482800000003bfff8fc0003ff00001ffffffffffffff
  | 1, 6 => 0x3fffc00ffffe000000d000000503d6f400fd5fa00f13cd03f07e5fffffffffc1f8bfffff2ffffffafc0000bf00000bffffffffffffa
  | 1, 7 => 0xffbffff003b0f4003e074004810000500803fffc00fff8638fb7ede3faff5ffc4f0bffc1f8bfffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 191 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 191 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 191 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 191 then wireAt i else 0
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
  | 4 => 60
  | 5 => 304
  | 6 => 1303
  | 7 => 2017
  | 8 => 528
  | 9 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8b6fe96f1382234f1374fe8f10d0f2cf038f230ec2ab088e6af1f88cda8e48fc0f346f9b75a1d82b3c38ed2b384e9e5b1eba067af232a37ad9f61afac57f80daa3957a8a93a27a4a2320ebb9d3befb59af15dd4942db0fb9391bcfa9390eaae8db47e198d1958e27c5ef4b174b431a573076c866cda1c4f67f91c086638c1cc585ff2375760c23356dc29af5536c5c351b9370d4f24b0b54c5d19e24a36b7dc478b0d00442f7e123ca50b1238c2d28938371fa7380989493737efa3355ff73e33fb47a1335f53a02ddc2f612337be3521480fae1d2948b11b0d253c11c382ec11b524a108bfb62801e8f03400fc8fa8
  | 5, 0 => 0x371997e1367b55d9355f329b3460d6263419da5933efa2f432a85b8b3133778b2d4002552c81485d2c2271a52b09fa852a63e5562974c6ca296d252929588c3829029669281db835279d9ced2764b74d2747002626de2a1d248d35662479eba223493bb822a29d0622a2358421b2d24b200a9b76200538c52001d4e71f46a6961ec061671e4b8fec1d9efbc41bff75ae1b3f5bcb1b38cb401aee53261a525f251a35c1d319cbe7451838e73c173cd741162f48f21320b1cd12a909af11fae84a11cfbf9210b5f49d10ac3f610f0914960e430b060d2e69e707399a2907209a800664247e065054390574f90a03e599400320692802df66d20186817f00e03f6a
  | 5, 1 => 0x6d72705d6bb216216a5397cb69f5c2d866d660e864873436641f870163d44dbb63bb539263a925036342ba04624affcc5f003b8b5cda16885c624fa45b7d0aa45ad462f65ab01a185a5741215912ff9a58f9e5bd58cbb26c587e52e357d615cc57aaed145784da4457570cf757328b6255ce60f4553b498f52f1eb4152f09e2f52db8876521a0fe051fbcda75113d0f84f6887fe4e1f97f34d14c7ab4d0461554b01df18499549204972ab6a4859cf53478b0d0046f1d267460a728445ec304b45869a2e4473a953438f852542a9703d3fe04c603eba82dd3e3c26de3e1abfad3d82dd9e3d74737b3d31af7a3c26b044394c07eb38ac4292377f0c52377341fc
  | 5, 2 => 0x9ed5133f9ea6dfee9e4d29079dcf71299d275f849bd8deef9b8f0fae9b41aa5c9aac1f8f9a17d26798f81e3497fb5f379626fb1695c23fca94e26932938bdae692df8ed79292ad379272fa19926611639214a0438fc8dce28f4588388edab7568dc146cb8bb505698b3c63df8a964eb08a169a5c8970852d888eaab0877da1e0871f7e2f8495b05f84307a06842fa7ba8335eadc80ff95f680a86ecf7eaf370c7e2307157dfbd7167cc0814b7c1717987b4e2c3b7aeab609792d4c5b774f2ba87677804375bed7ff7522a12974ee600672c0cecc728c40ac7285139371fd9f2770d327406f4ff44c6ee9050a6e486a836ddb9c206dcc21326db9acbc6d8bf481
  | 5, 3 => 0xd4f47754d461b8b3d2ef786dd2a3dc74d0889c7dcff1c7decfeae905cece8e61ce3b3c40cda22b0dccc4e21bcb2f7779caecbf23c8d02d0fc861286dc7dc57ffc741ffb2c6d33017c68d27afc650f0d2c48a648ec45acc0cc2ac8cb1c0c75bcac021cff4beca2b74be21c112bda461f1bd52f0d1bcd371d7bc216bb5bc209969bb992d9cbaccb443b8ad5fd9b764f4bcb6ae54c2b6843260b4239805b3c38ed2b3672203b30df1d0b21223b6b20c33cfb1601d94af6f1befadceacbeab413cb2aad34b2eaaa517ddaa5e7865aa1ba3afa9507da5a869bf12a84ca3afa7fed1d9a63cdbdea631bb24a517125ba512b2cca4a48c63a2c1c364a2b5440aa0326ea3
  | 5, 4 => 0xffacc3affe166824fdf061c4fd236b51fba2d65dfade88e9facf32d3faa51cbaf9d7dae8f921b630f7e76151f79945f9f656844ff5b8581af5b24685f4e3c551f1a3e269f0b09164eeeaed8aec2873ddebbd8062eb584a09eaf23fdde708cbeae43f0b9ee3d4ebd7e3685436e2bb8375e2428ab3e1c282eee131ff50e04926dfdfc487a3dfade306dea3dd53de9ebe20dd9d9e26dcd1c8acdbf767eedb0d6ee4da29bde4da00e08cd98a5c6dd9129883d836e11cd670b12fd5e862ffd5949287
  | 6, 0 => 0xc9149740c0f32f20b92d3d90b6f424a0b5100110b48fa2c0b0f9f020aee4d5f0a71c2720a5b293609faaaf109cb0fb20899f04a088dd89708769b4a0858bb270807682c08005c6e07f0656207bc64bb075b87c7073eb8ba06ae50da067c72c2066ef7a70660f18e065993bf061f50a805ffaa3a05e32b3405a105b8058a3bbf0558271f05528738053e27920526180404f0cc0104d8faf804d5d2450494aa3f048c2dd6047f94420453f6b7044445e904215c7903edc93e03dd1dd003c1d79e039d1a1d037b3dca0378a1d00369b619033c082d0305e20a02bf8d20029cbfa6029a5833022f524901965d5600c2068600352aea003181f6002644d4001e710f
  | 6, 1 => 0x17743c9f1760887916a3ce96162f48f2162593b61618a86e15eae97115b999241592a69715859c53153dc90f153a047214d2f7b2148268eb147c952b1443069b143026b813ba7a1213ac738b1354b7871346873c13460561131fbddc131b91fa12f30b5812a7be3c1268bbb3125f7051124f18271220e4d6121323f51206501911fd060a11b5e5691156f0db1139a6ce1123024910fbdbdc10f71cc210e6c62310d73c8710ae414110402b75103477ae103127580fe9bc3c0fdf25500fceed0d0fa7064f0efe446d0eb7c9b30dee94e40dc446b10d7fc3420d776fd10d5babb30d29f1770d1b1c5f0d0e62e50d04c7c10ccca2390cb2ee7e0cb26e430c99eed5
  | 6, 2 => 0x245bed39240b158b240a6eee23f30f8223d9357523b90a9a234649192321d5cb22955e6e2272e824221439b521a08b0821855bd420b22d57205713b7203e25622033bb241fde28751fcc66da1fc8e9c71fb260881f453b9a1f433bd71f4310e51ee197e31e972c671e6f0dad1e2327cd1e0e08631e06cafd1dec815f1ddce01b1db459791db1b7631d7f3ddd1d54efaa1d1900f81d116eb11d0b79381ccc05041cb88b5f1c9ac1861c33ab4c1c313c391c1daee81c1b62b21bcbd0201b8b881a1b804eff1ae554351aca7597197f575b197535d219485b0c18bb57c5189a0622188cb7b418556df5182eda821822ce881820da2f180297f617cd58951778b042
  | 6, 3 => 0x2f5c97d92f5b86842f5143bf2f48646c2f2b33892f1607bd2efc60542eee3c9f2eee1b1f2eea26272ed1e08d2eab36602e4551802dcfad742d81ca2e2cfd7e092cf6b3672cebc0bd2ceb62442cdf3bd02cbfcfa62c7ecd862c7b4de92c7877c42c6ef2492bf6c03c2bedc5d12bd7b4862bc5f73a2bbe06022bb9724d2b7dae0a2b6dc3732afae54e2af9c4672abf04d12a584e982a4d5f2b2a2859aa2a17b7aa2a0689bb29bd53ce2947e5bc28702049281b89d927db6d7c27db37c227bf837b279d9ced2779d98027470026273698d526f46bfa26ef35a026ebfa1426b195872617b9a4258bc3b82583efcb250705da24f31bb524c14856248ff59e246acbab
  | 6, 4 => 0x3c75a6f03c58ba853c13de5e3c02d27a3be6efd13a971b073a6b28913a02204639f5963839e8a6d939e3a9b439932eae395fcff3394facf738dd968738bde031385efbdf3845022a3804697637f78f2937f46bb037e3eb4437e1244137d52001375b78e4374712233704343636942ed73689648e362296fc360650553566ee453556be9b35224a7e34fb811e34f55d8434f5068f34d837263485761933c83b9233c3461c33b3804d339947ef33625a7233452db2331c05393315e32432b956aa32910a33327a3cb2323c90ef322895b23204226431f3a76631acfe82319bc5fa316ef668312ae5be30cc0c7930bd2de230b17a1b2fdd39ab2fa9da702f8a2cf0
  | 6, 5 => 0x498767cb4976cec849134c5c48b8f7e8489abaa24859b7784850bd92483db761482c4a444821d8094805c20347f6dbed47dd3f7f476468c2474a89bc46e3089846d1126a46cf7d0846a65b19469b62fb468fc882466d2683461e3a8c461746d645f7fc1c453eb60d453e2f9d44f8125b44d35e404488ff4d4395927c43941402436bccc643611f164313d192431260db42fb8fb242edc7d042d97f9f42d5d6ab42af316c4278af204258771c4215edb141bd0f30413b2df841391926412e833f4121ec474113be714110d8f140bd20854077cad43faeb0663f8979b43ef6c6c73ef2a3ef3e9ed7303e46c6323e2596e73d47c54c3d20a81c3d0aff9c3cc11777
  | 6, 6 => 0x56fdd78556d0c9d156cedb865606837055f267b65597600d5586a070554c528754efccbd54c3758b54aaa4ce543bc72453ed4b1f531faf1b52eda6df52a7cfbb528e1c00528e16a15256e16a522dd7e851f6e22b51af8c1e51810380514769e6512cc38350eacc8450d4a125509deae4507b336d4ff5d5834fdadd2d4fd7934a4fce462c4fc5617a4f5d93504f5b1dab4f0e9d754f04f9a14e5befaf4dfae43b4de986504ddfcb154ddf301e4dde35b34dbcba144d9e812d4d59714c4d19c53d4d0461554ce0faea4ccb392e4cb3b4db4c78b79f4c74b1734c02f4b54b3e44ff4b3603154b23a8fe4affee834ac5524f4a9c7aae4a2f243949ecfda8499be578
  | 6, 7 => 0x64dbdd8e64adaa3d64985ead64974ef5647259e9646502296464105b63cd937b6382a4676356820c62ec9c3362650db9622b1c9561f8dc6a60d881d560c081b760654a1e6058ae2e605515fa604db74b60181eda5f37854a5f23888e5f0f1eb25ec2039d5eb54cc45ea645c55e6c44c55e4506c15e0a08045dfc07b15df7a7385dedfdef5dddc5785dc112775d5707425d4f6a215d4dbcbc5cdc012e5cd0614c5c9fe4155c6d9fdd5c3738bd5bf62e6c5be933915bd20cc75b94c6a65b1531f45afd5ee95ad32f375a82d0d25a5c0a245a1ee1715a16449859d2f71959bdba5c59bccd68596cb9b058b75d3c58844ecf5814af77575c13bf575093c957028944
  | 6, 8 => 0x720065d971de9a5e71a124bc716e0b75716c1028716b9cd571192f7d70f2dfb5701d61636fe254526fc9d6206ef072946ec709386e11d45e6dd94f3a6d9ab0fd6d11c6576c91b61f6c4fb53d6bf006a06b99184a6b72c9066b6c15ec6b6166396b18e9cc6b1599416b01ca796ae2335c6acee7486ac4ea206a75b2bd6a63d8306a5676746a30db9e6a28f66169fd9b4b69904ec969402c0469032cde68f77c9b68be538b68bc0e596830186d67fe612867ef3c8467e16b2f6794fcbc675cfaed6713a7fe66ea28f066d9479966935ae86679ad1d665c0eb16659363c6657e15c6651ba02664307dc663938f265a7945c65972c6965249429650e41c3650ae3d7
  | 6, 9 => 0x7db04d837d9b33597d65e5fe7d5924917d5635107cb51f117c6ec7437c6c15fd7c2cfebf7c1e145f7c1550137bfe397a7bc9b3797b4e43267b3669a37afe3dbf7adeaf847ad86ff77a9be3de7a6e13b27a67b45b7a2a625479d57f6679b1c0b5798ac47c789e74fc789a9d5b787f48a678684e627831339f7817be7177940df27776f37c7767fb787744841076d637f0769e02b4764c7b9575c66ebf75c4d95d759b05eb758524d77505610c74daba2274d78dd674c96a2174c948a174c74a8074b42c1e747c87ff746e96a0742c97c47409c47873c1bed873590f50733e973372afe014729713d5728f9bea727cabd57279ae267259fb08722e81a572043372
  | 6, 10 => 0x8af16e2b8ad33fdd8aaa16b88a4bb1638a168ecc89ff59e989bd2e7189abbd6f897c92318973e3778970bffe8966bf1389551f3988d807f488ad1ada8833a49e87f91fef87c58f7286da308b869eca388621c32485bf8be08588a8f285773f2d84dc297c84bb1feb84a8bb58846aad528440d0fb8440133784288b618421f3b483b35b0c838920b0834332b582fbd59e82e62d1e82c16ddd8267cea0825888ff82435b5281e728a281c229d781b7e78681afa752819f2b1481906bed80d6909880d5b09b80640a5e802c732b800af42a7fcbe1977fa7b90f7f757a3f7f5540ab7efd0f3a7eeac84c7eea6f4e7ee9bf2a7ed299777e2db6b47dc4f6d37dbd249c
  | 6, 11 => 0x97f3f08a97f31ca997df65b89796fd3a97959a1a97942172965e2191965afca095fadab595f8922d95b0622e9521e5349512f02c94c2e80d94b6ee329477cebf945ae72e94168c1693e182df93ba5da092f9ae4292a3305091de2237919d2cb5913f87ad912e59be911aa55790fdcab4906c12c8905b97e59014c66e900fa3058ff938c18fbe19f28f9b9d238f0158458effd4f58ee9d9828edd9fba8ed6d9d08e5b7de18e42b25b8e1340d18dfd058b8df9bec08defc5e38dec435c8ddfe1e78dd50ed38dcd749b8d42fff58d291cc18d214ddb8cbfe1858cb393bb8c1aebb88be983a38bd6b6128bacc8bd8b9cd3708b635ff88b5c652d8b4ecbe28b1b4a5e
  | 6, 12 => 0xa49d311fa459c47ca4203443a41997e2a411dc8fa3eef31fa3c67d5ca3bb5fe4a3099ed3a2a0b3d9a26282a9a1ef788aa192f894a1523344a1086403a0ef89dfa0c68b8ea0bafeb1a0ae5cb9a08cfb13a06e3183a0679afea065672ca017d749a002c1909ffcbbc19f98e7de9f944f6f9f9126bc9f6cd22d9f69125f9ee70fa99ed7da379ed2559b9ec59c769e7bc69a9e7172899dcc56609d87cc6d9d24fef49cd35f659ca9fbcd9c940ca49c422da39bd07f189bcd95389b97bd1d9b28d54d9b2780099ad0e3389a2ec3229a2b9a6f9a0f17479a01e19c99beb8c8998d9f9899428cac99052f3b98fe3e2d98e9de8998a5383e9888ec47983d126998320eec
  | 6, 13 => 0xb03f05b2b03ee8f2afc33894af9ce690af94f804af36e919af31a931af0da7baaedae603aed98344aed4798cae4a4496ae12346fae11317aae043b82adbc98b1ada61f2ead9168f7ad3814ceacf52b42acd25e67acce6600ac9cd33bac2774a5abd2cb6fabb12d79ab4d7e06ab02d222aadf1612aa939cc9aa939139aa3490c4aa33b18aaa11d6cbaa014fa2a9ee8eb4a9d7016fa952001ca92e58e1a8b0a1aca8a1b13fa8403b3ba83f7d77a83b17b9a835e137a8064a17a7ff7b01a7d75332a7c9b75ca76c5271a75f3ce8a723a22da7037bc4a68fe80ca66c210ba650a3e6a5d0888ea5970068a58ff97ba54756e0a52ada63a512b2cca505c79aa4ad7c73
  | 6, 14 => 0xbbb8215bbb619878bacb4c98bab641fbba99a977ba95af62ba92dea4ba787e02ba55a88cba467031b9b6f9efb99cec5ab97c3e99b96b90d2b95dfc60b9014901b8d94f3bb8b93385b8549386b7aac8feb7858824b76f5c64b7473daab6fa46fcb6eeb36eb6db23feb6ce0d37b6680ddbb5f24f58b5e99eaeb5d66557b5148de6b5142ffeb4f5dee5b4c4c7deb4b5825ab4015c6ab3f30931b3bd8432b36d849bb35dcb05b35d6a39b34d26d4b34962f6b3480113b33d8a68b31f482fb2e9a2f5b2c5d2bab27621b3b243dca2b22b98efb2208b09b1e10062b1c44ab1b179d340b156f43cb147436eb0f90a2cb0f0c6c3b0ee7863b0b2fdfbb09dde73b05409bd
  | 6, 15 => 0xc82d8d10c8190222c7a8ce68c7807e31c73feeddc6b1a578c6a0ee8bc693633fc6626a44c5facd20c5eada8dc59414c8c59262d4c57b2508c575d28fc56e7017c5595a5ec556fd83c4c5f5cec4437fc9c43fddd5c40bf038c3bd291ec350971ac323322fc31db646c316e393c2ef1902c2e679e9c2ced4d8c2ca2f5bc2b3d26ac2abed22c249f4c5c217bc25c209a843c1d8f30bc16e21aec146b174c114dad1c11281f1c0fe7faac0bfc703c097b378c08ecc93c0491227c028c473c023b613bfe807e6bfe75c50bf8e28acbf82333dbe85bf0fbe54d6fbbe32f99abdee2ba0bdc1ec9bbd9705d8bd81f01fbd4328fabc7e1ec7bc45d381bc27a917bbfd86b5
  | 6, 16 => 0xd5994774d572e152d54814eed4ee053bd4e7f446d4e65ee4d4a6aa5ed478a116d4516868d397d123d31b7f62d2da5043d2c34c43d28ec13dd27a4073d1f6193ad1e2e8bed19d82c0d19460c6d1840cecd1634dc1d10d6c73d0f87c64d0c1f94ed0bc1b41d08f90fcd08854e9d026dee5cff51fcecfd2f524cfb05b06ce96f32cce8f36dcce5a5944ce4699a2ce36379fce00b9e2cdda7cc2cdbb2aebcdb06723cd9022f9cd798a05cd6ad7dfcd58677fcccf645fccc2eb3fccacea11cc795271cc337688cbca4527cb501ab4cb4a402fcb24f1fccb14c0eccab756feca5e28a2ca03b8e3c9d42061c9b05d4ac9408193c92bd621c91e6037c8e9e8bec8556a1f
  | 6, 17 => 0xe22a27d7e21d5b25e21cf3a1e217c601e21425aee209a24ce1758d0fe170bc43e1549d6ce115ea3be114b5e5e0d990b8e0addab3e08bcb3fe006c7f1dfdee718dfc26d5edfb9e651dfb949b1dfa94267dfa7ad05df9a3333df67f87fdf386159df13a8d9de2fe809ddfe07f3ddda7c08ddcd9cb3ddaae086dd673675dcd8b97bdcba30ecdc56cd99dc2ee3fddb50df1ddb498cf3daee1daedadae928da80df53da51fe82da341818d9a47bd8d99357ccd96d85d5d914f263d9066a61d8639cf9d840ff80d83fe405d82c9285d8258c9cd81d30c9d7633acdd748c722d73dd376d71ab52fd6e3f43cd66f4c66d661c57dd6587dcad63202a2d5ff069ad5e32f99
  | 6, 18 => 0xeeca97b3ee984dc1ee2e8b9cee2d6990ee248284ee0d2566edac02eded6437e2ed22044cecfe2b27ece75be3ecb9445fecb84324eca77f48ec9f0f30ec5a2a82ec1f86edec091f6cec04b5d2ebe273a8eba3ccc8eb2f1167eb0607e5eada35ecea80b5f1ea6c1d92e9f4c564e9ed881fe9e2ef48e9c1e5a5e9994605e96d36eae9153832e8c96ebee88253f2e7f39cd3e7e84963e7d358a9e73bd743e707d935e6f3b19ae6d3cafee6d31438e6d12609e69d4a42e669f74ae668f9a1e6682895e65a1ba3e64094aee604fc63e5e2d880e577a40fe53ea0b4e50d1040e4db24b2e4c23d2be44ae0ebe2c9f934e2b787a8e2a17a51e285294fe27cc812e259f4a8
  | 6, 19 => 0xfc47648bfbcde18afb5fa56ffb5355bdfb3d3db6fb3b3221fb034c92fae22da3fac0f34cfa861961f9ec7817f9ce36b3f9c008f2f96d49fef94d671ff84d177af8258603f80fb547f7f4099af7e2461df7d69d29f79f7833f79a339af73a41daf723d830f71d36bef6a7b6f1f6a48808f675da86f62f373ff629e5b9f627a4f8f573dcc9f5544e8ef52a4780f524d58ef4abff89f4845c40f4676647f450ecc4f430d424f42e850bf3702408f36c9679f3343a21f2193e2ef1f84b9cf1deb6d0f1ba952bf1943cdbf1391daef12729ecf11439f6f0fa5a29f0dfaecbf0a0d8fdf06eca4bf06902c0f03c0dc9f0027688efecb57eefdc7d24efb22ef1eed29047
  | 6, 20 => 0xfff5a7b3ffe4faecffe09c77ff51dd1aff512f3dff395cd0fea74555fe3290dbfe2fc108fdf197edfde51666fd85f194fd64c4f4fd60b5a6fd42f79ffd373359fd300115fd206230fd1961c2fd129a4efce524fffcd4a8e5fc62c1ce
  | 7, 0 => 0x7a82b6207a0920907a006f2077ce1a6075016a507417936073462880726c6a906fbd0a906e09c4206d133fa06cf00e606c4257406bbf54c06a906ea064a49990644efc80613f48205f350ed05b2eac505ab6a770573298d056af0ba055cf2210558271f0539eba004acc13e049dd2950485993604837cc4046cf47e04477eef0442ee28043502bc042978390402104d03ab96e4039d177a03393f1b02c57eb202bedba502adf4bd02572a270254fd180244bc38023e56a5020a349501f9a20601bf3c3a01be086c019f51af0199122201770a73013c182a011a424b010cdc7100be802c00a57767009972b7006f3a2d0040ccb3003aa60a00252651001c45a1
  | 7, 1 => 0x105cb2961044ef60103915950fa1b6220f479a200f44cae50eeac9300ed51c0e0ea184f10e86711a0e6ce5050e5684bd0e39bb0b0e0bd0df0dfa82c30dbf311e0d7be6840d6f1a4b0d4aef2d0d37803a0d0209980cea80400cd494d50cd3e9650c9543c40c7d955a0c775b360c4eb6810c3025590c2d1daa0c294f510c208e310c10da480bdcd57b0bac83940bac13d40b8caf690b830a520b8301230b7a8be00b72b6120b10a95a0b0f9f020ad676db0abdb32f0a61674a0a55a7470a49c2db0a08f3f709d10c4509a617b7096ef7ea094ee2310924bfcf09192b2a08f4921f08c04d1d08c042f4082d470a0828ba470812e9d20805d13208028ac807c64465
  | 7, 2 => 0x16d2946816d0453016ac39ac16a0d74d1682538b167ebc1d167933181673e5761656f99b16517dbd1645995116444f441609134215e4bcb815dc7c8415d7940915aa7bad159e41e51599514b1585bdc9155e212615522f7014a6a65a147387c81454bfad14409076142861a1140467c513fda56313fad12613b13c8e1389a35e134a229e13495b611312ecc612e6d71512c399d1128628ed1280b1f6124c5a831237688b122391de11e1a20b11d98139119dd04e1194d57e1182c6e9116ab8e31158bc8d11465b4811406ab0113fcc3811360b0f10e20b5d10db223110d730f7109aa943109959ad1099544e10873aff1073336b1072fc5e106e2b61106c5f9a
  | 7, 3 => 0x1eb80c511e50e2271e509d571e38dfcc1e0c97d61e0058df1df73fbb1dec22431d2535041d0b60b01cfe81b51cf95bda1cd794201cd176381c8b4a7a1c51197f1c1b70571c02e4e51bf4b44a1bd392571bba40231baafe811b8240731b804eff1b77905d1b5aa7ce1b47721f1b01b5dc1adb9ef91acd6f5e1aaa68dd1aa51f3a1aa0a2381a8343f71a39cc121a1fdaad1a0a201f19d3606619caaaa319ac17511969303718f5929718f17e4118b922f518ac6e2518a4e1201894e64f188cb7b4187213821855a923184a9daa183bfa061834a237182077a41817360717cc53fb17bee38a17bc20f017a485a0179a392b178561bc1764400a173ca74e16fb597b
  | 7, 4 => 0x270e4d8b26bea96526ba90e6267c853926230e0926144d3626099ed525ee89d425e7edc825e3b0a8255dffbb2556bbb62554eb34254469e3254384522538032f25271dcb252038642519ac8b24d0f92424c4e5db24c148562498dcf7246acbab242de5f52422aaa3241a1c8a23b90a9a23b0b50723941853237b852d235f1b402356347023556b5c2352cdb5232fdfb7230a68b322f2103122eebb1f22a6ae6422a39c5a2254b62c223fc74c22340de7222b07912228c59021da66e821701c682161cccc214d52b821369d9920fb4f1320bf0a3d2042b87c202d96912016bee3201041991fcedf871fa1798d1f83129a1f5b9cc21ee4f7fc1ed3372d1ec782ee
  | 7, 5 => 0x2fa5ae472fa1adff2f8ecf0c2f7e31ac2f76da822ee9e7722ed106232ebf55622e97f55d2e3973762de3d37c2dca65fb2dc41def2db947482da2fbfc2d998e6f2d81ca2e2d6e622a2d48cd4d2d16f1422d1146112ceb62442cddb00c2cbfb75d2cb23a1d2caa7b6b2c46bbda2c313b222c23b5592beb7c8e2bc669c52b8649062b6b82922b25410d2b2189222ad80d042ad1ccd52ac142922a7f6c962a68b8562a48121f2a0d1f3529f2bb2d29c9cb49296c54402920d6ee28b01ab528acf73c28ac2b7e289b7f932885da4d2834170e282f07aa28260cdb2822a2ec28208b3e281e7a9427d9266427d55db227b02c0a27872db927685faa274390fb271715f2
  | 7, 6 => 0x3714abe83705812c36ce802a36c151b13690e87b3622fc1e35ece7ae35d968a535ac22d8359b882e35870745358231293580c310353f36783537a444351fe3e4350e8d4334e8ad4234e1759d34db8de23463105d3457b9423443b46a34319318341b7b793416c90333ef4d0133c1281c33ad9d7f338154bd337098c03367bcf8335c9f8033513a603344a17a333fecef331d54a7331d2fe73311ce51331102a83302747932f5b1f632d4864e32c69f3432afd13c3293c87b32751790326f284232559f433241f375323532a731ffc3f731e82b68319fb83d30bd2de230ae8891309c69e3308ad23b306461c73062345c304e4479303247ff3027f268300a04fb
  | 7, 7 => 0x4183d8244166f9f7415e285e41588a4440e6327b4093cf934092065f405e5f214049694740424a12402f62f53fdd96333fc2cda53faa68c13f9820e43f84d33a3f6ffd453ed51f1c3e2424c43e1e88c03e1638a33e098a5f3dd250c93dc1e70b3dbf9a573daf55993d9603653d7dbdcb3d4d45463cf4fcd73cb7623b3c98651f3c7bdb083c6e3d413c4b2c0a3bf1d0cd3bbd4ce73bbb8b303b9f59253b6fd6b23b508d603b4344503b1437703ad012f03aaffb383a91acbc3a6ccc973a57ddc13a560dd539c6484a39ad638a399ed272393fefff391f6c3e38cf987d38879a073885f2d03872f208383ffab6383a756b382d8f77380a1b6e37ca2ac0375cfd24
  | 7, 8 => 0x4a87eec04a80ebab4a7c52f94a5c2baf4a48e4f94a39d3684a28be034a23df2849a0cb714987d200494f193049134c5c48ecf76d48acad09488e0acc485e2aaa483be7674828eedb4815a6f3477912bf46f56fcd46d417034653b437463432254607c98e45de9edc45bd00e645a858494599514a457ce10245701e22456621344561370c4559b20f451b42b444ff919f44e1097444d5ebfc44c58ca54487715b44828ec644446fd8442d00d1441f0b9443ce667f43cbc12243c5e31543bb3ff143b717d243a0e3cd43827cda4368e41d436028da43511ed3434740f143137939431260db42fdd0aa42f9159c4266f78e41ed197641d3439141be98b941ab955a
  | 7, 9 => 0x53334e99532862f0532228cc52e9b53252afc25752a402e8529cb636528cf084524d511e524b30b652368d0152131f6c520b52db52084b2c5203a00451fbbbb351bb968e519b593a5192c0e751529dc4513f899f511f590650b3c18d5090ef335050e54d50099d8b4fca3cf54fc3f8c04f5855754f4a256c4f2fba634f24ab4d4ee248094ebdb7684e8e76284e799e034e6822964e3c11704e06b3834dcac8c94dc2f5fc4da171e74d5516414d4c41c14d45aa294d40c8184d194e6b4ce710f94cd6fe2b4cd4e6414cd1a6274c7868574c3752cc4c2c62d34c1de4d44be04c804bce73ae4b9758b14b7b89d44b550f714add3fb54ac2cc0a4aacdde34a94ba17
  | 7, 10 => 0x5b44484e5b32cce55aff8d435ac11f715aad42de5a79a54a5a2e99a55a20f6e85a1bbdf85a06e3f659e22d7d59da279859d8d2e559c127ef59ba999659b332f55982a76f59213d7c5904ef2f58f9f4ac58ec85ee58eb419658c7437a58c2049758a7d39958a7c81058871ddb583c4213581586795789e6f7578136a35778fdd0571af9ba571a96485718f8f757106ce856fb2fd856f51c3656d56a0656bd38df56ae68fc56ac910056810ba156382b025638135156337c845615950755ff2e3755eaa36555b1570a55b109a55597600d557ff4415529dc4954dd9363548cc5b554617bf95450c524544daeb95431b23f53cf566e53c7ae8f53aba0db5380ccd9
  | 7, 11 => 0x6336757d63361810632c33d9632a33a4630fac1d62eca59c62d1407c62bcbefe62bc2e5c62acd56d628c6a8862445c5c622d0e0961d45f8761d1bb0961c69d9161a9a2056194073461862c03616f9ec26137e48f60f8d64660e5b79460b3b0de60abf186606e3db160334947602ebcf16016a8c95fd0ebe05fcef7565f7741105f48864b5f43a0ce5f243f245f13a1b05f084a655ed0c0195eca5fea5eac57ef5e800ccd5e38d93b5e1eb9435e0fcfb95e0f95415dfe75a15dc5b28a5da496675d910e395d7e13575d6eca4c5d46c5565c8704475c7c04cf5c3510c85c2518f85c05a82b5bd0ba145bc475985bba56055b8b47325b799ad45b60eb4b5b5840ee
  | 7, 12 => 0x6aac26a66aa0135d6a9ddd186a3a5f1d6a26fe926a2652c369de091c69bc6b2669b06abd69a93c2769904ec9698f8f77697efa2a69429bcc690b0d3968ff83c268f40b1c68c40f0e68b2c134689eda76687358966802b2e767f61c4f67e16b2f6767de4a6739968e66ea28f066e69b6166c18c796684c08566606e5866484c3066465ddc664278a865e93dc065df9c0165dd7ad365d5f46765c13f3c65bebf84657ca70f657665f065725084655e401c655c4e5a6536ca446520c23965209459649b75b96493563e648e3ede6483cd406430b85d640c7b0763e8cf3363cb07b063b72ebb63a82453639a5bfb6390d3ff63843d7a637ad3176356820c634cccd0
  | 7, 13 => 0x7182da9a71809f90717d774a7162f43971533ec071099a517101265371006e8f70e551cc70daba8e70d1106770a1cd2a709ec8f4707653cd7043e5d86fc2e55f6f9174256f79c33b6f508a4a6efc04706eb4585a6eac48236e756c6c6e6a09a76e5c328b6e393da86e25ed676e1d09db6e0a654a6e07b1dc6df9a8166da3a4906da035b16d72199c6d655e7c6d483b9b6d4702266d2752cf6d1b550a6d07229a6cf1b3e06ce97b0d6cd730016ccddb9f6cc76c076cbc8fa66c96dad26c6c74b46c4a4ff06bd97eea6bb6c94b6bad69396b9d21576b9ca6a46b9b9cb66b924d1e6b6f4ef26b1d7a1f6b197d1b6b024b4d6afd64966acf45106ac4e77d6ac4d8b8
  | 7, 14 => 0x7ac25a5c7abb7e1e7aa5bbb37a8430347a77b8657a6bf5b27a32e6c47a14219079fd2fbd79fc07f679f1f68579ef6f1079ee01c979a23a387978bf7b7937d3fd7914cd7c7901513c78ec302a78d0df787879d8617860e639785ddb1278225a4c77daf17977cbd18277c666a7778e15127789fb06774ea36a772dc2d577171f0577171c6276f79112769d94c2767fd4e97678176c7669538375bec1207594b5087590c5d17563c6287542c2f374d7696374a266aa7446e12374360b7a7412504373b23fea73964a8973944620737e297e72c9c19772c7a5f272ba3b1172ab28e5729c42f77224cbf972214a3d71fe46de71faf0d171ac95c371a9c5f071832653
  | 7, 15 => 0x80ed908980df133980d3e75480cedf9e80b1c44d80abd91d809521478089938c8084d4d28080ab1d804d515a800ad06f800315897feeb8e87fe08fc47fca39d47fb7b7577fa3b6a97fa175cc7f9843c37f79fff47f63ca097f56da637f516ba17f48326a7f1dbf9e7ee947327ee6282e7ecb04f97ec2ff147e98f4b87e6b005c7e67938a7e62c7897e49880a7e1e8b9d7de466fc7ddb6c327dd991d87d87da7a7d841d297d794dc07d6c1f477d2d79607d0c8cbb7ce0aeae7cd4d7867ca36db37c85f1297c7f02d67c73695f7c1554397c14f0b97bf919a77ba9f9b77ba3efb57b9edc3f7b7a61567b6d9c4b7b2874407b13c0fb7b0c022b7af6e68e7aef2736
  | 7, 16 => 0x88eea6bb88d66b2088d4431e889ca5cf889adff9888486d18869664f8813295a880b8fbe87f0a9ed87e29fff87ca6cc487954936874f8de987499d308738119c870ae2ce86cebc6f86c00a4986ba67c8869e7bad866d9b3b86485c528641a3f5862ef221862496c985e5194b85d13c6685c3ca75858d28dd8578b22a8560afcf856000bc8552a1be851f0fbe84fc591b847ad7f2846da7f1846480f1844e154783e67b1b83b31a7d83a366408387d4b6838718298352a4868349f349833e3f82832f4a7a830a5b7d829f1014828addea822e7366822a27d4821c969e81c56c0881976bb081704eb8816b965f8168cc8a8147aab08128f3f38111d53c810ac0a1
  | 7, 17 => 0x91880d4b91869cbe9180cfe591290a2b9126bd0f9121273f911bcb6191068cda90dbaaa290cd7a0790ccfe8890bb4d1c90ac5814909305e090880b6590857e209078869d903926a6901500ea901160248ffa943c8ff96af68f7bf8f38f6f7fe28f6eb9328f577a9f8f4ddcde8f28ecbc8f252a868ec451bd8eb054938e902fad8e2a00f88dabfb228d92d7898d8f0e9e8d89f9518d7869e68d3891f38cbb13f68c86d0e28c7cbb378c3a62658bcf72dd8bc6104a8bb9cc5e8b5cebb78b55b5f88b4cd0018b414eb68b2a91f28b1498e28af2b52a8ae1fea48a7a9db88a7535398a3238b68a13b1b38a0fc32e89d0fe8389bd2e718952d794891ffe9988fee804
  | 7, 18 => 0x9a399e549a2b9a6f9a2a447c99f2724899bb987e99a75aba998e521e9971a2b4996bf05399692d38995d02aa9937be1a990ffb6b990e95b298f5fe4c9861c14d984363b59827279d9811ba83979e95799770af10976c891397533a5d9739fd1c9728c2da971436c2971329b99652eef8964f9076960f63569600b33f959b5fe29563fa09953d501b94c757a094b701b2944d90fd940a32c993e836c793da0a2093d933dd93d611bd93cfe37993c41c0193a239f6939a00f8938f08da9366975a934ff48a93384e8a932f02029306a34592f9ae4292d7306992ae190992acd3a9925b9ccb91ffdd0791e9129591d2219791c7041f91b629f491a30ed0919d2cb5
  | 7, 19 => 0xa2c26954a28a69a4a2785d63a2701509a26f432ea2642b0fa24ec56ea21f7fe7a1c22db6a182f7dca17dddd8a16b8987a13530fba0cbc47ea0855b69a084d9a5a065672ca05e9c57a057b4f4a05583c1a048e404a014be79a00525279fd89fc89fd400a69fb5551a9fb54fbb9f7bf9f09f67cab99f380aea9f31eb719f0c24059f06ad0e9efc6afe9ee83a579ed16a8f9ed108bd9ecf58499ecb80ea9eacaeb19e36b0469e08c21b9da3ed7a9da26c879d7453f39d10518f9d0216479caed7489c35d68f9c27b13a9c0945a09c0841379bd8f2ff9bd8bd039bd7fb809bd4a9df9ba88ddf9b8328c99b5572649ae264929a8f8cfb9a7d7b9d9a67f3379a4815a8
  | 7, 20 => 0xaa452991aa17fc35aa033a48a9f79a66a9c1e05da9925c3da9781c6aa96fccbea94f8894a9114592a8fd293da8fbc35ba8f1644ba8d71497a8cbfe90a89c4f66a894d850a8758606a8612d33a80feb7fa807e656a7c8dcf2a7b2d288a73eccc8a7376a35a72eb4baa6ff222ea6d0c780a699bdbfa697cd48a68d0905a651a406a6496b33a640a41ca5f4419aa5f26df7a5f0896ca5e02c5aa5d1f310a5cd1972a5acc4d2a59d7b87a56dac4ea561f73da54714f0a51700eda5085556a5054da7a4d35194a4b11d46a48a115da4686f44a4234630a4232d48a406231da3de66afa3cc32b4a3a3d1d9a3633449a34e6e53a319a0d0a304b735a2ebb8d5a2d58b6c
  | 7, 21 => 0xb18896bbb177d426b158ad0fb10cd234b102d437b0f8a7a1b0e89d2fb0c74a2eb0c4a235b0afa203b0a368cfb09ca619b03b1c5fafc943a9afb9872eafb5dacfafa72fb9af7cd762af79074aaf5a27acaf56166aaf1e262caf163707af15ab1eaea831bfaea0e9e5ae9bd9edae8e3c58ae8466bdae7a07f8ae5dedc6ae3a7babae31a2f6ae111fefad74f065ad4bb7c5ad13ee5aad09eef0acd5d560acb391a9ac9cf682ac9b3570ac6ef2e4ac617b9cac08d977abc39777abbf0712ab7c776eab6e7098ab6c3fdbab645cefab4b6a30ab42c7e3ab377bdcab1ee052aafefbbdaafbc1dbaadb85f3aacb1119aab8de38aaaa4cddaa7c5c56aa76a33baa76004b
  | 7, 22 => 0xb99006a1b97a58bbb976ee57b97360c8b9720104b9238bb6b8f9db6bb8cf998fb8b8baf5b8565946b826e967b8261bbdb7f96484b7eb87e9b7d97460b7d3b0e4b7ab672ab7901f62b758a4ccb74cffa2b6b7a92bb6ad8349b6975e76b68dd67ab68c65c3b675949ab66db2f5b667ccb8b63c41bbb627361fb611e5eab5ff4747b58ff299b533f09fb52bb7ccb528746bb5259a42b4fddd0cb4d28f2cb4a88827b4832e7eb4603763b449b658b437600db3b8082ab3909252b36c5df6b36c0fb2b353e1adb3515270b34fb490b34d471eb320141eb3028051b2e2501cb2a359d7b28f99edb2614162b2466a4cb243cf5eb226fdd4b1d56b86b1cdc294b1a525d5
  | 7, 23 => 0xc24e96e1c23c9878c1f906ebc1f89e37c1f081bbc195cfbac17f1d37c157bd32c1438dfbc127239dc0f6aa91c0f5395cc0e8f7f2c0d37634c0b58cbbc0a7fd53c07672c3c060915ac04efcebc030aca8c02871dec00bc7c9bff60ab6bfeffa82bfe67d88bfd73578bfd50102bf9a2232bf8fc338bf54316ebf4b8b06bf488357bf487896bf1f9e0abedf663abeab9042be9dade6be7a81cabe67c0a6be652655be390894be38e2a8be29aebcbdff4dc8bde508e2bdc4d661bda92921bd5c6ceabd54d102bd15ea60bd015e10bc14bf8abc080fb4bbfcd59abbf2c5fdbba2f3c3bb6fe28abb6bf353bb688f1abb219b16baeb4c1abae1aa12ba506113b9cec865
  | 7, 24 => 0xcaf513c9caea07e8cad7869dcabe2c2bcaac0d7dca8ed938ca705814ca4f6eeeca4aceb9ca286de4ca17292dc9d473bdc9bc3cfac99485d6c98e47ffc9267476c90a77fcc8f98b0cc8a12376c89e0ee1c841e905c7db80e1c7d4609cc7b58e37c78eed75c75c52b8c72fa268c722d832c7190b10c70f52bec6f81ef0c6f2c7afc6c56d80c68acfd0c67b2bf9c677c7a3c66ea45bc654fc98c62b6cdec621d4a3c60820e8c5b84604c5a7dcd0c53ef78bc4f17c22c4cca2acc4c7e87cc4b98e87c4b935fbc4ae0fa4c49e2c96c464d16cc3fd710ac373b4afc3677ff5c3547b42c3474cc9c33155b1c2f90555c2e7ba3dc2df4887c2ddf763c27a1d96c278184c
  | 7, 25 => 0xd157ca60d130e37ad11415f4d0e17cd6d0da9426d0d10c2ad0c96f09d0b2fbe9d0757920d06a6bcfd019e8fdd00d6638d00843b7cffc6687cfddb129cfd785f5cfaf809ccf829a51cf81410bcf6baa1bcf45dfa8cf2e0516cf18bc20cf0ecb8ecf007177cee27a34cec6642eceb7a507ceb198a2ce8f36dcce4016ccce2747c6ce250aedce0726bdcdfbd8c4cdefb0f9cdc8ba32cdc6d683cda89e8dcd8b4378cd5c0526cd4803e3cd3ae17acd1be467cd197cd1ccec718bccdfd10bccc52a17cc86101fcc78d20ecc6e980bcc5e9a47cc414862cc10f844cbfe672dcbfe53b7cbde152dcbcde1f3cb7d8f0bcb5c187fcb53dfaccb4caac0cb3bdd51cafa3d40
  | 7, 26 => 0xd841a5abd8316a54d824896ad819ee44d7fdd228d7eea344d7ec5ed1d7d7b214d7c698f7d7c44017d7809995d76dd3b0d76bb5dbd7473aaed70437add6c4d20ad6b2b35cd666a11bd660aba2d64b4564d61a4d78d5e0d53fd5d51448d5ce9639d5c59bccd595324fd57f7a4cd562cf69d50030ebd4d3b822d4af0c43d4a81675d49fd249d476dcacd43a869fd430d163d41e742ed3ff0dd7d3ef7d21d3da6768d3b9c8cad3627602d348fc3ed335539ed32414ffd321e6aed2e2b363d2e051e1d2d57f2dd29e7847d28da698d2824f4dd277026fd257e8b9d230adecd22718d9d1ee9cdad1cd4171d1c7e360d1aadb8dd18d030ad1760c99d1655554d15fca04
  | 7, 27 => 0xe11c54f4e0be61a9e08a5211e0783363e06aba7de010dfbae00571fedffb111edfc60d83dfb96348df5c7fb8df453defdf44f0fadf4022ffdf38302cdefbf401deeb28edded551a2dec9210cdeb6ced9de9530e3de91cd35de8d3599de5c3844de5592d8de4e3778de49630fde3eef08de3eec65ddd031a2dd9fe76fdd7f7a91dd77a033dd09945fdcba30ecdc851221dc47429bdc4333a5dc3c3c9bdc254bf2dbff3966dbeba936dbd14599dbb5b57bdb94eee6db812237db61cf48db39e041db36583adb27b5cbdaf85e93daef1085dadbdb6bda7ab10fda50817dda351417d96cfe3bd9646d49d95b81d6d94ccfb0d9219944d9137c0cd8c3bfbfd8428378
  | 7, 28 => 0xe8538ae5e85192bee8436f09e8434d89e8336057e82dc572e79d5b38e7731eefe7590b5ae73905e6e7322eb0e72fa73be7091277e6e489dbe6d70c9be69551c9e6563d07e64094aee6343ff9e62c6855e62b425de626c786e6183fdfe61117a3e5ffadd5e5fd372de5f3b30ee5c458a1e5a9d624e5a79be1e5728106e57251bae5644b83e55683a1e5465ba0e542f83be51b29a4e50d18f3e5069ed2e4e86232e4c367d9e4aea01ae47b2b3be46f9d76e448279ee3d83084e38f2d78e3850de0e370a8dce369aa26e3588c76e3413b2fe2d452cfe2d1c9bae28a04cae283c095e2672ae6e24adf59e23704bde1e47322e1da6074e186202be1284933e122c49a
  | 7, 29 => 0xf1de31ecf1bbfcddf16d981ff1679112f1476d5df13efbbbf12a526bf11f5d2af1195156f0edb676f0c49457f0be3d76f0857a5ff04bac97f047ce9cf000ce2fefe61ae5efc7ecf3efa703a7ef9c31e1ef335fc1ef1265a0ef015542eed5f57aee796c5eee2f9d1dede237cbed6973f8ed64f5b2ed544fceed39abf6ed36a0cfecf958ccecc5cb2aecbb8889ecb89af9ec9ca3e1ec99ef6dec99ea0eec87d0bfec7a71c1ec72facaec4592bdec1879e4ebfd3c28ebdaeb21eba2ffb4eb9c5f34eb98aba3eb91c359eb7e1f2aeb4ba032eb49207aeb0ebcfeeaf0f864eaafa4b9ea8706daea4e9f6fea18a4d3e9dfffc4e9a376e3e99026d3e935373ae8f4ce52
  | 7, 30 => 0xfb6b201bfacbdce2fab8a211fab6d8ddfa63f832fa4e962df990791af98c3fcdf95589e9f9527bd6f932c89df906eceef8fffeabf8fa0489f8f9f19af8d86693f8bdf346f8b90ed0f8a8f0eef88186e1f8810701f87e8759f87b767cf848f742f82e5cddf82cb253f8037aa5f7f54a0af7eee761f7c46fa3f7bad5e3f7a500cdf79bf89cf76b0da0f760f6a9f75b3d8ef7278333f7032598f6fd8a41f6c91ddef6c05a35f675da86f6603206f61649e1f60c94a5f601b9b0f5e05daef5c078b4f54a0a26f542c7dcf4f0f076f4e32894f4cac2a1f4b9f515f49876baf4399e49f41cfcfcf3f6855bf3893e7af331bc3ff2eb2fbaf25261f5f1f96d79f1e406f9
  | 7, 31 => 0xffed0bd4ff86098aff63888bff526fafff4da10aff478495ff1f3ecefe7e7e7afe54c409fe4d44c5fe347e57fe1789befdc84390fda6486cfd991c46fd422c0cfd3824dafd373359fceac4e6fcc6eb4efcbc311efcb0afc1fcaa14ddfc8f5eb8fc8bca0cfc6903fcfc4e747bfc30d494fc0263a1fbc7748afbc60337fbada986fb71c623
  | 8, 0 => 0x21f40ce0214b274120bd10b42085ba6f1eb180c41e75c6c31df0a8231dbf2e791da0f8bb1d22f2e51d0c61251ce606691cc1ea541c8b4a7a1c7f660e1c1a73291c1160c61ad3e37a19c3701b1983ef5b1780280517416487167ebc1d167506e1132f5a0212b5374512766fe610dfc44d10bcd6ce0f970d4b0f88aeee0f52f7e70ed133ec0e532e160de1f81f0db6ae630db3a33c0d359d660d2e3d660cf6d6570cd29d6b0c9500f20c041eab0b8bbf6b0b15b6280ae68dfb0a9f6c0309efeca508719fb80790ca2a0769545207540f0806a906ea0626d89103e57276038f05d20327c54502f5fddb02c7e1c6020fff7e019bcd0d0193adbd011dc73700f26ece
  | 8, 1 => 0x408d4406400015073fd89f2f3f9ad3953ecde4943eb5e2393e7442283e518b853e0da1cd3d9f9c853d88f5423d4e78a53d084ce73ce7d84a3c8ae61d3c847ce43c79d3023a9cdd1a392a121938b8fc733818317e36ce802a3661bf2535db239335c89bc9356a86a334f9221f34d1c21a34bd92e333e83ed833c0c900327c9e7a3265f799325683a631b30d7c315f0dca3116eaad2ff1212a2ee5f83b2dbb214e2d6782ad2cf45da32c9d909e2b5379482ad2a9b428a5bcb427d93e0027b164f527a4a97827928aca26f8d6fa26dddbc726c74c06268e2ccc265c550425db464a2547379b25029ba324f1d90e24c4815c2472ac89244d7067241a19e722d42c94
  | 8, 2 => 0x5fecffb25f6ce3e65ebd6c475c6ed33a5c6c86d75bcd8fcd5b1760205ad310425a9a336259ba999658bcfd23583d6cc1560409b255fdc57d555e780a552f3dc75514da2a53fc1e2653e9ff7853e4bf6553ad13b6538ed0be537f76e6532b31af5310cae852c6dafb52bef5e252b2351452652dd551f0701b50c1bb7d4fed6a864fc5f4ae4ef5be6c4dcff4e94d2f3c8a4d2e4be94c8d80f44c034b734b43cfa04b3e44ff4ae5bac34a7e3c9549dfd61949dab08a48a30f4847e5621746cd9c50465f78f845d1eda14541e84844aae862449d41de43cfd02243cb072843876b2042a809fe424b4c73422b9d8a414c6349412582f0411da5b740f62fdf40b9cff8
  | 8, 3 => 0x7c3a52057b9abeb87b7c8fb07ac297f57ab727867a98c0657a3e2a5c7985c09778e4f5a278a9357977bcf310779b444e773a3b4c76374ac7752fd481751d0c7d749f06a773f742fa73a4843a739f2b3973793d247278be20724ff73c712a2db970e422b070227bd6700149d46fef2b266fe308e46f7c68896ee525036ebd78496e3ca8b56d97aec66d16df326c8cdfa26bf88c416bf2d3266bb673cc6b3d020a6ad542766a314b076a04d46d69904ec96986998d6952e2d9690b8184690b0d39685bd80f67e36ec267360e8c6608c413655e0be164c172456438425e63ff7f47637ad317621b7fc561318505611f665760f5b642603fd0126013f4556001d5a7
  | 8, 4 => 0x97941ecf96ccd29d9660873495f96264958aec4595546bd094ea215094dbd1b49406f9df93a06ffc938a468192e1305c923c7675913e368f90c13cd390c0e845909701198f87e3d58ed4acb68ea1b5b78dfd48df8d8425078d452c7b8d44af8b8cb80d3c8c90870c8c53b6888c27a7848c1ee6088b9a7c8c8b3625d88b1d15ca8a263e9489bf9e39895198f188c3fb8586c3604986bb2776861a5c8185db428985b3ccb1859d96c68553862184fccbd184d2c17584d0ab2d84135e958402ce3784013fe783b31a7d836cb1a6824f20f6816c4ed88130b34b80b1852280648528805efbd8804dee4d7f82a65d7f1e4fa97efd0f3a7dc3c7c37d57e2b57cc8e719
  | 8, 5 => 0xb5e0fc76b40dd47bb40c0b47b399a266b24f2404b19e29acb1838f47b158ad0fb14a7c74b1295a81b110084db0b62913b0b06ff8b0316723afabcd08af359018af1d0a4ead48081dacab5189aba7945fab858806aa70fe3da99d0106a9536d8da8fc3611a888922ba7697e48a7420870a6ea9da8a6bea662a68bd339a64e8b36a643b4c5a61c3eeda60dcd63a5ef21d7a5ef1c78a5dd0329a5cfa42ba4c9dd97a4c92733a404d723a3dc3944a3ac4ce7a38fee89a2729855a065672ca039bc45a02c3f059e9b8e0a9e34edaf9dc6e8679d717a869d3b975e9c26fc249ba011c39b87d20b9b237b579b0132a198c8770b97b7adba97a2ad88979476b897942172
  | 8, 6 => 0xd8286997d7c1c93cd753c3f4d749a837d71460e3d70ad8e7d6a4388cd6363344d544585fd4c65289d35f5289d277431ed24ac501d23eabb7d189d4a1d175aa0ed118e234d111535acff609b7cee4c42bcedaf033ceca0d03ce63f497cd95c2e0cd52d7cdcc3c097fcb78c448caf302b8cad7f953cacb121cca94fea2ca8c625dca5896e9ca373dc7ca1e5d15c9ad816cc98e47ffc8f91191c88323f1c82a4e78c7abb727c77d5d96c76b3ee8c6579413c6457565c629c73fc58557c3c5825014c575c09bc492f2f4c2c42a54c242cba7c2157f87c11b76cfc0510313be01f3a8bd95ab3dbc41653bbb5f66ffba6f74b5b940c30cb8db3bf4b6c414e4b68c65c3
  | 8, 7 => 0xf8da05a4f8437cc5f779aaaaf6b00b97f4ed8e48f4da989ff46969daf42e45c1f3c7c4c5f31b7ab4f303e5cdf2f404dcf29f8f19f1de1c4af1dccc71f179c596f05ab396ef2e9b0fee9a4055edacebaced98e6d4ed6bfb6ded6973f8ed070007ec7b5624ec663512ec4ae460ebe13684eb54f661eb406b8feb1c83beeacf38b1e9f6ba3be9b88a37e9877a69e8a9e5dbe892c0b4e78c552be6f82e66e6918e0be62388c3e47a7377e3bdeac0e3a3bb46e27df1c3e2760958e1c02f6ee173acfee0637ff5df5c7d15de7c5035de262b8ede1a1845dc851221dbff73e2db747efcdae1e332dab6ff36d9e2caf7d99ad6ebd982c8fbd8f6abf7d8d84504d8b0cf2c
  | 8, 8 => 0xff33d146ff123350feceb7ccfebb539efe96364ffdf4a2a0fd373359fc68aba3fc4e4806fc453af5fbcfa734fb3c38d9fb1f7172fab21684f99e9bb1f8efc2ed
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54deab44034e5f2c308df3078b4c708d5a6c68acfd0c43bc065c0a94172bc1d1430ba47a138b749d50ab40748eea5d0888ea0e187959437159c90600b518ff96af68f8b65ae8302b3d669904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf19570811043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xe22326a01480600000d002881982c221a05202604c95110d403000008299040c0006944434c113ac0a8886a01f110d058c1404ec1920b1908080036544434c10000000084080e05485110d403ec990a221a808006110d038c0c000000000003705844340a40300182a221a608000000000002382a202c86a01879844340e4044e302a221a8060000000000017888681407202375815110d403c0990a221a806000000000000a904c28886a020000051508201e22326a014809c16110d03900c3cc0a8886a018000000000000
  | 1 => 0x60990a221a808c16110d03901000001820510300000000c4108ec1920b190807c13214443501000c221a07182405183240e40700312a2a1860fc44340a03900fb28602c86a038010143108307002028402460e0052544434c10000001407103001815110d304002880b21a609d93201632501000001926410300145431083070030a8402460edc6054443500c000018264103000003040e20600190a221a60600000123048180000000000048018d405083070030886814609d84341643101d926428886a0200000404c8206
  | 2 => 0x34a09906060000000320418008680c07181801193500a3040032a8099260e0030406038c100080a928618380000000c1106000000001c20c00404c9038c1c000012a09103801495110d303000008402440e0030545320c10000000000000e1519504c8403ec9900b192807c5460c903901c00a2a1a84183c718953101407ec990a221a8060026144434c12386482c80a03e05495110d40364990a221a8071c3241643501c000000000005f04c85110d40300000000000140040508038c1c00c0a8886981f24c15110d404
  | 3 => 0x190a221a60800434c9048c1c006499003182000952500e30400000649904060046548304c1000ca21a4298200119058c530400282869906080060545430c1c000302c8698200101058c9307003026401c608006250d430c1c00c0a180918380185450c93070021a0501c606000000603880c0060a2a6418200000350852030028a64a1860e000000000001c00a202c869818000a0590d304000326a0146080000000028418008a9920718380000504c8203000000019220c000000a04881c006482c809838018953109307
  | 4 => 0x1920702460e000000a03880c006a81c0918380145434c8304001828681460800464c8038c10000301407182000194500e3070028a64990606003254c424c1c00c2a9062982000060280e303002828a9906060000109304818008c9a805181800004200e20700192a221a608006150c028c1c00c4a020918380145454c830400290a221a60800614c8038c1000c4a1809183800d53500a30400282a4a1860e000010142081c000302c609820000a0590130700282a2990606006110d028c0c008699286183800004240e207
  | 5 => 0x18286990608000280e048c1c0060a1a07182001813200a304000008499240e006254c404c1c00a0a8a64182001454350c3070018a6a10a608000000e04881c0000288869020011935085304002828a99060800604c8038c0c0064a888698180101454c9307001928a990606000010104881c000d28a641820010103812307000006481440c0006945430c1c000028a861038001a454c8304001920b190608004350c028c1c00649a84298200000304c920600290a221a6060060514324c1c008680c051820010d0180e304
  | 6 => 0x202a2a1860e006540a038c1000c0a180718380185520c1304002326400c608006540a038c0c002c82c8698200184524c130400232640146080021548314c1000c429a80983801014240e3070030a8601c60e00304c9320c100080a28649838000a058c13040001c0b20260e000014d40481c00a682c809838001a5250c3070022a8a01c60e002540a038c0c004c82c86983800c135085304003026400c6080032016324c0c00a4a90869818010d0180a3030021a0b21860e00624c1038c100086a286498380000058c9207
  | 7 => 0x1926a02460e006510d214c0c006a9a80918380099059013070030aa418a6060002816434c0c008482c64983801893040630400192869906080040509324c1c008a99264181800c1434063040028a86990606002640e048c1c00a29926418200000514c82040022a8a19260e004050d430c1c000021884103800952500e3030018203014608006250c038c1c00ca21a03182000000000000300034a0990608004040a048c1c00ca81c0918380109450c9307000aa0501c6060043416304c10006081407182000000590d203
  | 8 => 0x1326a02460e00624c1028c1000a2a2a6418180189404c9307000346482460e000010d42081c008092a07183800005050c20700282a2a1860e00404c9048c1c00649900318180119058c5303000006a0144060046416214c10000022a64101801814300a307002826499060800604c8018c0c0000120071030018135085304000008681c406005354c404c1c00000000000600000525012070021a0501c6080006941430c1c008c82c429818018135085303003128081c60e00614c8028c10006082c86982001413250c307
  | 9 => 0x2180b21a60e000011432481c000002c849038001a531013070032a6090a6080001816434c0c00001900710300099058c9307002326482460e000010d32080c006402c649820001a454c83030030264014606000014943081c00001920710300109059013070029286a1860e006154c404c1c000d28a64181800d53500a30300292a421a60800614c8038c0c006482c64181800c935085303003288099260e00000c943081c004a81c09183801414350c30700282649906060052548304c10000019007101800c9454c8304
  | 10 => 0x31a8081c60e00614c8028c0c0086a926098200000454c8204002326a10a6060063509038c1c00ca21a031818019432412307001328a01c60e00464c8018c0c002c82c86981801010280e307002920b1826080021548314c0c00c6a0205183801455250c307000006499040800424c9048c1c00c2a8264181801493250c3070021a0b19260e0000108304818008ca826418180101434c9307002920b20260e006150c048c1c000d29060982001193200e30300000a221a406004240e048c1c00c6a0209183800003200a206
  | 11 => 0x648144060000016304810000012a07101800003040a20400000a2990406000010103881c000020284903800001540a204000000501c40e000010d43081c0000000090838000030406204000000b20240e000010d038810000012a0710380000058c8204000006290a40800000d4214810000001407102000c9434c8303001928481c60e000010c04881c006482c8698380141434c8303002306481c60e003250d424c1c00629a842981801895050c30700000a418240800464c8028c0c000028264102000954040e307
  | 12 => 0x3014406000014c42481c000002c629018000032006203000000301c408000000032040c000029086902000003140a20300000a2a1a40800000c5038810000018207102000002140e204000008482440e00000d4028810000019209103800004500e207000006a82440e000010d02880c000029286901800004050d207000004a01c406000010d31481000000aa07102000003050d204000006a814408000010c02881c000021a84903800004340a204000000001c206000010102881c00001a8091038000035485204
  | 13 => 0x30144080000016324810000028a6090200000434c9207000006481c40e000005503880c000021a0310180000304c9204000006099040800000c921481000001a2051030000032006204000000b21a408000000001840c000022a071038000043406204000004a81c408000014c40481c000029a849038000000000004000006401c40800000c9018810000002c4290180000434c5203000000b21840e00000c121481000001280710200000434c92040000064014408000001643481c000019207102000000010c107
  | 14 => 0x6281c406000001631481000002928690200000524c12040000062814408000010d32480c00001920710180000058c8203000004281c406000000043440c000000064082000005210d203000006a814406000000042041c0000192051020000031485203000006098a408000010d320810000000086883800004050c207000008a99240e000014543480c000000064881800003200a203000008690a408000010d21480c000010a0510200000520c5204000008099240e000010c03881c000021a09103800001540a203
  | 15 => 0x434410000000080883800000000a107000000018220800000003244100000000628820000000085103000000019220e0000000018410000000042882000000000e104000000001c20e000000002841000000006288180000520c5203000000021220e00000c921480c000012207103000004340a207000000001420600000d521480c000010a05101800000588520400000a4a1a40e000001632480c000019203101800004340e207
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x501804040202408020200408000102002020001c0404020180200028100602000040000
  | 4, 1 => 0x100800010100800008100204020100800000300009020100c06058080000
  | 5, 0 => 0xc8602e000085808060a85026120881c0c0201008041000840040f070040801000340602
  | 5, 1 => 0x48381604030900c2308088042103008060d0a8742c200f8780c1d0205404040e06c3408
  | 5, 2 => 0xa8c46206098c02012038bc0215010b85a2d160ac5417148a0240413840341b130103225
  | 5, 3 => 0x90547000158dc3c01000041a00048d86a34030486601010082010080180415190600621
  | 5, 4 => 0xf41e161085420021e00476060083454130c00400041d094001001040103917004320e
  | 5, 5 => 0x8040080602104202b0a8082800020b880071b0487802008001201100187e061f0183e1a
  | 5, 6 => 0x20b89215081204601128548e02151180445008046e1c0301888431483850311a8ac6c42
  | 5, 7 => 0x250784c060087494170301000301d0549001130640c0608018023a0d0b06c02008540804
  | 5, 8 => 0x208501615188e47a4e110007e201f1342a001f8b4003e02010041b260006c080312c363c
  | 5, 9 => 0x302c902b2805400070e00020020085c244f
  | 6, 0 => 0x3010cbe0612978ba5c2896cb4592896046572b104aa54290187253290180c4328894a227
  | 6, 1 => 0x391c4e066331bcdc15369b0a20f359a84069289a036673394ccc653214424633110cc25e
  | 6, 2 => 0x3f8b40c7e031f44a061c9f0b07b031e80c793c944f0773b188cc4321998ea7439848cc0f
  | 6, 3 => 0x90191e1209238228d4622c0c8a16a091288439990c6642999084141a08a281209050006
  | 6, 4 => 0x2890538374da6932984b8788696072180c574aa51260649018dc270888c1c912b95c2290
  | 6, 5 => 0x790d5c9e11a555a88562ad5451032a5503953a9850a55228d445150a813e9e4e8c42241
  | 6, 6 => 0x5caed74b85cae08229030190ab7092d8a20e5a94422515a2cd646f031456239581815e11
  | 6, 7 => 0x462d8a2c40330c50c2091a0d2c13388d805e032fd3c5e12838b843332d17c575eaf0ae6e
  | 6, 8 => 0x20b419e323a818b8ce350dd0e7f59b34ce825c88c72cc65b28cc1264b218e11630198a51
  | 6, 9 => 0x6c06c86d76b2780c0608b54fe0613145823968b50825169955541228b19a4d13b944fa06
  | 6, 10 => 0x7a45c2b611a09c08c6f819649928b781cdd6e0a5b6516d028f69c6c95c2415032287294
  | 6, 11 => 0x74839d0dc118995aa844168a29773b98bce528945c8d12aab85a0e18b8d4e9a52b88e215
  | 6, 12 => 0x7abd1e65e17afc64f229bc57ab4783653c51091781eef543b912c003341daec2c3aca6ea
  | 6, 13 => 0x7e1a086761cbeca23935839f4067c98df0bc4103c7231309ec52f77b2501c6e1398c6463
  | 6, 14 => 0x6919965074141864121895c0d053ac120702809cce03128c008a737f8800cac643f9fa43
  | 6, 15 => 0x20904c70d50c3216d6031a9aea045096149407144cc062c15e13084d204865809094cc82
  | 6, 16 => 0x55170fee1742b072db381a622232198a2051219a9b251032de1f0e2c1610c3d1b8393006
  | 6, 17 => 0x53d136e98b1980c398a978a2fe7386e282589c48a6065138912411315c0c232f27d0c8a
  | 6, 18 => 0x4115c0c0f90049e2b48fb6452511ec7904068ec71171b8d0e632d54b10d703d4f0963117
  | 6, 19 => 0x413064f266e104a3254a3f0a20692390cf23032b8a31f0aad544061bb280d2290bdc4606
  | 6, 20 => 0x1c8f4a70211b6e5aae964040d2b5d0540c51951a42225520dca32908b9a507f63944d0c7
  | 6, 21 => 0x6fb5e6ca0289616c516c145bad89ab5a6933034ca633041144d40f288825f2e839442482
  | 6, 22 => 0x84a784b3836819a27a2f2dc22eb35429b109103661e0619198a33771b044a918581a1811
  | 6, 23 => 0x794424064a1a8a33c3c03de2062d4eddc7a12ce8ce9b33019d4e89c818b8d81290c2206
  | 6, 24 => 0x35027e8f5199a40e43e1684b2a2b88c1efc11bc67d0b08baa12519e89cee8f12a151623
  | 6, 25 => 0x6b9450544979442a6378855c4510350d04515614d7812033fe42f728895785e0950a4541
  | 6, 26 => 0x3520df47a3260b00e95a84405312c08b90b1781a68062899e0029355160c7d1419990b5
  | 6, 27 => 0x814d42a2858944c4a728d31cf292909a24be030481425a5d2991073f88e4b09690e48749
  | 6, 28 => 0x38039d2c3130e4dcc06cba16e7009178bd4c47b49fa2d033b0aebf4cba8b06620818ccbd
  | 6, 29 => 0x739e8ce208597e8c0611c5d0c233190cc65c2886e9d2a093d0ac1b70a4446067d1b69a51
  | 6, 30 => 0x2b90d44d921944a34f0a9e45a0e20bf1d28b3b9e0414470acccc418b3c4a2660347d0454
  | 6, 31 => 0x16d58a2512b998bc6647d543c570315caf202883aa8ed6cc90f870a984a4b52a8c8caf50
  | 6, 32 => 0x4a9990c1b9d150a2062895cae061881a5d2fac018820e2083c8639410188675aba42189c
  | 6, 33 => 0x4f570dd124bd6eaa1b4408c2a067690c735a1314cc46453ad94b010356656a1219785e1b
  | 6, 34 => 0x572140c0687bac1cf228c3c623916ab540bf03431833503275a0bda00a202c128c28a20f
  | 6, 35 => 0x21d7aa0587157612122f155e0060344cde632bc2d6c51288380d205d1447211689717206
  | 6, 36 => 0x3e8940c063c946353f98b0ec07828839828245a784a7320acc1c59af89482ba78bad7011
  | 6, 37 => 0x78466c5e07c8d19650331ca2cf129447322b2344232f3e03c7af107d8ec56184b2cc65d
  | 6, 38 => 0xb401a34991288d7c066e0196c821ed1a4a660da600c57b3d9a442511a2d381112be9a6f7
  | 6, 39 => 0x370455a717a220a507603f4a22328aa0cca728960aea5a5198dab54f50d1e2f4aa6d469a
  | 6, 40 => 0xbeaa5e032c6d866685acccd5289f104dbb54d472250910e2569
  | 7, 0 => 0xbe2a45a5ebdde8867b0301af206bc5dedaf0035d80d75ba5cee571675c00d0bb7dbada43
  | 7, 1 => 0xc510f13843561f11702be1f0d85c25bb0782c0d3c0d80311eeff7e9958e177dbcb80237a
  | 7, 2 => 0xa7e48f6b53219a2257c890cdd7454e40b066c7d72faaec7634d5434f01ac38cc5d853c6e
  | 7, 3 => 0xcf42c63905ab833a9e5ae70a39b28d86ed9a354633398cbdf32c66a79472b32ca64c4cae
  | 7, 4 => 0x8e8ec393a7de1d011d15b40d7ad09893da0cf845536ac1654c8517867ee97778571d051
  | 7, 5 => 0xd401b09962aa79e006b8960cc51d3e9a658e034f8a257bd1ef4a51742bac280cd95ccda4
  | 7, 6 => 0x3de38878c5b1ef4606d66ac0daa365b68611ae156b9882bdb6b8e8c0a7a4343b95fb5206
  | 7, 7 => 0xdcee2b988218476fb616dfb6bb4d9e5765b13267eef9bd81475ef0bb67c878d375cf5dad
  | 7, 8 => 0xa1ef2f831c4146ec1131844ae062c16377984f640c57dc21453dbabd046e595caeaeda55
  | 7, 9 => 0xe0b82e59a21f037fbfdc4cae6512c018d5839cef3619b574c82211bcd3f76f0df4cb17bd
  | 7, 10 => 0x35cb8a51e270ccd955aecc234f7015ca3c2dceb0d5768c5e8af7eb56da10515b5f1d183
  | 7, 11 => 0x7050f1411335ef53c685aa74b872881b2d806060a26b52f278879fbe626fd70b195edd7c
  | 7, 12 => 0xde62c63cbbe09af521cd6873f92e50f6f96eddabb9395c153c237b996ef63c8035b78fb3
  | 7, 13 => 0xb964773112aeff8f6dc4945499f5761b41b3e2e5ee9b3e69b96c63a7e500c11dee656dcc
  | 7, 14 => 0xe5844bd886067cc77bc66bd3d43e8e96f1d0e7dca9f723194611a18881b05cebb94782f0
  | 7, 15 => 0xc91999dd321e3b76642be7823a55701822ae2c68f7eb5bf5dca243035b70943bc6d13dd2
  | 7, 16 => 0xcf844a2b6dbed80d75c8f5b3fd508ecc0d95a1ec2e9af8475223935b2bb23bfe7ba33784
  | 7, 17 => 0xc74273426dec2e867becee2e2e85a9a87ae808c4fb011c23838d9a2c6aedb262195cd5d7
  | 7, 18 => 0x21e2c4b21ba1988761d9e7c37619b5f8a264335ef43da740470c20c96f8b057355f80c11
  | 7, 19 => 0x351472b7bede02fc5528e3f3663e2a00b17ae253cc9c0331631f8dbe98c237508deb0fb0
  | 7, 20 => 0xe10b7179c2f6a8cd7cc39ef5cf035279c174374630f7b706bf8d96b6944bdbfc9d87970b
  | 7, 21 => 0xbf7770711c968b63a5bd01a870bdfe21d01154e53b8e8e04f83c80d610e26ce28a4a9fd1
  | 7, 22 => 0x333c39d9f89e8cbdbd2c2d66466ae5cb6057ae7562258d576de05eccdef160608998cc7b
  | 7, 23 => 0xbf0a15231b9eb8cd184f666e3a4d7ad40c63c753c878f3277b597c03686e657351631d78
  | 7, 24 => 0xdb9a8c7a93610e6c11c25ecab7c315f0a39585ec67c6608d716ba4efc46db6dc15d5c10b
  | 7, 25 => 0xdfdeb0643a1e2f69bf03621d190c9960cc570310c0d9bd7d3fae624f160d543dd198afd8
  | 7, 26 => 0xf098ae4b574144a2aebb780865108ed887d4d6584f793351b823b35b65423403dc616d7b
  | 7, 27 => 0x28d84aea937147a784d650f55be28ddaf98fc0e138266219799d73b96e664e0d610f856d
  | 7, 28 => 0xbd0470f7328cf75851375be17c3a53c2c36d3510fbddb9f74f0fda88e24239bf15f97788
  | 7, 29 => 0x31e1dc0aed44373e113162f8a3178711537eb1adb91d121efcc578be75d3c550890c0dc3
  | 7, 30 => 0xb0f4715a6089ab73320315ca308ca6ed6af05b19b2d0b0338399d7de6cf07762bdfb0806
  | 7, 31 => 0x13790af7e84d8c23ce741470243f1f731c51c92d70825c25cb24e0b9818225108c2f734f
  | 7, 32 => 0xbd70f570bae6a952f00d9bb2fc3128182376ca86c0d08a1eebbb5c3217ae67be09ba11a5
  | 7, 33 => 0x406577611dce7b36c0d32a7bd4f2a90c0cb6e70442206a7ab98028d619ae5bcd61ab4372
  | 7, 34 => 0xbb0b6e332d9a7823e67815f68b528e8cf79328f97059be9146dbacb96bf4f715b15ee806
  | 7, 35 => 0xc790caeae035d0bd82f3de9d051cae20879b089631c58ae046ffbabb9556c25e95df516d
  | 7, 36 => 0xba76321acecf284b6de5dc5d051ee2ef8787f475d3dbb3315edbd1d86eb23b7db5db7ee8
  | 7, 37 => 0x5b42e438818f2f8006a7edfb255316271fc7ca9ab7f9be52796bbd035d4236f602bae161
  | 7, 38 => 0xe07145020deaa40dc4353c2e7367801bbb31d9e4337ad5b6f837afd3f76eb7cb56ebb77b
  | 7, 39 => 0xdcdf783a5c5ecf8f11eba7b2c0633696ee11c190c877308ee487c42c63b106e31584a378
  | 7, 40 => 0xe8e496b8703570a251e78b5d0e0f45fb4d792bd8de173f15eccdb1781ab60a9b9278b06a
  | 7, 41 => 0xb6f33bb0b326635443218f423b9d2ec4877ebb5cca3d5eaf90bc5e705d00d7b3515caf4f
  | 7, 42 => 0xd83a00c51bb602e89e03192875cd5ecef37b54c2f616a035df1d18be15eebe2cd8471db8
  | 7, 43 => 0x4067d3c58675f0a3780368486064f77ac231d85739e80706bcbd8f88f5ca29e08efcb051
  | 7, 44 => 0xcdddbc182c26b3a7182890fd584bf5fa654f8897adf770310ef457dfdb7d311b9d3f6e57
  | 7, 45 => 0x31db4d5432badae789745c1e01131dbb7f81be624cc29676ff2b95352d71f43c08a0a257
  | 7, 46 => 0xc94f9c13dbf6672b7bbb9573829b6d3ee9e19f4cb40b51e999531321e7ef77b746e70f13
  | 7, 47 => 0xedd84b063c7667ca9e5b5879989b960cf662a797a9e43ce81bd98ac610d6b81ec8478feb
  | 7, 48 => 0x330479fe8d753eb961a1dd8af84f319b2266d20471c6ec442e86662181a23c58c15fa05e
  | 7, 49 => 0x8c18b1c6e316f17611d9eb0f76dc53c33e06be01822435ddb4bda528f7efbe0d86570378
  | 7, 50 => 0x316cf4ae828e9cd4e09f53f7d7ad10a3b89eb69ab4b6d08f3a30aef56e0dd4fe8ccb09a3
  | 7, 51 => 0x8a00d583b95ca879f2195c2384da42f8655f2146c3b90899bb9080366ca206be3c0ab92
  | 7, 52 => 0xb9770dc6ed619b5651b9ccb1d76d00448620996233ee8c419af7bcc23c16c55bd847b9b8
  | 7, 53 => 0x2f144866a08bc3605128eedd006b6dcef46454d737e11dd462e3b3e7044dc203277b550b
  | 7, 54 => 0xcae415c1128c4423ebc8de78787efdef5fa0b7847b21131eeafaae8c44422112c797d811
  | 7, 55 => 0xcbe28f776e110f90c0ae62776065b5c2fe55bbdbb01b7be30306b5034cb37915b178a3d2
  | 7, 56 => 0xccf532977c444e17b01ed3dd1b3d990fc206e601a238d035a956b6ba2bb0fbf991937561
  | 7, 57 => 0xf0163b9437427bcbb9ede978e57131bb2a660327b0f36ce9bb2fa4c4f2dd011dc17b806c
  | 7, 58 => 0x372d80c28b8a7b2ab6c8998877dbc6ff4978ea2d4ae7b31dd2879190e3d76b52f3c2fb84
  | 7, 59 => 0x9ef93695cc76ce87c1d89473f6ddfc6336b635144dda5ca5c712aeeb63aea57e7882f8ae
  | 7, 60 => 0xa1898ae9ecd163bf9b21bc16a9e4f60cdd8f2184766e08c7935fcb21946c7923218b4da3
  | 7, 61 => 0xdf90e17910d95f4d61bf49b4a583273b5784eecc8bdc65a9980d9b316453cb6da15ee5c4
  | 7, 62 => 0x376eafdd3b818f02b6ae60ac206cb97b2b32bac637dda3d95fdb9bbe7540c3d33178c811
  | 7, 63 => 0x1a4
  | 8, 0 => 0xf799bebeeba95eebf4f990fcff2eae0fd7f0f77c7e3f0c1eb3dfd6f73a2ebe7e6e68c783
  | 8, 1 => 0xf979fcfcdfc7dfadf0f5847dbeefa960cdebf3fb7ec1108fd70783eb7afe3edeafc3ce6a
  | 8, 2 => 0xfa7bff1f0cd60f65eff76b2ebf208f3487fafa7cfddf6fc7d7f3f0fb1ab65effb99bdfeb
  | 8, 3 => 0xf7fc3e043fb7ebabd62f66b93f0d915fd7f7c1f379bfaeb04759effaf5be8e8bafdbedee
  | 8, 4 => 0xfaf57e1eef8fd3dc11f9fc3f3f4f97bfdde7f7846ebebf8fbbe9fa08e6beff5c1fbbddf6
  | 8, 5 => 0x890f93fafa1abe9f5033a3f05808dd7e5ebf9f279ba02bfbf35f1337d2ebc9fc66bcff5
  | 8, 6 => 0x37c00def08f9fddf1c1e83ece8c1fd2ea66cd3a307e7eaf5be1f2bae83cfefbadd70775
  | 8, 7 => 0xc1faf07ed28fbff5f6e4e83ee63f77279ba02f5d7dbf02bfbf3583f8f27dbebfb963e5d5
  | 8, 8 => 0xfd047adc9eafbbcfeef77c3f383d919b65f0fc15fcf83e6eb1d1f7ea847edc908847cfd6
  | 8, 9 => 0x357df9be7fafcfdb83d0047f375f6fd00dee31e8365efeb5d793d5f717bcfedf87c307ef
  | 8, 10 => 0xf87c0b1e7fbfbfe7eef6fcdd1f0f9fd307b2fbfc423f4f5fdb41f9fafb6ebd5037c3ec6a
  | 8, 11 => 0xf975be7f5eafcbf1e7f7fc3f411f3e0fcfb2f8f5741f8bafbbe5f0d97c7abd5ba847f3b2
  | 8, 12 => 0xf9fdf9383337bbe9e7f966b4183baeb3e3ebfc947f3f3f3ec823d6e4dd7ddfafaecbe26a
  | 8, 13 => 0xf719bcfedf87c0af83f9847dff4eae6823eec1f9febf108f2423f9f91abddf6f3f9cd463
  | 8, 14 => 0x2be6bddeec1fc3ea11f6febef9ac184707a0e6fbc23f2fc847cff6c1f9fe1edf3febeff7
  | 8, 15 => 0xfc947ebcdd0727cff3bafebabfacd7c3ed83357bb9bb2f7fc4afd5bae6bedf0fbe0cbded
  | 8, 16 => 0xd67bb92e8f9fc2ebebf9e6bdff6c1dd423f1
  | 9, 0 => 0xd61a822e8d61a9d1ac351ab58e8d6045d0e8746b358e8356b1d1ac74045d0e8743a0d5ac
  | 9, 1 => 0xd5acd61ab586a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 5 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 8 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 9 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 10 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 11 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 12 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 124 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 124 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 168 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 241 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 241 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 317 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 317 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 99 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 99 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 11 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (1123709473779234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129122__k11_aux

theorem PEqualNP.Outside.V_meta_129122__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1123709473779234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1123709473779234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129122__k11_aux.upper, PEqualNP.Outside.V_meta_129122__k11_aux.lower⟩
