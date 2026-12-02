import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128166__k11_aux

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

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff0f0f00ff0f0f00ff0f0f00ff0f0f00ff0f0f00ff0f0f00ff0f0f00ff0f0f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xcccccccc77777777cccccccc77777777cccccccc77777777cccccccc77777777
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xcccccccc0f0f0f0fcccccccc0f0f0f0fcccccccc0f0f0f0fcccccccc0f0f0f0f
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7777070777770707777707077777070777770707777707077777070777770707
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc777777cc777777cc777777cc777777cc777777cc777777cc777777cc777777
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccff0f0fccff0f0fccff0f0fccff0f0fccff0f0fccff0f0fccff0f0fccff0f0f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xcccccccc07070707cccccccc07070707cccccccc07070707cccccccc07070707
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x7777cccc777777777777cccc777777777777cccc777777777777cccc77777777
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xffffccccffff0f0fffffccccffff0f0fffffccccffff0f0fffffccccffff0f0f
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccffccccccffffffccffccccccffffffccffccccccffffffccffccccccffffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff000000ff0f0f00ff000000ff0f0f00ff000000ff0f0f00ff000000ff0f0f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xcc770707cc770707cc770707cc770707cc770707cc770707cc770707cc770707
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x7777cccc777707077777cccc777707077777cccc777707077777cccc77770707
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc77cccccc777777cc77cccccc777777cc77cccccc777777cc77cccccc777777
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccffccccccff0f0fccffccccccff0f0fccffccccccff0f0fccffccccccff0f0f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcc77cccccc770707cc77cccccc770707cc77cccccc770707cc77cccccc770707
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(4, 0), (4, 20), (12, 8), (24, 8), (24, 16), (28, 20)]
def r1sG : List Nat := [4, 4, 12, 24, 24, 28]
def r2sG : List Nat := [0, 20, 8, 8, 16, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [30907054424064]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xce42335988f3a05863f010e44947a2ab1b62bd97155cb7fb
  | 4, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888880844000000202020310011000000888c444000202020200110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3a86b13529a84e166883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff863c1f89c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc8074c3728b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 5 := S_28.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (3, 35), (32, 34), (33, 35)]
def r1sG : List Nat := [32, 3, 33, 3, 3, 32, 33]
def r2sG : List Nat := [0, 1, 1, 2, 35, 34, 35]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3f0904ed
  | 3, 0 => 0xfdd58100f5c548dda048987536d64f1e1f74f14905f836e5
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500000005300000003a0000000a00000000ff0000000ac0000000cf00000000c00000008
  | 0, 1 => 0x800000008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x128312731253156325433123
  | 4, 0, 0 => 0x1253
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4396f1afe6b29a
  | 0, 1 => 0x1a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x521eb0fede3870
  | 0, 1 => 0x50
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (6, 2), (6, 38), (32, 34), (36, 38)]
def r1sG : List Nat := [4, 32, 6, 6, 32, 36]
def r2sG : List Nat := [0, 0, 2, 38, 34, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000000028000000284400000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38a3c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 4 := S_38.noCircuit

def isoMv_56 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_56 : Lower dom_56 roots_56 goal_56 5 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

namespace S_23
def pairsG : List (Nat × Nat) := [(4, 0), (3, 1), (5, 1), (3, 2), (6, 2), (4, 20), (5, 21), (6, 22), (19, 17), (19, 18), (23, 21), (23, 22)]
def r1sG : List Nat := [4, 3, 5, 3, 6, 4, 5, 6, 19, 19, 23, 23]
def r2sG : List Nat := [0, 1, 1, 2, 2, 20, 21, 22, 17, 18, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x38fdb5aa
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00ccaa00aaff0000f000f0880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9af4ef00cf5f0a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa98546fe0ce0000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (24, 8), (11, 9), (25, 9), (11, 10), (11, 27), (24, 16), (19, 17), (25, 17), (19, 18), (19, 27), (24, 26), (25, 27)]
def r1sG : List Nat := [3, 3, 24, 11, 25, 11, 11, 24, 19, 25, 19, 19, 24, 25]
def r2sG : List Nat := [1, 2, 8, 9, 9, 10, 27, 16, 17, 17, 18, 27, 26, 27]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x26081a72
  | 3, 0 => 0xcf99d911c7c9a6afa43d789978b93d4e2c59b58e056efd13
  | 4, 0 => 0xfe59022bc0b3abc7a43d78999d277db14a5e9c7539a061352543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080800f0f0fc0c0c0c5050505a0a0a0a3030303f000000c080808
  | 0, 1 => 0xf0ff0f0000f000f00f0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x815315731533536315431323
  | 4, 0, 0 => 0xa9324a957401533a9534a1534953b4a9544
  | 5, 0, 0 => 0xa9534
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x35acd6b35ad084bdef294ca50d6b
  | 0, 1 => 0x1aff94cbf3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa1007bff1894a6ad6439de103840
  | 0, 1 => 0xfffc0e1f3b59
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 24, 26)] (by decide +kernel) (by decide +kernel) low_28

theorem low_39 : Lower dom_39 roots_39 goal_39 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_35

namespace S_51
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (3, 35), (19, 17), (19, 18), (32, 34), (32, 48), (33, 35), (33, 49), (51, 35), (51, 49), (51, 50)]
def r1sG : List Nat := [32, 3, 33, 3, 3, 19, 19, 32, 32, 33, 33, 51, 51, 51]
def r2sG : List Nat := [0, 1, 1, 2, 35, 17, 18, 34, 48, 35, 49, 35, 49, 50]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcb1cef5fb2bdb6ec23b5dc0470a2852
  | 4, 0 => 0xf6f188c5e30b714dd6f10ce6c5df4773b2508c7eb18ccb36a0f48bed983bd00a8a71200f7b86ee167316d6a0621d603f61cab86f59bdf02d4de376ad4d67b11941107ce12ce8441f
  | 5, 0 => 0xe49a92e5d90fca06cc3cd03aa20b34f19e9958d19e4f78d67edf20c857b2db942e5ade292368236318e3986409463f3009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f8000800080008a0000000a000aa000a000a000a3000300030003f0000000f000fc000c000c000c5000500050005
  | 0, 1 => 0xc000c000000004000400040004e000e000e000eb000b000b000b7000700070007a000a00080008f000f00000000f0000000f0000
  | 0, 2 => 0xc000c00080008f000f000a000aa000a00000000f000f000c000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x104c62094c441988203
  | 4, 0, 0 => 0x4a1834404074920314821e444a02e44a0034488244404c744a1a644a02c44a02b44a02a44a0c34008243410674104874
  | 4, 0, 1 => 0x4a26444a1e64
  | 5, 0, 0 => 0x104a02450250132010121d1280900a04a08344a02f22c928091528090ca943424502501022501245528090ea9404835
  | 6, 0, 0 => 0x4a0244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1eb87ae1ebe7e1e1787ae1e8181
  | 0, 1 => 0xe000000f9fbfff1e17e7efe17860
  | 0, 2 => 0xe1ebffff813fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bca105099e36549f56fab621c9
  | 0, 1 => 0xaa420c8fbf9f37d7bde10fe43560
  | 0, 2 => 0xaa43fb67843fd8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 16
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8e2cfc84
  | 4, 0 => 0xf15dcd35e93708cee48ad369bd24869cb6e75c00ad55f64682ae15676e05d3606af2637f50f2b75a3bb6269229c5ac2a23ad7a031f36c27516da8037077cdff9
  | 5, 0 => 0xdc4a32a19c3a668177ee626874635c274b5405dd4ae3d7b6459eb59a4213af5929c5ac2a26366b080dda68c0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61008020028400108000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x713821688611
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55000000550000, 4, 20)] (by decide +kernel) (by decide +kernel) low_38

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 24, 26)] (by decide +kernel) (by decide +kernel) low_56

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 0, 4)] (by decide +kernel) (by decide +kernel) low_56

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 0), (3, 1), (5, 1), (3, 2), (6, 2), (4, 20), (5, 21), (6, 22), (12, 8), (24, 8), (11, 9), (13, 9), (25, 9), (11, 10), (14, 10), (11, 27), (14, 30), (15, 31), (24, 16), (19, 17), (25, 17), (19, 18), (19, 27), (28, 20), (23, 21), (29, 21), (23, 22), (23, 31), (24, 26), (25, 27), (28, 30), (29, 31)]
def r1sG : List Nat := [4, 3, 5, 3, 6, 4, 5, 6, 12, 24, 11, 13, 25, 11, 14, 11, 14, 15, 24, 19, 25, 19, 19, 28, 23, 29, 23, 23, 24, 25, 28, 29]
def r2sG : List Nat := [0, 1, 1, 2, 2, 20, 21, 22, 8, 8, 9, 9, 9, 10, 10, 27, 30, 31, 16, 17, 17, 18, 27, 20, 21, 21, 22, 31, 26, 27, 30, 31]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 23
  | 5 => 179
  | 6 => 164
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4f6dee89
  | 3, 0 => 0xf1ec8d7a31ddd503
  | 4, 0 => 0xfb083729f928b943e934d271e14ea843e0bcc4dbd77f43a8ce655870cdcec924b31f3a78a9e1b945a33c8637863cceea78dad00976544fd965c6e9d263d505d0636b0006589f44875228253c39b426091b27a4d8104f55db053cefcb
  | 5, 0 => 0x5b7ac67b5b2329bf5b11817c5acadd275a9a798d5a1aeb5d5902576058dbdd6457e68d8a56cf502955539aff51e7c38651a243e14eb590ae4d87b32a4d39a74d495763b9491dd7f4427033684235583c41f0a53841b2d5c24182401c404dd0c63fe406063cc7a06e39ccab9437620b663710c55f35af4d643330342c3215589e30798bae2f97f2f22d6a692f2ceadaff2aafdfd8285a0b972791589621c9a6ad203054331fea28c71e1992e21dc848b91d1c39c61c3723c71b8521741ae126f519e0f13417371abf16f2d30012467ba31207c4e310ad91460f2a160b0e68765f0b5dfbeb095804cf08d8769f0883c348053cefcb0477ce3b040cdda20174bb57
  | 5, 1 => 0xc397abcec10406e5bba87392ba1b872db98a77a7b660c52bb5fabc6cb5c0b1dcb486cd9eb41bdfa3b418305eb381e644b258717dad6a8bd2ad2fb0a6acbd3b39a807a91b9fcbebc39f9c3f8d9eca27e89e7c1c0b9abc938f98b3bfd59864c19997d245f292daf8669190bb509171d5de8d3ce1ba8a96755488c33ac888533a1d869fe1c3867e5540863a44c285b1064883adf59c8070fc6a7f95d5887d40d40d7c499c9e7a6a1eb87874fdbd76661e667658545575611ce674525d397368a1d6730c1b6b720b9365712c9d857028f3f86c86a9b56c239bb36bd51a626b21246d65463a1e653d6e03651bb0fc64ff95c9623f7186623a5b1f5be8f3495b8117fa
  | 5, 2 => 0xfc6c2e48fba7c70dfa4be1b4fa1c357efa053d5ff8373a24f6f65b19f333b5c6f2565b18f10e6081f0deb44bef071369ee028182eaa7fc35ea594295e9f63493e99be4efe728020ae5632a44e5166b45e46cd8a6e415909ee31006e3e2245801e0caebfce00cf3ffde5d0b4fde2deb8dddafe9e9dd05ebcfdbd8ea12d8e41a5cd89d7607d781021fd553785cd4f06a5ad34f66c9ced2532ace0a3caacc4b5582cc1e6727cb0729c6cb031d2cc656344ec5b05e42c594d1f7c51bba08c49d9a88c41e0c58c3de5023c3a697c8
  | 6, 0 => 0x63f4caac62f7203662c36fa261b03f6d619fc9316011f9b35e2e0e305ab7497958c267945010c3af4fb414b64f6731104e94281c49a52f424975830c492843f7466e51174556a6e944686d62428d03544188c1e53fe406063fd137863f4a3df73f1826db3c94afaa3c2e7e8139ccab943693b653355995d3346fb8d330b117c62e71161b2d87391b2cde55712c4f21532bfe5f4f27b9bfe125bdec562596a2ea2515df972311a02020f514d61fe940211e7c3eae1e69702e1e2ba0b81e2551cb1b2ce852151f25271302018512b3f5a8117a9c78105d5473097674750974d4bb0963a5f50752e6ef0728aace06271e19042f0bce01d992f200dfd255001d64ce
  | 6, 1 => 0xc13b0927bb6d5d4fbaa62ab4ba91efa4b833ffb7b7fd87f4b60215c3b58372c9b41bdfa3b331484eb18612b9b1546e71b066581eaf19960baade5e70aacb8ff0a9e72701a99b710ca8c42078a18c6593a0a9a5cea096d74e9ee863539e13164a9d7cd1db9d5a4f729d0fb10899c05aac97d8addb95aae22094d59517906efd648bf0f6238b2aac9d87e5e866867e55408508766b839f2b3c7f95d5887dad93bd7d40d40d7d2e058d7cab4ef27a66340b7a04c1c179f17db178a547bc76bb625776585455764585d5748073fd7308fdf9712a8d656f7226a56f67c6896c6f13c16c22d0496b17bd386add4a6469abef5a67a584b965463a1e65168de864ff95c9
  | 6, 2 => 0xfed8b612fe97d72efe96cb13fd9f3052fc8b13baf8373a24f7eebdabf7af5776f4e7e3c8f414322bf178adaaf1063df3eebf4699eea19148ee9983a6ed7865d0ec4ef7f4ea902df2e743f508e5647722e5514195e20eb7c4e05b7550dc962f48dc45315adb6fe451d6950074d55cb1a2d4876499d36f260fced2532ace52c4facd39c9f0cba2ea2cc4ba6a74c18f363b
  | 7, 0 => 0xf178adaaea902df2e39fa026d5d7a2ceceef2316b98e8086b41bdfa3aade5e70aacb8ff0a78f0814974979bd92b4184b7dae4e1262f72036599be9b22c356191258c480e1f16380d14e17f6b09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffaaaaaaaacccccccc8888f8f8cc8888880000f0f0ff000000cc88f8f8
  | 0, 1 => 0xffff0f0f0f0ff000f0f000fff0f0fffff0f0ffff0000ff00f000cc88c888
  | 0, 2 => 0xffaaaaaaff000f0f33333333ff00f0f0ff0000fff0f0f0f088888888ff00ff00
  | 0, 3 => 0xff88888800ff00ffff00ffffffffff00fffcf0f0fff0f0f0fff0000055555555
  | 0, 4 => 0xffaafaaaf0fff0f0ccccddddffff000fababababff00cc00ff00ff0f00000f0f
  | 0, 5 => 0xaaaabbbb00ff00f00000fff0fffa000000ff0ffffcfc00000000ff00a0a0f0f0
  | 0, 6 => 0xc0c0f0f0fffffff0fffc0000ccccfffffffaf0f0ff00ff33ff00aa0000ff0000
  | 0, 7 => 0xff00fa00aabbaabb000fffff00555555ccddccddff00fc00000f0f0ffafa0000
  | 0, 8 => 0xffaaffaa00330033000000ffffffaaaaffaa000000ff00cc00ff00aaff00ff55
  | 0, 9 => 0xffffffccaaaafffffcfcfcfc03030303ffffccccffcccccc00005555ffffffaa
  | 0, 10 => 0x550055fafafafafffcfffcfff0fff0ffccffccfffffafafffafffafffffcfc
  | 0, 11 => 0xf000f0000333305050505ffcc0000f0f0ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x802
  | 3, 0, 0 => 0x85086041823
  | 4, 0, 0 => 0x16288084024818f41628083414582864144018e40218a824281430f42648286402148824201420f4140418e402342864141430c4162848840a18382402143024
  | 4, 0, 1 => 0x214c0242e0428242804286414502864204818f41628803414402844
  | 5, 0, 0 => 0x48409050ca288120a8d458a4414328b021430f5148428640a28d100c55451f02482a9a32402865161431e1ea742861c3d4e010a18728a364028650004286048680850c3d4c902418aa89241430f5
  | 5, 0, 1 => 0x141431e40a28e920a614e920a447a9c0248291502a89050ca40286520948050ca07a8a0214c0e544482861ea28b810a39400a02481a0b149c805514982863ca2cc900a1945102494328a0a6071e5
  | 5, 0, 2 => 0x14746850ca042861e094e920c547a850c78782538049062aa740920a1956102414328a2014882516402861ea28f902415451d2414328a02143205141430e0ea2c805303d458a0a195a9a201430f5
  | 5, 0, 3 => 0x14c42861ca28905221d45120a61828a2014c20516742861ea705810a1945170248aa8a20482af516290850ca2c5090a4545100c54128a241432e514413050ca409050cb54517201472900a4470f5
  | 5, 0, 4 => 0x162808530a40934223d458a2e042a8a2418a8752014c0f04a2c5053079458a1218aa8b149c4855144828660a28d010a6145332014328a201432052018a8e1ea284920a614c920a18f28a64482865
  | 5, 0, 5 => 0x145c8122aa049050c3d4c902414c28b20e02865141488e3ca749050ca549050c787a8b1404286502482981ea5c0920a3d48056e187ab61424286516282863ca482983c3d451d0a1872b520482865
  | 5, 0, 6 => 0x2e409051ea282861cc145010c54728b145c805516402911ea2c53a0a1945062a38f28a3a482915149828660a28d100a6149050c1c7a9d0a18782516242861ea28085223945010a19ca8b14143075
  | 5, 0, 7 => 0x144029140a042861c3d48120a19ea850c38f0f5140490578a288050ce558920a187a8a2049d865145c09206a409050c3d45010a18128b2018a8f5142428640a28e920c5545050c78128b14c42865
  | 5, 0, 8 => 0x16282913ca289050d054e920a187a8a3404291502e09050ca290920a19450924148a8a804828651629f850ca291050c39458a3a14328a20482be53a482981ea700920a6145120a4582901a1430f5
  | 5, 0, 9 => 0x2482911ea402981c3d45905414328a34043155145c81206a68c810a1945092418aa9d1a1430f5241489e1ea2c5050cb9451024d08a8b14042915144831560a288062a8145100a6012900a447825
  | 5, 0, 10 => 0x2483151ea402861e81458a12143281241434552418a9e1ea28905301d458a0a19828b14043155324090522a2c5090a61624320482a900c54782516283153ca400850c0945102415e28a24143425
  | 5, 0, 11 => 0x28e850c09451a20148a920a1980f5
  | 6, 0, 0 => 0x16288120c5585120a18f3060028b9024154010241488f515280920a198510021430e6002c5100a4545100a1871e638288120a4585102414349614415120a19858a2048291690288120a19a20a8e40905614409050d198812681430f6
  | 6, 0, 1 => 0x14482863c3d8510241489e620482ce0c3d884d241430f600280850c3940102418a8f56c288120a1985100a18782600282861c79458a2134286600298920a194510241434c6002c5100c554e0a2048315614748120a19a58a201430e6
  | 6, 0, 2 => 0xa42c5100a1985c414402866151c8050c3985102418a9e615448120a19800b201430f538409050c3d85192048286615288120a198590241430f6a02c5100a19800a3a482865382c5100a198501241430f614400920a45a78a20482866
  | 6, 0, 3 => 0x20482863c3d8510241430f615349050c7985102414320616288010a198553201430e600289062a79458a201431e61440905303d800a0248291596291120a19800a2014c0e588409050c3d85102414330614400920c55800a241489e5
  | 6, 0, 4 => 0x2c5050c794e0a241431e6151c8562415858a241431e615548120a19800a34042865172c5100a19800a1248286514680920a19851024d0286620049050c3d85019a48286615508120a45800a2414330500280920c55400a20143205
  | 6, 0, 5 => 0x88280920a19800a44482865145c0920a198001241430f588289050c798858241430f600482863c3d451d241430f6002c5010a194e0a0248286615508120c55aa192048286614409050d5d858a0248286696409050c3d80100a187825
  | 6, 0, 6 => 0x40905303d48120a187a961441c120a19854320482866002c5100a614e0a204829868e409050c3daa10241430f614402861c3d858a204829860028d100a19451a2048286614409059c19858a8e402866162aa100a19801920482865
  | 6, 0, 7 => 0x21589050c3da20a62482866a4288120a19a990241430f600288052239458a2158286696280920a1985172048286600409050c3d4e90241430f66c2c5100a19858aa6402866a0288120a19a58a241431e6002c5100a194e0a20482866
  | 6, 0, 8 => 0x38288050c3985592048286600289053079458a20242866151c0920a1985540248286614409062a3d8547241431e615509050c7985102414345600749050c3d401c0248286500288062a39451002482986144090530798510241488f6
  | 6, 0, 9 => 0x289050c1d400b14242865154c0920a198556241431e616284920a19a20a201430e600280920a194553241431e616288050c3d80100a1870f51442c120a19858a2014320614409050d69800a241431e500280920a61400a2e049055
  | 6, 0, 10 => 0x15508120a618501ac48286614409050d718510241435b6
  | 7, 0, 0 => 0x88288120a198010241430f5002c5100a194e0a2048286616288120a1985109a48286600288120c55400a2048291514409050c3d800a201430e51442b120a1985532048286600288120a19400a20482985151c8120a19855420482866
  | 7, 0, 1 => 0xa0248286500289050c79658a2048286614400920a198510241431e6
  | 8, 0, 0 => 0xa20482865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 18
  | 3 => 25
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
  | 0, 0 => 0xd6bedffaf7abc4e0d6be49a0d6bedff0d6aa40a000349f5f29412000d6bedff
  | 0, 1 => 0x3edff307cb60ac28349f50d6b49f5ffff5bf5fffc1200f2975b000d6be40a
  | 0, 2 => 0xfffebe4ef294b60af2941b65f2975bf5f29412ffcf8349f50d6aa40af297ff00
  | 0, 3 => 0xfffeb60a0d6800fff297ffffffffff00ffff5bf5ff975bf5ff941200508543b1
  | 0, 4 => 0xffffff4ecfeb49f50d6be5bbfffc120abf7ebe4ef297f600f297ff0a0000a40a
  | 0, 5 => 0xaf7abd6f0d6800f50003edf5fffc12000d68a4ffcfe800000003ed008f0349f5
  | 0, 6 => 0xd0349f5fffffff5fffc12000d6bedffffff5bf5f297ff65f296be000d680000
  | 0, 7 => 0xf297ff00af7abc6f006bedff000141b10d6be4bbf297ff000068a40aeff81000
  | 0, 8 => 0xffffff4e00000065000000fffffebe4efffc12000d68009a0d68004ef297ffb1
  | 0, 9 => 0xffffff9aaf7bfdffcfebedff30141200fffff69afffff69a000141b1ffffff4e
  | 0, 10 => 0xb1effbfdffffffffffff97fff5ffffff9affffffffffffffffffffffff
  | 0, 11 => 0x68000a0000096510040200fffc1200cf83edff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7bc7fffab5a9c46fc63e098a8428000f843800000000000f8438000f8438000
  | 0, 1 => 0x7f1f307cff1fc803000007bc00e0ffff80e0ffff80e0f8438000f8438000
  | 0, 2 => 0xfb5b9c46f843ff1f039c1f67f8438000f843801fcf8300e0a8428000f843ff00
  | 0, 3 => 0xf843800007bc00fff843ff1fffffffe0ffe380e0ffc380e0ffc380e054a563b9
  | 0, 4 => 0xfb5b9c46cfbf00e0fc63e399ffff80ffab5e9f47f843e000f843ff1f00007f1f
  | 0, 5 => 0xab5a9f4707bc00e000007f00ffdb80e007bc7fffffe380e000007f008b020040
  | 0, 6 => 0xcc030080ffffffe0ffe380e0fc63ff9fffdb80e0f843ff07f8439c0007bc00e0
  | 0, 7 => 0xf8439c00abde9c67003c7f1f04a463b9fce7e0b9f843e000003c7f1fefdb80e0
  | 0, 8 => 0xfb5bff46039c00670000001fffff9ce6fb5b804007bc00f807bc00e6f843ff19
  | 0, 9 => 0xfffffff8ab5aff5fffe3e0f8001c1f07ffffe0f8fc63e09800006319ffffffe6
  | 0, 10 => 0x4a400b9efdb9ce6ffe3fff8ffc3ffe0fc63ff98ffff9ce6ffdbffe6ffffe0f8
  | 0, 11 => 0x3c001f00001f0710246319fc638080cf837fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
  | 3 => 1
  | 4 => 22
  | 5 => 256
  | 6 => 270
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa4e92857
  | 4, 0 => 0xfe30c361f33ea936f1c39408ec474718ebe6235dea762495d6e05924caa654929c130bdd835aa92f803355e27a18f99e7848431f752c0f316e138a7d6c340c974d95fa0e4bb71d4532911e8c292bf8f21e1992e2003d233f
  | 5, 0 => 0x48795b6a443d9fe342c00ffa3b1a8e763a8e0deb3a57398339e4e70e386104b3364724a532fc675632f3ca5830cddae53027f42e2ea0f0322e5e9d892da2906d2bfe5f4f2bd1dff52af7648b27b9bfe1279059b2272383b226b54792251dbc0c251c71012515df97249b183d24650f3a23f5fad821a9b33f20f514d6203b03fa1f16380d1e7c3eae1e664bec1e33f1491dee001f1d85073f1d0d7b201be03ad919de0db719909b9416c05c3414e17f6b14e0de4e1447860c137692ce1302018512b3f5a812a81bdc118ce9e011029f640fd2868e0ef46d2c0dc07dda0caec5ce0ac37a5009ec53e70976747508beeedb0871e9ba05f03954025dc5c701ed996f
  | 5, 1 => 0x83e9b24f821ec34081b3d79c80f5f3fb80e69f6b7f8d2adb7dae4e127d1454b37b74059e7a848cb5798e1992797721737848431f783eca5c76fc77b476bb6257738b5d7d71bb95cb6fb6b53e6f7226a56e2aa8ec6d2c644c6c6f13c16a286d796940274268b818d96889a6ed68543292684073cb6742293466feb18365168de864b9078c64884f5963cac735635df01d62d17301627a8a1361f7e644616bb2da612db62360f5265c5f02f2985e2e0e305ca738435b920a5b5b0f668c5ae1d54659b5a0c4599be9b2563ebc31554f6acd550d7fce54c10e1553f9558e51e589275010c3af4faf070a4f8e5b594c4c3df54bb71d454a8c55734a417902492843f7
  | 5, 2 => 0xcaf4af09ca9dc61bc952aa70c8f2a55fc85eee53c41d47bcc3aea3edc305114ec23e8e72c20f4b08c1e36d3bc0d32909c09b0426be1c3974bcc62435bb751c4dbb534a35ba9d01ceb5213178b359241ab3429a87b2379b1ab1873cb2b0b0bd70af7e9e68aeac0b6cae8e567cab79c12bab5356c6ab00695baade5e70a9e72701a8116798a7680dc9a6f4c566a4c16ef3a46ad70ea2f9515ba2082316a0a9a5ce9d4005eb9d0fb1089b83edc099bbd028955267ba94d72f749492f514940284b892b4184b928bb10091b85fb7910d2cf7906efd648ea5022f8e15e7548c5e27708c1936e08c14e6878b99ae418b2aac9d8acfdfff88c0f0ca8651d5e684c7e0ed
  | 5, 3 => 0xfec88cdbfc8b13bafc881907fbbb80b2f9dc02ccf9b4d14ff8d1ea54f6902fc2f489cb05f34a97d4f1e96a9cf178adaaf076dd32f0370f67eea19148ee97cd85ee388e89ed033c7becc6ab02eb976c2aea902df2ea843b23ea688cbce9c6b5abe9c2c2a2e87fd4e2e7bfa2fae743f508e6eb30bde6992cd1e5647722e3ef5f7de3965bc3e36f5627e21e3cfae1b5bac1e05b7550e0561f62df58fe0ade7bf76add5bab9edc4995cfdb59c1c8db5681bcdb35bd42dacfbdf2da9cd3f2d96d9faad9652b0ad64de4f4d631175bd4268c8ad3b4543ad396e601d3229a7cd32203add2f64c5ad2af35c1d233fd7bd16aa219d0dce8c6ce52c4facbc6b609cb4b7dc3
  | 6, 0 => 0x3f63e2d23b1e5a1b3623390134b0cb8f3414ebf133d80d6532d3405c328c56873216e1eb2e0794482d2c60c42c3561912c0bd98a2b00d0ed29bbdef92995bf2928ff012d28af08f3266f74b7258c480e24daf21d22f1cff8227960cb221681752200a8ef21c6893b21a8620b202fbf561f16380d1e50a10f1e3bac671e29e5df1c27b8bd1b9d70ea1b578f6c1826968b162a946a14e17f6b1495c9761463a74f13f52d3d13195c25129dfe45113bf8670fbbc75d0df3a9c50d59fc0a0ca0bf240b26261c0ae759fb0ade54420a03e2b509e2bbbd0953e59e090f6918090d6eb4083a5e550713412c05f03954055409fa03732ac5019d2ee6004cc024002ac174
  | 6, 1 => 0x7b72526d788001d4776eabe0770f4e3f75ff193a75294717736c0bfb720130e670300e636f92c96d6f89a1c16f367d346e312aad6d5a53076be43cfb6ad94e7569478eab687ad1c26782717166bb1336656abff2648bc13a62446dd56237c0246029e0ea5f84236f5c34cd135b4f406c5ab570fb599be9b258e6f25c58af97845809953c57f58c9057647bd9573d806456c7e66c569c8b90564c93565606e48855e50f0854c10e1553d5a2c953d11bc953b9c92352b9fb64522a38b651c075565193853b50ce08e54fa971294f6aa5084c6898454c67d2ee4c17dab44ad7f59e47dfadaf47bdfd5c472e25f743e3189343932059432b17124237b62b41011a4f
  | 6, 2 => 0xaf59c7e4ade2fa2fad70886eabf7e5b9ab95585aaa4f73efa9f20c42a9b34021a86bf23ea84eabcda7efdf20a7b7f99da78f0814a2ce3168a25fa3a0a252f922a15198b3a1454acba0d53b089ff48b659fd341cf9f9ebb499f5f58909eb86ca49dcd98c69d4bf3ff9bc8334f992a284c9922226d989ce8d7974979bd9643c06395f1bcf5954642499398e02492b4184b92a26699901814768fd54a878f9570a78f5b40ab8d14c11b8ce78f538c461a4b8bf7695e8acd779689c5664c894af979887f5fa987cc21bc86b042d186981ddb863508a884245e13840e858a82dce69480abcf997f5dffb97f2d989a7f162ddf7dae4e127d809bfb7cfbddfb7cc1fbe4
  | 6, 3 => 0xf2c3a399f29234f3f1e8a254f16c2f4cf14c2e50f08c5b7cef4bcd50ed2257f0ecfb3426eba9b53beba23326eb523aecea4f2e78e9a3dbc4e5c07ab4e4063d6fe39fa026e269044ae264b1f3e214b9b9e1b5bac1e0ea08dedfbc71a7de666465de17f42addf615bedc6c9a6dd96ae784d8f0e129d8d3f1efd8534a6bd8344ba8d5d7a2ced33acc35d1cf2b62ceef2316cb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9c36c46c9b67325c5261936c3e14ac6c078f1f2bfe4b3a3bf55ea1abce62531bc0693beb9e3b15eb9ac9224b98e8086b799c159b762f0afb6ae09a1b53566ecb534a195b4e4a95bb4cb79e7b34c7e7bb32f8d75b2b1ba1eb1ed5575
  | 6, 4 => 0xffd187deffbd0d8effae031bfc65aecbfa9d9133fa7302c7f9818a2df93d6d4cf62828bdf609668af5e18fc2f51082ecf414f67ff40ad7a8
  | 7, 0 => 0xe269044ac3e14ac6b762f0af9dcd98c68fd54a877f5dffb9569c8b90564c935634b0cb8f21a8620b202fbf561e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x408818000000840c006499040000000401020000001080000000184000000014200000004010000000640818000000000c000010220200000061030000007081800000184040000000004000000210100000000000000031440c0000014206000000a101000006408000000038400006400c40000320402000002464100000c800880000809904000000000001000000208100000210404006401c40144404c8300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x410892240867084223144400c41
  | 5, 0 => 0xb5499c3255a8af68d6919c8871460b13dcd62d41
  | 5, 1 => 0x85e8b8c04424b4cbbdf35c26caae6c5e66e146f9
  | 5, 2 => 0x7223158aed642b25c9a28bc9bcbe56bd2d126e0d
  | 5, 3 => 0x5d2025ded57452a5c5eae2af1145718be3764882
  | 5, 4 => 0xe456c6b20e9c6b56304e23d645908b856a2cc584
  | 5, 5 => 0x5c097d54508d6dd1624c7db781557358a4ab91f3
  | 5, 6 => 0x5bc4f68a31adb5595ef28c1d668a9aa88515c652
  | 5, 7 => 0x1458629056556518ad422584a8c62a1295763222
  | 6, 0 => 0x23896b5a2c21084212d6a91d6b59efb5d71f46cd
  | 6, 1 => 0x7da36b1197b3c96279f55ac849db19b66d6b4c84
  | 6, 2 => 0x21084fbdfa23ed123e22b45ef9ef728788f7b898
  | 6, 3 => 0xb114db1142112347d9f195acfb59f7b3deda3d50
  | 6, 4 => 0xb7884b12d6c90967daf625a31b108d79236b12c4
  | 6, 5 => 0xb65ceb5aa427aa47d984891e42123423c84ad9eb
  | 6, 6 => 0x891f1d3e9ad466b7b88f8be1bb12d39e30b8b224
  | 6, 7 => 0x7de9120acd6354a5cad623def7c44f912c4b4a1b
  | 6, 8 => 0x8fb1096cbde4212d7
  | 7, 0 => 0xf7d89623df6b5884
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 179 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 179 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 164 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 164 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_55
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (3, 1), (5, 1), (33, 1), (3, 2), (6, 2), (3, 35), (4, 20), (5, 21), (6, 22), (6, 38), (7, 39), (19, 17), (19, 18), (23, 21), (23, 22), (32, 34), (32, 48), (33, 35), (33, 49), (51, 35), (36, 38), (36, 52), (37, 39), (37, 53), (55, 39), (51, 49), (51, 50), (55, 53), (55, 54)]
def r1sG : List Nat := [4, 32, 3, 5, 33, 3, 6, 3, 4, 5, 6, 6, 7, 19, 19, 23, 23, 32, 32, 33, 33, 51, 36, 36, 37, 37, 55, 51, 51, 55, 55]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 35, 20, 21, 22, 38, 39, 17, 18, 21, 22, 34, 48, 35, 49, 35, 38, 52, 39, 53, 39, 49, 50, 53, 54]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 3
  | 4 => 27
  | 5 => 185
  | 6 => 154
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb12ee02c60659c6f2db1f9d8
  | 4, 0 => 0xfee3c91dfa1983a2ef703036eebd7b50e4e88ff6e3aba1e7cfbbcf90cbfb1df6bf75c772ae1a8560aa33b8d4a9503fe5941f4c398e69f02c6e6920486acbec416969539b58556bbd554b65e539f3c1723533a699312c96e13062f3af2a8e11e7225407fd1e4d738e078c2800
  | 5, 0 => 0x6881ad916839872865bfba14648bec4a641ca379620637bb603a1e255d5310f55c2ed42f5b5def365b08c6b1595391c259153b9358ee06dd57266b7f571641f855b1e8f65308937c525c26044f81e8c74b3ddb8f4a14969847e87ee44764c782474baa2a46e5557141c4dbad408e99ce3da0ac6f3c72644139819357378c7198360ce7e334d058a3328675e532763f7d3196b603306b4e8b2f2dc3282e664dd62bcad2352a491e692a2599b627646614255c8b7624509fab242293fe233f0d5322f0795f225c3ca21c3667b419b006e7168310c0158fabd91400122913478ea810d7a64f109eab7a0fb3e2230ee284900e2b181e0c36b5150a216ae605bc60ce
  | 5, 1 => 0xa979c3aaa94abf2fa680ae8ba658ce6aa644f84ba488c34ba222d0129d4649799cc5a4e49ae07ba09a025641996f95479903ec7598c4dacb97e7985d97bd7b72971f3fd5956c00ba917273a590740b838fdec7848fc79e0b8f731eb28e860bee8e69f02c8c46f8e98b6017ef8ad22d788a95bec2885206a2884c4fe387a8aa638454678582e88f8a82de64e882b6a4b1822b93ff8197f3e57eef005c7e1e4a0f7e17dca07db2a13d7d87a4fc7d60bf3e7bbd7f7e7a96aa5f79fa049d79bcdff6797f5874794d97257860846176a4cd23741bb7dc7335e43e72975bbc6f680dc36f138e6a6dea83326dad713c6d9dff646d6cc1456c575f2b6c060c7268ed5663
  | 5, 2 => 0xfc71f176fbfb31fcfbbee269fba6b2a3f7e9e132f7e8a1c5f6fbfcc4f6238078f3fbe359f3b8e359ee038626ed65a81dec91d81eeba9bf5deb0059c9eaa184d5e9e6352ee9964166e8ff4a37e7f1136fe79e3ee7e5812b16e11a4d03e085f5a2dc5a322adbee8958db7df5f2db35c1fbd818a8f8d7f8c811d7ed64cbd7897f40d4faf237d36f6b70d1f94e44cfa1ef83cd794b4bca934746c920c52dc71eaee0c6756f43c660574ec5dd3c84c5c901cbc4bbbb15bfd304d0be998af3bc45524bbc1e0939bb5cb50eb753c3beb381bcf7b2fb3da0b2f2e2c4b14602bdaf4377c3ae84b06e
  | 6, 0 => 0x6e01e2966de3f2776ce40a3a6beba39968111a2b66643a2463f25c0d63069edd602887c15d68cb145acf0d6c5a3bd4ed5a196e55586c8e4e566a035456438df5551d18f7521bda9b4dd5ab314ba430484a1274d94973cb5a474baa2a459eca2344a985df416dcc4a37e28eb7355327d8336d847a31d366d831bc4a532f7892332c3804e72b4844bd2afc17e62666bb4725cd91e924180a9522afdb2821ce839f216887d11fa74d851b3fc826172ed1721617511115e8606f14a6b2341415403f137deabc126eb69912030dc70fa80a5c0e4c0b730e0d4c800d9e03af0d92181f0cb0f0eb09fa3b3c03b87a4d02524f2000d1709f00a7cbb5007a1d53005678fc
  | 6, 1 => 0xd9d115ebd84aa7b3d3806238d32be2dfcf4fe8d5cf4cdcd6cdd1ffe1ca9ba222ca6598e4c344fe42c1d0a0cdc16b656ac14286f8be4f6e8cbd1cf6b4b7ac7854b437223bb2fb3da0b14e5d99b0102358ac3a71beab07f9e6aa84bb06a9e3bd20a912d827a8e3ff79a890ca05a8507eb3a6a2efcea57c9232a52812d9a2e56dfaa27b84a8a087219f9d71095a9adf2fac996aad23959d67d59519b07393679564917273a5904b9e868f028b4c8e4382bf8b41233889842cd8884c4fe387ac8133869f6fdc83576d2e82112b268202ddc9802b286e7fb17ead7f13f05c7e36a1b87d4fb6c17c89c1b179d197a0792c266a75a9ceb274c71c5271e3c8566fae85ca
  | 6, 2 => 0xff88b495fc89f3b2fbdd863afbd5cfe7fb295814fad0d691fa7716b0f6aba6f1f4fec6eaf4129f92f31e5a74f1a37d7feff69d78ee25ecbeed3e7367ea871bfcea7a8dd5e9a5e9c5e6ac928ee4ffb287e2e69821e1a21740df8e4819de650322dd1e0fa6db7df5f2
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269bf98b147a3f876e6902df2c46fce627c6e21827567d0cec255bbd1f44bfce4de44608fe23ed5279039ccfebc2932dee327b801ee2352f7d611927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xee00ee00000000cc00cc00cc00ccff000000ff000fcc00cc0000000088008800880088ff00ff000000008800cc008800c80000ff000000f0
  | 0, 1 => 0xf000f000f000f0990099009900990000ff000000ffaa00ff00aa00faff00ff00ff0000aa00aa00aa00aaff00ff00f000f0ff000000ff0000
  | 0, 2 => 0x3300330033003355005500550055ff00ff00ff00f0ff00cc00000000aa000000aa000aff00ff00f800f8ff000000f00000000000000f000f
  | 0, 3 => 0xff00f000ff00f044004400440044cc00cc0033003377007700770077aa00aa00550055ff00cc00ff000000000000ff00ffcc00cc00cc0000
  | 0, 4 => 0xff00ff00330033aa00aa00bb00bbff00ff00880088aa00bb00aa00bb000000000000fff800f800f800f8cc00cc00cc0088cc00cc00880088
  | 0, 5 => 0xff00ff00aa00aaaa00aa00000000cc00cc00c000c00000330000003333003300000000ee00ee00ee00eebb00bb00bb00bb55005500440044
  | 0, 6 => 0xaa00aa00880088ff00fc00ff00f0ff000000ff00ffff00cc00ff00ccfc00fc00fc00f00000000000000f00000000cc00ccfc00fc00f000f0
  | 0, 7 => 0x3300330022002233003300770077f300f300f000f0aa008800aa0088bb00bb00aa00aa22002200220022ff00ff00cc00cc00000000550055
  | 0, 8 => 0xff00ff00ff00ccf500f500f000f0050005000f000fff00ff00fa00faaa00aa00a000a0cc00cc00dd00ddff00ff00fc00fcfc00fc00f800f8
  | 0, 9 => 0x1100110011001100000000330033ee00ee00aa00aacc00cc00c800c855004400550044ff003300ff0033030003000f000f07000700070007
  | 0, 10 => 0xaa00aaee00ee00cc00ccff00aa00ff00aaff00ff00ff00aaff00ee00ff00eeff00ff00ee00eeaa00aa00a800a8fa00fa00f000f0
  | 0, 11 => 0x55005500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5080cc203006080803
  | 4, 0, 0 => 0x428b8040418b004041430a42a202034125040340414313404143034242020341244203410101904042078e4121018d404186004161430a41220383404181804
  | 4, 0, 1 => 0xa1820a404145174103ce8a41220c03404143164122021c4103c31b4126840340c2801940c1050042a20c034
  | 5, 0, 0 => 0x42078648a20786386545881e18f289342030a5122030a46a541080c0d4108440cba881e8051951e28b8d32a0840f4229411a103c1a821e8050d5047c4162ea0840f385d440f0c78ca821e18f0d5
  | 5, 0, 1 => 0x2a2c4062ca207a92e65490210185282103cc035120840652a087a92e35410844101a823e2031e5042078650a25388145d44220c0cca82103c21c516207a014a7c4062c6541081e1932a5103c2035
  | 5, 0, 2 => 0x122030a62a084300c5944821058baaf103d02e52a2c40a2ea08422145d448210b41a82103c1ac5042078652a2c40f525d41081e0d5a8904215035000830a0082440630294f88145cca823e2100a5
  | 5, 0, 3 => 0x122031632a08430145d4136101852b5103c316512083161aa0840f0e0d44220c28ca881e0cb9951209a0806a0840f400d4588661852a5103c20a5047c4292ea087832e3544880c10b28210185325
  | 5, 0, 4 => 0x421e8a2ea2410a2e3541081ef0ba82103dd975043c2031aa0840f52e944821018f28b103c19751e1818d32a08286144144822218b2b9103cc0a5103c32e70a24404145d41081edcba821018b105
  | 5, 0, 5 => 0x42202014a20304144144822228ba881e18b235103c33732a08f88065d41081e29fa821028b905121820a1aa2440a2e6541081e29f2820a2030a5120842014a2c4880c5941300c286ab5103c5175
  | 5, 0, 6 => 0x880840686a0840f842941081e80528b10c030a5041850d20a2c488145d44861434ca881e19e1950008286148e440f08dd608210b45289042031c5162078406ae440f085941081e18f289221820a5
  | 5, 0, 7 => 0x2a2c40606b1c40f302941088c18b28b101851054e2078a56a2c40f42294a821018b28904214975047c40406a24106140141080c2a2a8222185105124430a32a084400c29440f145d1a9f10181995
  | 5, 0, 8 => 0x162079806a2410898294482100cba821e1948d5042078696a253880c29414a103c1a95101820a5042030a92a54108145d41080c0e4282103d4975002440406824404140d5c8f08286a8228207835
  | 5, 0, 9 => 0x122030332a0840f065d45881e194a881ea819956a2078606ae4f88082944820c0c6a82103e68356a3c30a46a54406148d57881eb8ba9510185195122030406a20786526541086618528210c03035
  | 5, 0, 10 => 0x682078332a2c4880c0d411f10194a8904203515120828614a2c40614c944821019ba881e58b995042030a90a08450145d41081e80b282103c1cf5043cb171aa241110c0d440f082a728210181905
  | 5, 0, 11 => 0x120420303516207962eae440f080d47862c34ca82103d48352a2031814a241080cf1440f0c0d1a82103cf175
  | 6, 0, 0 => 0x1208406145d8002101851050024406146541081ea851760420786080d8035103c30a5002410614354a8b042030a6000840f0cf1414a103c30a6002c40f0c0d5382103c30a6042078614e18009101820a54a0840f0c298002103c3375
  | 6, 0, 1 => 0x20786148d4134103c5176054c40f0c298134103c33c6103d5061465800b122030a504207cd0c29a902103c30a6043d506143581081e181996103c30a32c58009044430a504d040f0c5980023e2030358e0840f0c2985881e18c0a6
  | 6, 0, 2 => 0x42078a2ee98589042030a65e0840f0c598015042030a5047c42a0c299c881e1820a6000840f0ca541081e1948a6720840f145d9a081e18519616207aa0c2981081e1854f6720840f0cdd8039103c20a5160840f0c0d9c82103c3166
  | 6, 0, 3 => 0x4e0840f145d81081ea8303616e440f0c298155103c5176000840f2c5d41081e28b17600bc40f0cb95782103c5176a80840f0c29811a103c30a67220786146581081e18523600241080c0d448210185036720878614358002103d5035
  | 6, 0, 4 => 0x4207861479a209042030a6aa20786146581081f5830a60420786302981081e18b1767208f880c2980081e18b19500084500c29440f0c28b19600087862c3557881e185196052840f145d97821e1850d60009a081e0d448210185106
  | 6, 0, 5 => 0x8f880c594002103c31c55e08f880c2981081e182166042078614c58482101968a6042078614b180081e28b995000840f4029400b103c3165000878a2e35448210a830a616bc40f0c298134103c3036000840f0c7941081e1854e6
  | 6, 0, 6 => 0x103c30a335d8002103d497504207a9145d81081e10517604207862c65840f0c28b996042078a5c5d8482682030a6042078640298a89042030a68e2c40f0c29800210883035043c30a2e35800b103c5175003c30a1a655c82103c3036
  | 6, 0, 7 => 0x42078a065d85881e1820a6160840f145d810f0c28699604207862d61811f10185176007c406146541081e1949764a0840f0c0d84b9042030a6043c304143581081e28b9965e0840f0c0d8582103c31661620786145d80023e205175
  | 6, 0, 8 => 0x420786065d80081e181995103c30a066585881e185236000878606354482aa2030a6047c406082985881e18519600241080c594482101851665e0840f402984af042030a600545880c294002108830a504207862c798002103c1975
  | 6, 0, 9 => 0x1208406150d800210c030a50024108145d411f10185196042078a2eada089042030a604207aa0c598002103c20350420784140daa0b103c30a6
  | 7, 0, 0 => 0x4d040f0c2981081ea830a600241080c294002103c30350420786140d8582103c30a60420786146580023e2030a50420786082981081e1852e6002c40f0c2941081e1851760020786146540021e1850d5000840f145d4155103c30a6
  | 7, 0, 1 => 0x840f0c5941081e1851665e0840f0c299c82103c30a6
  | 8, 0, 0 => 0x2103c30a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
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
  | 0, 0 => 0xfe700021f087f393e10f0527c200000f843e149fff8004be10fe7203de1f5b
  | 0, 1 => 0xcf833e93f39fc69c1ef0fffffffffffffffc025fce7caf3fffcfadfc21e000
  | 0, 2 => 0x7bc06360318350ffffffadfc200000f843c149ffffffffe10c000000060a4
  | 0, 3 => 0xffc3fe9200003103e10018483de0f5bfe701aa3f0878000000fff6fc21e000
  | 0, 4 => 0xfffc0637fce7cef7ffff85b7ffff3bf00003fdbff87ffb7e10f8527c21f0a4
  | 0, 5 => 0xffffe57dfce00043e10ce2003de031b07bc0025fce7fbf3ffff9df80c60c42
  | 0, 6 => 0xfe73e169ff87fd27e10fff6fc21fce4ffc3fe9200000290000fe727fe19f49
  | 0, 7 => 0x7bc04340f783d6f3efcfadfc21f0a4ffffe57c0c600863ffffe7b00000d41
  | 0, 8 => 0xfffff9ed9f1e7d2c00330537ffffffffe732431f087f797fffffffffe1ffed
  | 0, 9 => 0x18c020600000c27f9cf95e7c21fce400001881ffff8c6c00f305b001e0012
  | 0, 10 => 0x3e559fce7f3d3f9cf95e7ffff2befe73fdf9fffffbfbf9cf95e7ff99f59
  | 0, 11 => 0xc60002
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfef4310155ad7383d4af3bfd56a18800a502101fff862002b50c40056a1880
  | 0, 1 => 0xcf833e0016b0460c2b50c7faf7aba9cffffff00bce2ca73fffcfc07a95e700
  | 0, 2 => 0x5529463f431d358ffffffc07ffe188054214439fffe7e03d4ac3800000607f
  | 0, 3 => 0xffabfe01410d3182ab55dcffad7ef7f5e72abc7fffffe00000f3bfd56b5c80
  | 0, 4 => 0xfffd773ebce2ce7ffff0c402f38b29f000000ff9fa67e02ab5ae40556a1880
  | 0, 5 => 0xfffd7538bce04202ab58e400000001f55280001fdeffbf17de59cfd0c74c60
  | 0, 6 => 0x5e702101fffffe03d4af3bfffffffe0efd7bf00000001fc000a23077eb9f80
  | 0, 7 => 0x55294438aa579dff7eacf802f38b2805f796538a8428873fffae7000014563
  | 0, 8 => 0xffffffc1df1e7c00803303fffffbf9c5e71250155ad778ffffeff077eb9f80
  | 0, 9 => 0x108020600028c7ffbd5d4e556b1c80a18e9ac1ea579c7c40a303f9816607f
  | 0, 10 => 0x14439fded7383fdefbce7fffff9cfffffff9fffffbf179c49406ff99f80
  | 0, 11 => 0x50c60800
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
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
  | 4 => 10
  | 5 => 204
  | 6 => 254
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc44a0f1e858d024b2f2e2c492846eb076eb2fef56a07a26437af9443da0ac6f103f0b2f0a79a18a
  | 5, 0 => 0x4a1ea4304973335c496c58ec4903e3ad473b325246a11f924124abbc3e6c27083c3a96843b5f2be339ccfebc39c73d8838ea86eb38758c22371b27c736659c79351c893f34e3a2ec34713970344df4d833a5c80d32f0807f30d2d2b9308582302f642e472c119451290cc8a427b801ee25e7a61c25c08f9e2352f7d62306d6c222eca31d22b2576921525ed02064bb391feb95931e11662f1df7328a1d22bc171cdd36261c1e72b11a333a9b1950d82d18b2a89417fdc64911927a611139ce92113740fb10f1d9f410e2bc3e0efcb8350e0d4c800dfcb2c70dd5e3160dbbaf710c8ccfdc0bcafb5f0a0c5a0005d6947305cde02704e2967000a7cbb5005678fc
  | 5, 1 => 0xa1881b80a09b08bca087219f9fa5f6299a593e53985e1f9894a93faf9443d19c944090cd9358715a902df2c48ec5aa2c8da016628b9791108b7d5d6b8a3b357b8a2101d6887a739f8733bd7186fc4d18864426f981c777078142bedd81288b3880d8602a7e5f0eb57de0bd8c7dc689e77b0cbde979ed0b5278af32877880c1f4782572427435eb8173e44530724f1af371e3c856711b7ef970580d2b6fce627c6f2dc20f6d1c9b2d6d156df96c025c7f6b3d15f66ac8b7f769a3460e67ba10b0662f2d756486db6d5f088e455cfe59045bd5140d5aedabc059083a8256131355518c533e4e3d67e64da67fce4d52b3b84bfce4de4ba430484b9690254b4210cc
  | 5, 2 => 0xf7d72b3af75bdc30ef6e0ce6ef53d941eeba17cfea2da5c6e793b512e59b5ebbe2be87ace2a6378ee17ca09de1626cf8e1046545e0f6b2cadf8e4819dd472ef5d9f00b22d9093dd6d5c9979fd580fe3ad3ce568bd3cdd285d3b39ee0d384820ad2a50ef6d297d6f4d25202dad09c4806cf7bd002ce5a8787cdcb7877cc9bca8ccc41f831cbf3bf33cad0e089c9144133c4d5eebac3b49ad1bf4f90b9bc713771ba76c079b880d532b59fecddb5460cc4b4274a73b2caeedeb0de8765af5dab68ad8f1344ad3aeffeabe267e9ab18e943aa65e48daa078c6ca9d27840a9c24977a9a815d2a8507eb3a67076efa5e2e6eba545cccda4556317a4239ac5a29c8779
  | 5, 3 => 0xff24d1c4fdb93c9ffd91439efc6186b5fc5d8be8fc115430fbc0e648fba42881faeff65cfabfc7acf9abb816f8585859
  | 6, 0 => 0x4ec72d034e181c254bf4a5ff49a9e39047cf14f8446534ef41df7fce40c6c3394006ddcd3d7cca673d22f5d73d08c2323c111c863c031f5736a95e29362910ed326207383135faf82eab9bbb2e91394b2b02e9f02aa13bac2a4c06a42a2078a22932dee329203369284bd6bb25dd97ca2182bb7620c6161320430dda1c0f70781b45420b183709d6180b7bd41760dd5a1641f76615f3423f15704800143b806813d1ffbe13a671bc12c3ee3b12bc9db91249c6e810aca41e1085cab80ffabc5e0fe011240deaccb50b0410e408c0a321066ea6de0625a084046f0bf603f2196303de457102faf5b502118249020b9a4601e5f4470176ab7100804d2600148c7e
  | 6, 1 => 0x7dc654b37dac210e7cd87af27be4219c7a847ae57a37419579ebcb4578d1490b783eeb3e7824b79974e14ff7744373fa73a32292739c8f0d7325903172c2b7ec704b57ba7036e84f6fbbb0286f7eb70a6f149ea96ed249926ebff4bb6ddf7d246d263ee76b56a6106b27052a6adaf0ae68c866b268c5bd2967d5ee4e67b154f3663d229665b74ec265b2af3a6553873964b2f19363cc237f62457c0661f5ebf2604d6a64604802476021dc625fd736de5f214d135f12804e5d0008a45c49072359a155e65996289b56da9a8256baafed568436f955bbd1f454cfd6d55496adee53a251f45382c91853083dc552dbc00752830b715246f9235159c67a4f3d47dc
  | 6, 2 => 0xbc5f6c20bc45387bbb3bf0bfba43f2f9ba154586b9c2216cb863c4dbb7d210b6b757434cb73d0fa7b4eee562b4d44326aff00714afbb20aca82ef62ba6bd2373a6a39eaca6560e16a633deb9a5e2e6eba542467ea479102da3ca28f5a3c9ec13a2beff40a13b8999a0dd3c66a0cea4a19ee141ed9eda41989e3895129c7df8559bb8b2829b079ca9997e9dea990c6155976a7321970ccded9553c75a942627f4941ee1eb92096e9e91f62c1390aa02728ffb421a8f79c49e8f1cbef18e9ebe7f8d251d198c2797c48bf49dec8bf2a1508a68fb878a3b609888dd23c7863cd907853a8cff84f7d11f84d010b884197fe581d0acf6811e803b8092c7077df95a5e
  | 6, 3 => 0xff793b59ff3c613eff1c5b1cfea998f5fc94d2c1fc39995ffab4a6aefa5cabccf91ff348f8c743faf4ee6581f365db08f1b86ad7f0ed9ce9f04556b9f0447a19efc3e183edb8bde4ed58a70cece08e9decb5009bec090fb3ebabc705eb919360e96d8581e8b9eea6e80e2744e55b1352e540dfade537f148e4ef2583e25e28a0e1f6ec58e114841ce0ba0062dfe6fcafde1e2226dc354279dbfaeb30db9b8107d8c06300d891550bd887ca38d3461684d2bf3f61d27f5c15d071de20ce7d3e72cd0e31adca278bb4ca21c25cc96cf5c9c8be71d0c635aae5c5933e73c53e9485c4a0223fc3b49ad1c1ead472c0aa4293be98f3a0bde63789
  | 7, 0 => 0xf150752eede69525d1cd36f1bef1a836ba2e0454a5e2e6eb9661eed3963660d182092a6e2659db28236d2b7b1249c6e80ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x48c9201000440620100324062010000006104000484020100000000040000000000000080e201000000000100000401020000040101000180e20100410c1201000000e104000280e20100324022010000002104000180a201001000e20100000000050014002201000004010400000c910400000c41010000000003003400a2010000004100003104020195048c930100000401000000000002002440e201
  | 1 => 0xc0101000008110100000c110100000c110400000851010000041101000000a10100000c51010000002101000000610100410c120400214402010000806201000080a20100304c0201003240e2010010440201000000a102000000610200314c4201000000210200000c8101000000e1010040085201003244020100400c52010010006201001000a20100000c91010024440204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x185103002081000
  | 5, 0 => 0x71164c3db31769961758a50c55405349140f38d30b289207
  | 5, 1 => 0x572601cc4473077c71cf08f7073073071de50529110c45d
  | 5, 2 => 0x1c404c29780d35b1d92a21c725a68930f8e24997025e1712
  | 5, 3 => 0x24a1df0982a730a5c73404a629908748094a01990c6875c2
  | 5, 4 => 0x26c7097a7459ad93c248a66a51f28930929f495317a59a0c
  | 5, 5 => 0x3b0c8a24c731330bcc64284c707b991ed31a2474ac1ca707
  | 5, 6 => 0x65231833360c9cc259
  | 6, 0 => 0x5679f51e1d4cdf7ddadcfd9a5da1c7d496979d9d0cd175ca
  | 6, 1 => 0x5a5793f55e7674e5a6529da1da65a5f4861d19d5ce0cd1a
  | 6, 2 => 0x5e168f0591fa55a5596b5719d7430cda71c79da1e1852577
  | 6, 3 => 0xf1ad5a71ad59d4cef41c84a768c9c86b41f5d371da3c7041
  | 6, 4 => 0x5596bb6a11da4b4652699d0c6b70749c754c6a764a878ddc
  | 6, 5 => 0xf4c2a168c69585a6975d99f41da6979c9877687dcc0475e1
  | 6, 6 => 0x31a69a1da64a709297d6731568c54c1da6993c71e7219859
  | 6, 7 => 0xdd7dc7259d5727c55a9e757d074575d5a54c1cc661681
  | 7, 0 => 0x1a5d75da5d75d75d769a5d7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 2 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 5 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 185 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 185 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (3, 35), (24, 8), (40, 8), (11, 9), (25, 9), (41, 9), (11, 10), (11, 27), (11, 43), (24, 16), (19, 17), (25, 17), (19, 18), (19, 27), (24, 26), (25, 27), (32, 34), (32, 48), (33, 35), (33, 49), (51, 35), (40, 42), (41, 43), (56, 48), (51, 49), (57, 49), (51, 50), (51, 59), (56, 58), (57, 59)]
def r1sG : List Nat := [32, 3, 33, 3, 3, 24, 40, 11, 25, 41, 11, 11, 11, 24, 19, 25, 19, 19, 24, 25, 32, 32, 33, 33, 51, 40, 41, 56, 51, 57, 51, 51, 56, 57]
def r2sG : List Nat := [0, 1, 1, 2, 35, 8, 8, 9, 9, 9, 10, 27, 43, 16, 17, 17, 18, 27, 26, 27, 34, 48, 35, 49, 35, 42, 43, 48, 49, 49, 50, 59, 58, 59]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 13
  | 6 => 30
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe3ac8f3dc6dca62caec7bfd4999b26b291715b7655d9ab8c4ed988dd3ab0163d3aab3fae14dac1cf0d84a7430544cb87053ff4f8
  | 6, 0 => 0xf95b34a3f9565e14dd36efa1dc3b20a1d0c84263d0c36bd4c72c658fbff5ee17bd4cc0b8bb78fa15a57b7dfea576a76f961dd6118b8e7110883e11d28587c4927b7480207a2f5a5a734caeea696d0a135cf4d252519c681a493f3d6244c40fa431a80ded2f4c6a262f4793971f67255c0fd568ce09310292
  | 7, 0 => 0xe4fac21bcf831c9dcf7e460ea967b5099d544d899374a8b27d6da2186ecbae435bafac8c38da78c010478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0fa0a0a0a0a0a0a0a808080808080808f000f000f000f00c0c0c0c0c0c0c0c5050505050505050000f0f00000f0f00000000f0f0f0f
  | 0, 1 => 0xa0a0b0b0a0a0b0b303030303030303f000f030f000f03000000000000f0ff0f0f0f00000000a0a0a0a0b0b0b0bf0f0f0f0f0f0000f0f00000f0f0000
  | 0, 2 => 0x30300000303000050500000505f0f0f0f0c0c0c0cf0f0f0f0a0a0a0af0f0f0f0f0f0c0c000000003030303f0f0c0c0f0f0c0cf000f050f000f05
  | 0, 3 => 0xf0f0a0a0f0f0a0a000000005050505f0f0f0f0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb41c665410ce62ad1019956820dea43382055a1a332a0e33315041958a820c4c55a08352a5071994832840a4188205
  | 6, 0, 0 => 0x5a083359809410ce54a08333180820ccc5aac83305a8b20cc164ad0433996820ccc69a50419980419820502c8670540820ca050208310166b4106665a083349a2820cc06
  | 6, 0, 1 => 0x2504195409410625d208330196820cd964ad0419592b4106264d504199b094106664d104199808219c0502c8328540b20c415c2d0419996820cd76
  | 7, 0, 0 => 0xb20cc1502d0419540b4106255c504199aab410666a2d0419997a4106660208330140b410ce50250419952b410666
  | 8, 0, 0 => 0xb410665
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | 8 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcb832ffeaf5cbdf9e3440d726b2e0cbfe03440d72690a34206101bc07b7c000ffdba
  | 0, 1 => 0xbdfef7f7f2efca365cbbf2ff9400001c9afffc00916f5cfffbefffff8d97f90fe120
  | 0, 2 => 0x1bc0091402300041fffcd7b7ffffbdfdfffffffffc000ca120fe43ff6eb2e3cbfe1
  | 0, 3 => 0x3fdcfffbe000108083ffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe18387fbeb5cadb96a15286043860e1fe0f1d7c70614a35246901d405ffc000fefef
  | 0, 1 => 0xad72b6fdc38a0e3e7e18387f9c000007effffc04042b5cafbf7fffffe043f8afe800
  | 0, 2 => 0xf9c02100469ffffc7063fffadb96ffffff0600000e3e7ffffff063861e1fe9
  | 0, 3 => 0x3fdeffb960001491a7fffffb96
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 5 => 103
  | 6 => 238
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x98f4c05b92949db78f46e5a38d03fbc28cff25338bc1a5577f2ae69e7daeae6a7bf9b5f87bf4df697b6cb92c7b67e29d73d27c66737de4b37059e40c6eecf4856ecbae4368a9946f68a4bde0650179d463f1e93963c0346f63bb5de0619488de5bafac8c5b8025f35b794efd5870f53354abd7a951cc390150b30cab5027bbbb4fd31e984fbfa50d4a55dd624681cc06460880754603a9e63d970af43d8a7e9e390d231e38da78c02e00b3b628ef8c3228eab5a3278d028727882bf8207dc55c200908151fc6872919e1e91519da406219308bb11917d1cb16e1e888124cf4e412481e550f350b180f0260ba0ec24c770db4d2390ba204d108f8d7720799491b
  | 5, 1 => 0xfc40dee3f630f00ff4d6245ef2fe56aff2f98020f228c9d0f223f341efecc45ee97dba26e4fac21be4945a26e42d541de4287d8ee3269c48da20fd11d91be07fcfef02f3cf831c9dcf7e460ecf539604cf4ebf75c6d8725ac6d5942dc6023270c3e5d254ba553c17ba506588b937cce5b599bd5db51c1c21b3b99276b16a7b05b165a476b15deeafb1591820ab4b065ba786c6709e7984d399c5d6cd
  | 6, 0 => 0x3aa3cb873a9ef4f83983e33f3971e5fd396d0f6e38c9eb16385ec8e537bc70d83793c208378eeb793746d54d36af15f8363a273634996d14348885fd3483af6e327d9acc2d33982b2d2ec19c2c72e1272c4877812b7939922b11d46e29dfe903295980a828ec0a70249d6108240c3dc12407673223ac983a213b33881f65d2121c311d641c30686f1c2d5a561c2b91e01c2883c71bc5544f1afd6b9b1a7060ed19c45e5415ba0beb1589951915862d3b1550288014ecd21f134e83c41036f8d60f0260ba0ed2da210e6d31dd0e310d2b0a8b09b909eaa88c097343b5090c8210070ab53706b977e606b4a15706a72c5f0620e99a04289bb002ba013b01747920
  | 6, 1 => 0x74c3f4f97493c4e073f2fc8a72aca5707025b56a7010d4096da414f96d380ad06b7b97566b26dd0e69e870ec69e39a5d686ed04f68420393672e3a69670f24d1670c46a466b03055641c84cb5fa23d215f90f1ee5f5742815f4ab62b5edd3ff35ebcee5f5e63dae35e6198e25dd5096c5dd032dd5d0e41fb5d06a59a5af908cd58550ce0564af92d5552ce9853f5649553f08e0653de039153660379523241d651cc39015194a126518fca9750fd74fb501b71054c2eb4744bc13e3c49ce25c8495a244b48d48d6a4638bc034446364143e5a6ea4370c8e142ab3da941a37f50408ebacf3f6479383f3aae6a3dee5dfb3de9876c3d5622633cfbeaba3c55fb05
  | 6, 2 => 0xc59e75ecc3c051f7c1a9de74c0b515ecc0022485bffd4df6bc5f363ebaebfd49b960281ab94e8442b8ac1506b3e83135b381f3c6b1857134b0895a51ac3238f6ac2d6267aa1a58f5a828d88ca745ba1ea5a38837a3fb27aaa3f04d9fa3954a7ca33f788ca30ad715a30732c0a2c94220a15648f7a0eb1e2ba01be792a01711039ddfe2209d1f6fec97f40e7b96f76f9596a54a32968af44e92e607d592cc13e3925c6e2e92590b099257979f921a1b99907948c58d6399e48d17cabe8be91fc38a001e738902944a87dd5a2f81729c498114018c809e43987f95e64c7f60166a7cf787ec7bb4d9f57bb003667aac864c795292f67710c42476717a45766ca3b6
  | 6, 3 => 0xff7f26a1fdd6de46fdd207b7fd61eb87fd1d9b12fb19a5faf9d48034f61500dbf497323bf33df63bf0e9bf22f0dd32ccf0dc2aa3f009d10feff65784ef6113a7ea01995be8c92918e63fe7e1e63c24d3e6374e44e50c3618e4f7b1d9e3671ea8e021f484dfc8d668df9b2bafddc13115dceac13fdc502ae6d9ec5d2dd6dc53aed6572792d57ca830d579ca03d50c53cbd3d117a3d33fcd0fd2dbdfc6d0b1d339ce10085dcc833fdfca1aedeac9263ea9c921681ac60e5da7
  | 7, 0 => 0xff8168a2ff13f26aebb17d13df9b2bafdd329d31bc640ccdbc5f363ebb341e12b5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf33d5622630f0260ba0d6ebd4708a582c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x301440000018410002008080002101000000020a03880192201003240220000000008000284040005081a040e2000301c4001232480080071000080e200200144000202880202649000000a1020010a20600018404000708100000003000802080000841000000000000e1040000c20600324408000000132406200
  | 1 => 0x2044080040880000c11020000c200001004000001080000c51000001c2000030440000648800000210200014200002144010a07100414c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5542c02cb2932d22d140f38834c2c82892071811440c2040
  | 5, 1 => 0x2c931d70500855565849b00c68719255960b4ca0d7057596
  | 5, 2 => 0x469265808355545075c85a0c96586e04df75c45078b784
  | 5, 3 => 0x1215e6580c3
  | 6, 0 => 0x1082482665578e79662170d715b5c12256e40871a25c88e2
  | 6, 1 => 0xaa9107197ac1aa92c106baa996aa652a25e49650471a5068
  | 6, 2 => 0x225ac10416c55eaa418ebac13019dba278c8b1604106b248
  | 6, 3 => 0x6d2020579552c82089c52c58c104c0639e7045b4821b048
  | 6, 4 => 0x955aa89a5781325325ad79a36d70649ed5dbb8822522daa9
  | 6, 5 => 0x7ab8ebaa9a65ac15c90816eaa5e5dbae512796221722575c
  | 6, 6 => 0x1572086c208ba832258eb2039e79058e39db05b15b22aa48
  | 6, 7 => 0xb482295e51480576e7a48
  | 7, 0 => 0x51456c10412051411571451575c5205205
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 4 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (6, 2), (4, 20), (6, 22), (6, 38), (12, 8), (24, 8), (40, 8), (14, 10), (14, 30), (14, 46), (24, 16), (28, 20), (24, 26), (28, 30), (32, 34), (32, 48), (36, 38), (36, 52), (40, 42), (44, 46), (56, 48), (60, 52), (56, 58), (60, 62)]
def r1sG : List Nat := [4, 32, 6, 4, 6, 6, 12, 24, 40, 14, 14, 14, 24, 28, 24, 28, 32, 32, 36, 36, 40, 44, 56, 60, 56, 60]
def r2sG : List Nat := [0, 0, 2, 20, 22, 38, 8, 8, 8, 10, 30, 46, 16, 20, 26, 30, 34, 48, 38, 52, 42, 46, 48, 52, 58, 62]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [66229402337280]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 3
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x750a50b820a1e5e0087e73df
  | 6, 0 => 0x90cbb5b285d3f3cd3a2c7bed1a3d9d91096e60aa
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0b5555555555554142aaaaaaaaaaa80005555000055550000aa00aa00aa00aa0141414141414141422222222222222220000000000005555
  | 0, 1 => 0x555500005555aa000000aa0000000154015401540156aaaa8282aaaa8285555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x843175654315432105
  | 6, 0, 0 => 0x5432158321c584b2158421a5894315
  | 7, 0, 0 => 0x843215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4c040bfffffffffc60bc0f080fc3ff02acae7d00038d0000e7d
  | 0, 1 => 0x3f0f7ff03c2000f003ffb3fbf7ff0102
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x440f1ffffc38ffff0e3caf418cc33f02acac38cd738d00003c7
  | 0, 1 => 0x350be7c031000cf303ffbbf0e3ff0820
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 1
  | 5 => 44
  | 6 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x393b5f22
  | 5, 0 => 0xff927f8eff015bc5fa80996ff4d1c4a8e621e282d6beda07cc0ede0ec9d5837dc6330426be5f1a95b6cffbabb563c73fb36758b0ac1fffb29e703c399c6f47389b50c2cb9719ef3193787a548e9d958c8da0ff5282a93d6d7e1b064c7b7659436a97b20161dcdb6558003a8041d2112e39162c75381f7f583701c58d31c95a62315481bf2d5e13cc22ae17d3226651e71ef03a2119ef1fa917b655ee1712e7310c99170a0a06927505785b5403fc2b6e
  | 6, 0 => 0xfd6d7d12f9219bcdf438b0cef15cd53eef945754e96adfead1229a47c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c0899408159b5298145bcac7d2307bf616ad6cd5f32b75e4a8681084a759e843ee011902957f7c720b8053b1a38d81412ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc00000010008410200014206000184080062881800811000000c20000000010000708180084100001922040002840800640818000a10000000000000000040064880404c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x12c4d60842109824ad4a1184941c262848218821
  | 5, 1 => 0x13c892c10a789cd
  | 6, 0 => 0xe2390e221c6528c8431a8725447218e5188e23
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (3, 1), (5, 1), (33, 1), (3, 2), (6, 2), (3, 35), (4, 20), (5, 21), (6, 22), (6, 38), (7, 39), (12, 8), (24, 8), (40, 8), (11, 9), (13, 9), (25, 9), (41, 9), (11, 10), (14, 10), (11, 27), (11, 43), (14, 30), (14, 46), (15, 31), (15, 47), (24, 16), (19, 17), (25, 17), (19, 18), (19, 27), (28, 20), (23, 21), (29, 21), (23, 22), (23, 31), (24, 26), (25, 27), (28, 30), (29, 31), (32, 34), (32, 48), (33, 35), (33, 49), (51, 35), (36, 38), (36, 52), (37, 39), (37, 53), (55, 39), (40, 42), (41, 43), (44, 46), (45, 47), (56, 48), (51, 49), (57, 49), (51, 50), (51, 59), (60, 52), (55, 53), (61, 53), (55, 54), (55, 63), (56, 58), (57, 59), (60, 62), (61, 63)]
def r1sG : List Nat := [4, 32, 3, 5, 33, 3, 6, 3, 4, 5, 6, 6, 7, 12, 24, 40, 11, 13, 25, 41, 11, 14, 11, 11, 14, 14, 15, 15, 24, 19, 25, 19, 19, 28, 23, 29, 23, 23, 24, 25, 28, 29, 32, 32, 33, 33, 51, 36, 36, 37, 37, 55, 40, 41, 44, 45, 56, 51, 57, 51, 51, 60, 55, 61, 55, 55, 56, 57, 60, 61]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 35, 20, 21, 22, 38, 39, 8, 8, 8, 9, 9, 9, 9, 10, 10, 27, 43, 30, 46, 31, 47, 16, 17, 17, 18, 27, 20, 21, 21, 22, 31, 26, 27, 30, 31, 34, 48, 35, 49, 35, 38, 52, 39, 53, 39, 42, 43, 46, 47, 48, 49, 49, 50, 59, 52, 53, 53, 54, 63, 58, 59, 62, 63]
def mpG : Nat := 0x3fffffffffffffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 34
  | 6 => 158
  | 7 => 175
  | 8 => 62
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeea574ac27523769
  | 4, 0 => 0xd2cd216192e283f57b565f415ffbe97e450cdea919eaad260fd7e499
  | 5, 0 => 0xfe1eaaa9f7e05304f3a651bfe6e6abcde3a632ffdabee9a5c884203cb266eeb2ac08a0eba11afeff9f35eb999e6bd0449c6489df991106817fd52ba17f4ec45a7716817876fcc9e26deed4fe6bf0324f5e32fb9f5d4c74f25b736bfd50962af84599d9454528fdb441852c3c3310ca1c2940dc2c26d149392573f9751f70ba5d1f4bfcd91c81363a
  | 6, 0 => 0x673f8a1f65e685e364937611645dbf7f616e82526144da0b613bdf09612ec81a6023be3a59100d8254761e8b5282eadc50a17daa4fa7be1f4c58a61e4a4ddfe949923e5e47e3e51e47b2c0c6472112ce468d23fb46894df54639e108454f99774258e2903f7e6b503d9667e83d06a4193ccd4c2b38a3f6c436fc219535018cb72cb1316f2ac9ae522a2503f3295cfb37276e9c68259e84272424d3112332bbf12214be321ef8baac1d0f87361c908f431a91ec9417aedbbe1736b10d135922ce11e4729611e26ce3110c79011044220f0f468fe50e2290360dbe47780d213aee0c61d2590bee2f370bb305480b231d290864694206997cdc04ad4590013f9ea6
  | 6, 1 => 0xcdb883f4cc7c8555cac6e6d1c9995479c6a9076bc28a9bcec080aedfbcf092d9bc8c52eebc22ab45b685e8b7b21745c0ab088d15aa84c811a852258aa773dac2a6ce8bd0a6820d49a5eccb7ea4182445a34fa5c2a32e50b2a2f84754a24f32cfa2480c04a069720c9f213bb79ebe460f9d8047299d096b9a992d258c9850d72a9588661295673724934c5163902e87dc8d37f1918b30bc2b8adc496589a4f9ec8960a3ea8639d39d85d6ddf583cd90ba7ebf85517cb38ef27bdfce387bc3af2d7bac5a4d7af52efb7ae39b0c7ae169ca7aca99fb78f5f2c278ef812a7725da8175a6017b739c148c71e73a1770ec42326fe897686ef9588569aa2b0567b69e24
  | 6, 2 => 0xfe96c2a9fded9a48fbd8b81df8d39dbaf8c21356f7ed9f9ef79eb6d8f6c03cf8f60babcbf43b938af3d68929f3c270caf299d0fdf293c168f0b1cd95efdce1a7ee22f84deba2e062eadf10e6e9e17ebce836f14be811667be69dfa87e37a365de283b555deb74ebede34394adca7e950d98b140dcf64d69c
  | 7, 0 => 0x565e9e0456159507557ff441548e85c3528bcf12524975c85142489f5104bfce4fcc0b1b4f930e3d4effd9ce4dc2f5fc4cc3be474b9330ee4a39300747cedfd146d4170343cbc12243a1de0c439c61584275019b423d3c4e41f4fcb941df7a513d22c32438f9f1d0389cdd6836aba623351fe3e434db8de2344a6165316fd1073151c7ed2df2d40c2ca106f22bdd37762b3c6c812a0d1f35296c5440293dc9d2284e8aef25e28e4b2212a5e51f14d9b71de8a87b1c04fcae1aa455cb1a9a0c7519045873137541d9126a37f91114e3260f44cae50d7aabe50d16ec7b0b9ea8320b79ecc50596429204c9649b02e770c8021284da01dfe0b3017ed56f00e24e89
  | 7, 1 => 0xab6c3fdba9e87709a9e53097a9321411a7320f7ea71b4b2aa6eaaadba61d02e8a608ea89a561f73da4f812cca4344350a319a0d0a2642b0fa1d831489eda651a9de95a219d258aa59a5ba5389914c46f980c812897d58bf5971dca5a9501c702928215f68d89f9518b7a0b718a94ea138a3238b6867282b485d1b7bf858177bb849e60708167be34812efbb87fcb0c4b7ec2ff147bf919a77bdfce387a76ac3e7a220b5179d5e1497492632172c7289e6d8b1a9a6d7b8cdc6d62655f6d5f6dd16baa2e646b924d1e68562498680887296741c01f641c2353633da973603fdd455fae57ee5c83831c5b45e9a95a5f46385915058f5890443357e5ad4857562a02
  | 7, 2 => 0xfdd88395fcbedbcdfab8a211f8d39dbaf8cfc7b4f7bad5e3f6eb9a52f6bd43b9f51729e8f4f0f076f34b22e2f0ca836feebccb9bebbeff6deb9e1ad9eac16d43e7729b76e7480676e41ee0bce3879866d4408ff7d3eac63ed3e6bbecd3571d07d2b65212d13f346bd0965caece361821cc1fbe20cbfd5241ca73a4a4c7f7b09dc1009540c0e8f7f2c0325228c023e7aabda44779bb35131db88ec8b7b7dcbc51b60faad9b52dea87b4367bb2b4265a72b27af886b0f3e942af104883
  | 8, 0 => 0xff0a3806fdf4a2a0f98cef47eb406b8fd2598addd15b5376c66c1ee5bdc06684bdbc8780bd15572dbb67b744b72db5ffb40dd47bb110084db01efd54aa014fa2a9536d8da811fe05a7de7870a7376a35a51431d79e05792c9bce994c8cac4f718c0b847c8afce0bc859d96c684fccbd1810644fc7a3e2a5c739f2b3971e3fb216d7b8cdc6ad5427667360e8c64c172456438425e633a63015c6ed33a5931249a573e8c8b567abd0f54aaa4ce5120ded95072fcc443876b2042de07433ed6aa253a842e2238b8fc733818317e2cbd25fd2c1c5b081df0a82316629d1213b478a21286570411f4d1ad0f970d4b0ad6bdf209213d8500f26ece
  | 9, 0 => 0xf9554771ba47a138b749d50ab03b1c5f69742fbe6356820c62a89ff7575aab963ef2c9303e51fe3b242a74e0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaaaaaaaaaa00ff000000ff0f0fffffffffffff0000cc88cccccc88c8c8ff00ffffff00f0f0cccccccccccc00008888888888888888
  | 0, 1 => 0xff00ff00ff00ff000000000000000f0fff00ffffff0000003333333333333333fffffffffffff0f0ff00ffffff00ffffffaaffffffaafafa5555555555555555
  | 0, 2 => 0xcccccccccccc33330000ffff0000f0f0ffff0000ffff0f0fffffffff00000000ff00ff33ff00ff33f0f0f0f0f0f0f0f0cccc3333cccc3333ffff0000ffff0000
  | 0, 3 => 0xffffffffffffccccaaaabbbbaaaabbbb0000ffff0000ffff4444444444444444fcfcfcfcfcfcf0f0cccccccccccc8888ff00ff00ff00ff0fbbbbbbbbbbbbbbbb
  | 0, 4 => 0xffffccccffffcccc33333333333300005555444455554444000000000000fffffffff0f0fffff0f0ff00ff00ff00ffffff00ffffff00ccccff00ffffff00aaaa
  | 0, 5 => 0xff00ff05ff00ff05ff00ff00ff00ff55000000000000333300000f0f00000f0f5555555555554444aaaaaaaaaaaaa8a80000333300003333aaaa8888aaaa8888
  | 0, 6 => 0xff003300ff0033ff00ff11ff00ff11cccc0000cccc0000ff00ff03ff00ff03ff00ff55ff00ff55ff00ff00ff00ff33ccccccccccccc0c0000000000000cccc
  | 0, 7 => 0x4444555544445555ccccccccccccffffaaaaababaaaaababff00ff00ff00ffccf3f3f3f3f3f3f0f0fffffffffffffcfcaaaaaaaaaaaa8888ccccccccccccc8c8
  | 0, 8 => 0x5555545455555454ffff0000ffffcccc00000000ccccffffffffffffffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaafffffffff3f3f0f0ffffffff33330000
  | 0, 9 => 0xffffaaaaffffaaaaffffeeeeffffeeeefffffcfcfffffcfc3333333333332222eeeeeeeeeeeeeeee888888888888aaaa8888bbbb8888bbbbccccccccccccdddd
  | 0, 10 => 0x11110000111100005555000055550000000000005555aaaaaaaaaaaafffff3f3f0f0f3f3f0f0fffffefefffffefeaaaaa8a8aaaaa8a8fffffafafffffafa
  | 0, 11 => 0xfcfcf0f0fcfcf0f00000cccc0000ccccffffffffffffeeee00000303000003030000050500000505bbbbaaaabbbbaaaafffffffffffffafaff00ffccff00ffcc
  | 0, 12 => 0xffffffffcccc00003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x202066080803
  | 4, 0, 0 => 0x41c0864080830c416280804082410740808380408083884081c3054
  | 5, 0, 0 => 0x161050710a1051b0e19420f0e00b2841448d0650854c870ca10a8f0e01420a2460628008083864203c9170ca107871059420d241c028b141c0865085478710a509922219480f0200728b08343865
  | 5, 0, 1 => 0x82890018a2c20a0c314221241c328414480805082890818a110120e19420f0c30b28b080838653e289010ca10a8f0c314a0f2444f28b0828380508283861ca2c7810075420d24186284144839c5
  | 5, 0, 2 => 0x20d241c428414483985
  | 6, 0, 0 => 0x84078710398584203c3aa6283c9110ca58a13241861d628409920ea185a7203c0866161080f341980141e48886508407920099880f24683246288c80f0e958a10264839e6088c80f341985842088386620889070091822320883866
  | 6, 0, 1 => 0x8417120e19858f0e0431d62828907387580041a483865161080f0e71880f241ce246203c9010cb58a101e1cc2c6088c80f0e718a101e0062c608407920ead85901e1c4246203cd870c9182101e483a5646407871091821044483806
  | 6, 0, 2 => 0x83c91818758210321c30e6164078700918a2320d0386628407923c318a10664830c608419120e198584203d8806464078700918a0f241cf1d6288c798187582101e1c00e616407870cc1800b203c0805288c82f0e198a10144840c6
  | 6, 0, 3 => 0x741080f6219880f241dca46283c9074a758a1014483986161080f7019820f246831d616108190e198210444830c6284051200318a120e19b9d62841b120e1988222418624628409920e21859f203c0866289c7926a798fa3203c0866
  | 6, 0, 4 => 0x28289081875820f241ce1d620f09070c918a0f24d4f29600105120e214584203c40c608407bb0e19880f2420624608409920e198223203c40c6161078710758a101e6062c6083cd870c758a231e1ce1d6288c8130e198584203c3b96
  | 6, 0, 5 => 0x164078618918a101e49f8c608547870c3991901e186246283c91e18758584203c080608407861839880f24f80246203c9010091820a241c0866088c80f0201820f0e18e8e6203c93e0cc18a23203c3bd628409920e198a1026483806
  | 6, 0, 6 => 0x28289001875880f241cc24600105120e014584203c00c608407920f0d8f8f240431d6088c80f0e618a101e1ce2c6203c900189182101e483c2608289070c318223203c00c6830080f0c3185841e1c01d6002c20a0e1942101e49f006
  | 6, 0, 7 => 0x8407929019820f242061d6203c3810c398a10264830c608407bb0c318a13241c31d6288c78818758f8414483866288c80f0f1da30f241c3246742c80f02198a101448c0c628289073075880f24186456161080f0e61a20414483866
  | 6, 0, 8 => 0x88c80f30318a231e1cc1d6084079284318a231e0061d6161078618758584203c3a8608411120e21880f241d4246288c80f0e798a10144839c6289c7922219820f240401d6203c90794918a101e483c96208890710918a272649a866
  | 6, 0, 9 => 0x8407920d318a1324d43296083c90730758a101e4839e6282891818758590441c3246083c9001875820a252c3866161080f3031880f24606246284078818b18004144830c508407920e799190441c3246
  | 7, 0, 0 => 0x289c7920ea0eb8008411120e198014202890700c2c24f203c38679e407920e1923844e407920e21ca4e1e483863ae5080a241c30c729351901e186384203c9061899c010444838648c002101e48c0c600507920e60eb141e4830c3aa5ca234e4078710e5080f241d4297
  | 7, 0, 1 => 0x88c80f0e043380282890710758a234e4078700e2c227203c3867002c2101e1c4327203c9070c91c0101e4838848c002101e6c386600511901e1ce300088c80f0e218a101f2c38658e00a101e1862c6005080f241d2b4408407923419ca4da0407870ce002101e48d066
  | 7, 0, 2 => 0x203c907a8192384203c93e0e19c0141e483a83ac00a101f4c30c6008c80f0e192314203c90710a5ca5246407870ce1080f241c32d7001080f0e187314203c9081875c227203c90700e2c2101e1c0867203c93e0e1923901e483810c91c004203c90738c00a23203c3d16
  | 7, 0, 3 => 0x2c2101e1c0344203c9070c91c2101e483d40ce0080f241c024688111901e1c339414483861875ca27204c9070ce00223203c380600507923030eb0b08407870c31cf84203c90710e407920e18624728407920c32b384203c9070d55c223203c38618e005901e1c3246
  | 7, 0, 4 => 0x93c80f2418639f203c9070c91ca101e483983ae7c223203c386708407920e194b94203c9001875ca10144a5870ce00a10144830c6288e7901e1863803e4079202198a23203c38652e5138f241c41d700505120e00eb14a08c80f0c31c5c408407870ce10822241c3247
  | 7, 0, 5 => 0x52c120e18eb14203c9070d5dc0141e4839c3ac50813241c329700107920e20eb04203c9071091c014204c9070cc511a7203c30c73e1080f241c0380288c80f10318004203c90772c00a231e1c41d6089c80f24043394203c9070ca5c59f08407870ce5080f241c0297
  | 7, 0, 6 => 0x5118f0e00eb0016107870c758584203c38648e2c2101e1c30e7001080f240403149a8c80f0f45ca231e1c30c3ae111901e1c324729351901e1c43901e4838648c1cf84203c90772f64584203c3867083c9070218eb844e407920c31c004203c90818c5138f241c01d7
  | 7, 0, 7 => 0x88107920e18eb94144a5870c75c0041e483803ac00a23203c3986161080f961c3384203c9070091c014144830c3ac00a101e1c42c6000020a241c32901e4a5870c91c014464078018c00584203c30c6083c9070c30eb80203c90618918223203e5870ce00223203c30c6
  | 7, 0, 8 => 0x3e1080f241863944e3c9350ca5cf841e483863ae127101e483867288d3901e1d43949a8c80f0e01ca101e4830c52e5278f241861d708407920e193394203c9181875c004203c90730c511ce203c3867283c9070c754bc408407920c31c004203c90018c7c2101e480867
  | 7, 0, 9 => 0x511901e1d4314203c9073875c014202890710c005901e1c0866010080f2418633a161080f0e19ca101e4839e0ce511901e1c35c7289c7920c30eb80283c90818758014203c38058c511901e1c35b7289c80f241cf3844e407920ea1c014203c95a18c5080f0e1862c7
  | 7, 0, 10 => 0x283c90018758a101e4839e52e10792961c31d7005080f241cf30028419920e1980041e4830c3ac00a23203cc0c6001080f241d435d08407920e19c2101e4830c48e513901e483a57161080f0ec43394463e5870c75c014463c30c3ac00a0f24d43296
  | 8, 0, 0 => 0x289c80f241c329800513901e4838070000a101e4839c600113901e48386700002101e48388600511a7203c38670000a23203c388600127901e483867005080f241c01d700513901e4838870000a101448386600511cf203c386728407920e1861d80052823203c38670000a101e48c0c60050792961c31d7
  | 8, 0, 1 => 0x507920e18ede700527901e4830c7005080f241c3297005278f241c31d72840792961c31d801102101e483867005080f241861d700002101e483806001080f241c30c70000a0a241c31d60000a23203c38060000584203c3866000080f241c32460000223203c386600511901e1c30c7001080f241c0867
  | 8, 0, 2 => 0xa0f241c01d6000020f241c31d600507920e1861d700511901f2c3867005080f24186607001080f241c32470000a23203c30c60000a231e1c31d629393901e48386800513901e4830c70000a101e4840c60000a101f7c3866005138f241c31d70000a0f241c41d6293a7901e483868007c2101e483867
  | 8, 0, 3 => 0x5080f241c35670000a0f241861d6289e7901e483868005080f241c41d700513901e483a870000a101e1c32c600527101e48386700526a3203c386700030901e4838660000a271e49a8660000a101e4839860000a101e4800c6001080f252c386700002101e4830c6
  | 9, 0, 0 => 0x28407920ed43394203c94b0e19c014203c90618c00a0f241c31d6005080f241c030008407920e198a101e4838618e00a23203c3866289c80f241c338028407920e218a4f203c9070ce5080f241c31d7
  | 10, 0, 0 => 0xa101e483866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd682100d6bfc47392bdeae72bdecdf12bc0d682100d683440293ffffffffff00cc0120d682100d6bfc47393ca5f7bfca5f2eff5b0d682100d68000000035a084035acd110a4
  | 0, 1 => 0xf297c00f297fff800000000000000d100a4f297deff294033004bca5f7bfca500ee31bfffffffffffcbbfd6fca5f7bfca5ffffffffffffffffffffffffd421518d421320ed43
  | 0, 2 => 0xd682100d680088c24000f7bc000f2abf5bfffc210fffc3550293ffffffc0000088012f297deff297fff8c6f3e0cf833e0f223f490d6bfff0d6802a8c6ffff0843fff0044000
  | 0, 3 => 0xfffffffffffff773dabdefffebdecdfb3bf0003def0003feefffc00000000003200c40cfeb3f0cfebc88fd2435a084035acd110a4f297c00f297fff8293ffffffffffcdff3bf
  | 0, 4 => 0xfffc210fffffd57393ca5f7bfca500cc01250840005084c8131000000000000ff33fedffff3f0ffffc99fd27ca5f003ca5fffffedf297deff297ff773dbca5f7bfca5cdfd2be
  | 0, 5 => 0xf297c03f297fff800bca5f003ca5fffed41000000000000088c24000303c0000d980b650854635084c83310abdeae72bdecdf12bc0003def000002a8c6ebde0842bdecd510a4
  | 0, 6 => 0xd683ff0d680000c6fca5f18fca5fffe1030d682100d680000003ca5f03fca5fffe012f297c63f297fffb50fca5f003ca5fffe3090d682100d6bc8071000000000000ff11ce4
  | 0, 7 => 0x14630000c82b50c35a084035aff33fedaf7af9faf7b37e4afbca5f003ca5ffffce4ff97fefff97cbbfd6ffffffffffffffffffaf7ab9caf7b37442d035a084035aff11ce4
  | 0, 8 => 0x50850605084c81b507fff0843fffff55ce400000000d6bfccffb7ffffffffffcdfd2beaf7ab9caf7b37ccef7ffffffffffcdfd2befffffffff97cbbfd6ffffffffca500cc012
  | 0, 9 => 0xfffeb9cffff37d4af3fffae73ffffff5efcffff3f0fffffddffb7ca5f7bfca500ec21aaf7ab9caf7bffc7bf035a084035acd312ac0d6bfff0d6b36ecefc35a084035aff13de5
  | 0, 10 => 0x14630000002840c000518c000320ad4300000000000c80b506bdeae72bdefff3ffdff973e0ff97c99fd27fffeff3ffffff7ffdaf7a390af7b35c4ab3fffeff3ffffff7ffd
  | 0, 11 => 0xcfeb3f0cfebc88fd240000000000ff11ce4ffffffffffffff7bf8000303c000008801200004030000002000bfffae73fffcdf52bcffffffffffffffffffca5f003ca5ffffce4
  | 0, 12 => 0xfffffff0d68022004bca50003ca50044000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc63eb5fc63fc07382ad6ae72ad6ccf129c07bc14a07bc0ff9dfffffffffffffc01f80f843eb5f843f006203e10fad7e10fc01880fc63eb5fc63f007202a10aa52a10cc01080
  | 0, 1 => 0xf843c00f843fff8000000000000003fe07ff843eb5f843f0062000e705280e700fe31fffffffffffff007e03e10fad7e10ffff8fffb5bfbdfb5bf3c6a71529518d529330ed63
  | 0, 2 => 0xfc63eb5fc63f3ff27c000fad4000a801880fffc14afffd5ff9dffffffffc000a801880f843c00f843fff807f3e0cf833e0f001f00fc60000fc6153f907ffff052bfff5400700
  | 0, 3 => 0xffffffffffffc07f82ad6ae72ad6ccff29f0003eb50002affe3fd50850855083300c60ffe3ff5ffe3f007e03f18fad7f18fc01c80f843c00f843fff81feaf7af7aaf7ccff39f
  | 0, 4 => 0xffffffffffffc07f800e705280e7000030054a546354a4cc03580000000000003fe07fffff3eaffffd007c03e10f003e10fffe07ff843eb5f843fc06383e10fad7e10fcf189c
  | 0, 5 => 0xf843c01f843fff818fe10f003e10fffe0630000000000003f807c00030540000bfe0ff54a546354a4cc03582ad6ae72ad6cc012800000000000003f807ead6ae72ad6cc01280
  | 0, 6 => 0x7bc14a07bc0001c7fe10f003e10fffe003fc60000fc615001003e10f003e10fffe01ff843c21f843fffa18fe10f003e10fffe01ffc63eb5fc63f00720000000000000300060
  | 0, 7 => 0x54214215420cc3b18ff18fad7f18ffffcffab5ab9cab5b33fca7fe10f003e10fffe060cf9f3eacf9fc007c03ffffffffffff01fe0ab5ab9cab5b3004a03f18fad7f18fc01c80
  | 0, 8 => 0x54a546354a4cc03583fff052bfff57007600000000fc615ff91fffffffffffffcf1f9cab5ab9cab5b33fca7eaf7af7aaf7ccf139cfffffffcf9fe007e03ffffffc0e7a801b80
  | 0, 9 => 0xfffebdeffff73c5e73fffffffffffff1ffcffffffffffffc07f800e705280e700f031cff7bfbdff7bffc7bf2a10aa52a10ccf109ca842a94a84333fc27ff18fad7f18ff0fce3
  | 0, 10 => 0x3800c0005084000230e863000000000000c3818ead6ae72ad6cfff2ffcf9f3eacf9fc007c03fffffffffffff1ffcab5ab9cab5b3004a03fffeffbffffcf1f9c
  | 0, 11 => 0xffe33e0ffe3d007c00000fad4000ab018e0fffffffffffffc7ff0000000000000fe01f000040100000c3818eaf7af7aaf7ccf139cffffffffffff3c7e73e10fad7e10ffff8e0
  | 0, 12 => 0xffffffffc63f0072000e705280e70000300
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 70 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 70 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 98 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 98 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 98 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 98 then wireAt i else 0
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
  | 4 => 2
  | 5 => 57
  | 6 => 766
  | 7 => 1666
  | 8 => 589
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xda28b464367d2076
  | 5, 0 => 0xf427c5a3ea7e2eb6e574d1d1e516938ce1e2ea60dbd25178cdcf49efcc26d77cc5e4ba93c529f1dcc3179c55b744cb9eb1b5d6cca961691da608ea89a087fc9b9d4c014b99a736069740ee409407330d91f4141e91a3b1728ea0240d8cfff86f8a81484e88c2277a8870f1038052dd537e80d47377cb72c474f7218f6c1ebcbd5e6ca8a057caabe14e46ec7a4d0bc2944b45530049fbf6e4450388653f2a53233aec822e38a3f6c430ab2f272e2cdc3c2b75ca6d25b4b37a24ab3f6423eb893520b5e8e51b014b531ab11df91a08709d140821a0109703540fca50ab0cf34e6d0588fda4
  | 6, 0 => 0x16c4594416376aad15a732d1148f686d143c3d1e14230f8813bb1f48137541d912a81fd712865704126a37f91257b2d711e6ad601196e8881194e2b111721acd116d318c111e613010ba7c2410b3225f109f2f5d0f3fc4f80ee4bf730db4f6d00d6be01e0d2100fd0d0e62e50d0aaccc0c684bb10c6475ab0c306b3c0b48fa2c0b3fad340b3d87fe0b36cbf50ad35ada09213d850920d6f4090f247408a714d30899b90e0863ce3e07926e5d077de945065bdc6105b1723c0511eca104e0e02d04c9649b0429ccf903c5e44503520e66034595d9030712e302e770c802b6b8fe0253655d021284da01faebd401185e3900b93685006244bc004c81e6003494c6
  | 6, 1 => 0x2c1c5b082b8f61e02b6eb3692b6d215f2b6060322b3c6c812b36044a2aadf5ad2a9f796c2a6f55392a68a0fb2a658c802a3265fc2a05c94a29ab85bd297a89502921aac728dddd6c2895743f284e8aef27f4fe0b27b9074f271c350e26fb3e9f2608691725fee5f025541777250f8e6124927c40247167882441a4b0242c9c6c22f7109f22e50f74226bd0a5226acae221a45ff12063e7ec1fd8225d1fb2690c1ef9b06c1e0e402a1e00d5b61de8a87b1d4623581c3e27e91c1e377a1c0f9d7b1bbd30d91b9e21181b760b171b205e981a7ded6a194920cd18db0cfa18b461f4185e10ca1846d1ed18026f5d17ec452217ea0201173b83aa1708e8bd16c91d3d
  | 6, 2 => 0x3f46722e3f2638e23e4675a73e022ef33df392da3d79e45a3d68114f3d62949b3d6089e83d0c086e3babd8623b08a1393aa0b37a3a842e223a61f67b3a331fe038bb1667387af3843818317e37abac5e36c9af3d36a78a17366e3501366b2baf360cfd2935b80f2935a71bdd35a66d59355f00e13546d544344a616533d02d3a32a2fe003251ce2831d866fd31aec36631a90e84317e0de4317d5672316c3ad93145328e3123d1e430d2dac530c74e3230ba3e6830b8d940308f3c9d306545bf30341e242ff496cd2f189d8f2eea26272ebf245c2e8946602e76e5e62e3fca8f2e2944662df2d40c2db48a952da869252d85a2c52d7596e02d37d4532c5fbe62
  | 6, 3 => 0x565e9e04564852af562855b5561d547f55e1c27f55c1aaef558f8d0954b485bd54aaa4ce546f88ba534e0d985323906553172f8e52db38d251f686f451f23e4c51c57a805120ded950b24a03507fc8c54fcc0b1b4f6ec1884f5556c54f3db8194f0e9bd44e31d03c4e0a3a124c8902ee4b7432314b220f584af0b99a4ad49a8f4a63219e4a4d236a4a424c1d4a02b598493071ad48f6311a48e1baca48aa4c8f47cedfd1477c78774760596c471b9ef546df625c46637dd04657899c46416e4f461b92e0451c4e2f4476c9fa446b525043d693774341e1a3429ddec44265e6a441b3e59f418cce314187820340fdab664095ce63402832803fca53903f7a954a
  | 6, 4 => 0x6a0206b569f7a7e969904ec969742fbe6882bb6b676436ca670cd82066f594ee66edd0ee66ec182366ce09e5661467a16611235865bfa74d653cbfdf64c2152364201dfd641ea3c0637dd5906379ff8a6360b912633a630162fa6cc462650db9625cbfee61f9ead661b2f9ea61677b8f612f2eac606c15cd603fdd455f3c4d2a5e4f1aaa5df3c8ee5dd21b165dc52f835d30c0c45c83831c5c6764115c6222725c4978415c4603675b65e83e5b5629775b4bcaab5a3acf125a210f685a200f6f5a0e63f35a06108859600fe2595d5d225931249a5915058f59053f9f58fef1c158d4332b58ae92d658834d5957b7f52d573e8c8b5738c89657368c03567abd0f
  | 6, 5 => 0x7d523e387d1aeac87d18b8777d146fcf7bfee9b27bf950d07b6e10d67b4b3c2c7aeeeb067ab5a4eb7980e8a7794a33e7794458b578ff014878a38b6878839af97844fa85782415f1782106d4781a9e9d77c774c977b3e80177973ade7747685b76f7501376b382b87697bbed7608113075855321742353cf7400cf6173d48b3c73cc7e127329bcc372ed036a723dd078720cf9ce72066a1f716db0df714283cd70ccb5eb70a4dbd4704175f17020915d701721d6700d937e6fcf23c16f739c716f43e3c76f41f0fb6ea93feb6dbf64316d91a89e6d159e2d6d0412446cbcbcb06ca9b3866ca7b4f26c8d5be16c5bd8d16c45f6596bca7cfa6ba22ebc6a75de18
  | 6, 6 => 0x91a27809915b644d90ff5b6c909df5068fc848958f747c2f8f6d6be08f40d5438e9a978e8e9992898e987ff28e79ad678e53c04e8d9566a08c76e28b8c0b847c8b9d39e28b8e47508b2487db8ade54d18a5e7ead8a472eee89f0a2c1897d4230891fcf3188f44c998892e0518861726788553b5f88379bc7881980108780451c877eb7ce8694fb5e855998d28544444b854340eb85247e3284fccbd184fad7be84824165847f8ea58440d0fb842771228413c9c88371956a83433ed1825afa198203e7a681684ab6812efbb88103f40280858e1b7feeba507fa1636c7f2fbf7f7f2957487f28b1657f04dc867e45c1e87e43cc007e1f79af7e09c3707d56143e
  | 6, 7 => 0xa82fad32a8143876a810745ea7ffbe30a7d8c5bca76c111da720078da716e363a6eaaadba6111c89a51431d7a44e4c89a4344350a3c5bceba397503ba3433857a2e9a64ca2d61984a2b96c61a27e3448a26b1effa24fa9daa171bd0ca0ecd4daa0b0de1e9fe3362b9ef4993b9ef46e539e9d8da29e677ac39e05792c9d36a51a9d289ba29cfb31e29ce633969cc822159c03e7ba9b3953599a2e558d99385e9098eed691989d0be298330e679806a9ab97c9e67597af8d64975d0d4b970616f996ecae7d9624e63395f9c66f95ec793795ce12259573c9d39535feb894ffb99b94c3a9af94b507a894168c1693abec7d9240f79c92321ff59210c7c291ac38c3
  | 6, 8 => 0xbdf5cc1fbd467d0bbd15572dbcfd7092bc75a97bbc4c3fc2bb86e1a3bb7f7408bb67b744bb3d30b7ba936ab3ba7f58d2ba7642f1ba532a7aba411bf5ba0e68efb9d8e81cb9c7af0eb9bcc911b8e0902eb8b137b5b86e3865b84947d8b7c2bf7bb7c26799b7587381b72db5ffb6f5e9c1b6db8a70b6bf6b65b634a32cb608476eb5f24f58b5f2478bb5c3c4eab52dea87b4d48607b4a3af31b3d49c32b367e793b2754a90b2688963b170ca2cb110084db01efd54af04d3f8ae8bf247ae4c15e2ad5c416dacd10173aca44b4eaba7bf9eab9ad4cfab7078e7ab2d0adeab10ebd3aac394efaa6ea393aa51f102aa1ba8b3aa014fa2a9ffc573a9648148a9321411
  | 6, 9 => 0xd3912c1fd28e42a0d278158fd257e6b1d25533f1d23914e6d1f8e2cbd1ca7324d19a776ad1628415d15b5376d151f533d12f9d72d0afb15cd027d924d0225c70cffa5ae3cf707e0ccefafcb3cee881f9ce2b12b2ce298564cdbc84d6cda065cbcd917726cc1b6734cc04016ecb0c9b62cb0567aecaee5dc3caea151bca7a4323ca169fd6c9f0cb99c9a8be3cc9a30598c894f762c86f2b2cc8245490c81ed7dcc803b5f7c7305bb1c72dbaf2c6db4197c5c38584c58825bbc52064edc4110814c3bf3d65c361adb4c35af86dc33e2400c24be962c1a2235ec0e0bfd9c0d05c7dc05fca4bc01375c4bfcc88ecbfc33f98bf38bd99bef19421becf25eabe27c6c9
  | 6, 10 => 0xece01688ecc7d07eec97e647ebd9338eeba57163eb9e1ad9eb81fbceeafe40eeeae5711be9e9d2b2e9dfcc35e9bd6dfbe98f1762e96d36eae90ef8a5e9097e34e7480676e69a2481e68a060ee64b0009e59a4bdce58532b0e5644e1ce54bf166e4e004dee4ca2913e4c253c9e487a086e41ee0bce402c1b1e3d36938e39f61d3e3098086e2e4991ce11480dbe10e39b9e03e2b58dfbb67b7df920038df3c9af7de8a1916dd977c13dd9340ecdd8abae6dd81ced6dd167a8fdc92fbafdc686214dc520633d96877a6d9079b76d8dced8bd8ce529dd809222ed736c871d6f0b465d6c9f1e5d673162bd6596c0fd61af8a8d5956324d5126343d454dae9d44e819f
  | 6, 11 => 0xffa9e890ff8bc42aff4d23b6ff32c8d0fee397c7fed78464feb35da2fe718099fe6d8d11fe5857cdfe291478fdff7944fdf4a2a0fdbbabe9fd8d217bfd688917fd1b144efcf71076fc457888fbb72586fb1e35fffadcb46dfa31e5f4f9e70d45f97d64eaf8e6911ff8b3a8a9f8a9f78ff7d4df1cf7499f22f6eb9a52f6bcf1c8f65d4750f5e2db17f5b94471f53cbfa8f4e62c9af4e45883f4a63128f3e6c1d5f3b728e5f295faf7f28b2a59f2781669f2528d34f1aed647f16cb2a1f118dda3f0bf4b98f0abbed0f0aa573ef08f11adf07bef95f05b6e5cf01b4b79efb72a89ef5bbbe7ef489846eeea0896eee9641eeda44329ed24a06a
  | 7, 0 => 0x8ac8c420892ea83086df8bb0828faf60812e9d207fc058607e24e0907a82b62078c5152076287e40743b8320737effd0733838c070545d306fbd0a906c4257406b7206906864c4b065ca38b065395050620bd3c05f7878c05f350ed05deb1690584e5c60552c36204defdab04ddb57304c6a556049cf135048ef3e604837cc4047d93b6046b341a046a52d904675516044918ea0445ec04042cf9df03a255d403692a630330158a02bedba502abc2bb028cb8b40269e5b2023de49501d39a0501c75abc01b60d1501adaa4d01a4b02401991222017d2616015f4010011a424b0118105d0106332200f9b6cf00ed4cdb00d64fc30050b3d1002526510013291c
  | 7, 1 => 0x114e99d811418fe4112ec5f5112353b8110d279710c27bcc108dfb0010494ce71044ef6010309c281028d055101c849a0fe6a8890f7f57400f36d8dc0ef66ecb0ef631ff0e73d9ef0e39bb0b0e0a89540dfc2c400df47cab0de5c3200dc5d9140dac61fd0d9784310d8247cf0d2e4a990d197e5b0d08541c0d0209980c9e3f430c9328990c86f98b0c6789270c4c8a470c3025590c20d2270bee4add0bec84530bbb79e90bbb04f00b902f9c0b898b460b760dc10b4bb95e0b1aacea0ad6bdf20aba9ee70a402e770a2d480b0a200d4a09ba7b66098a34cd097f4255096eb2e6096b8045096563b0094b711c093470bb0924bfcf09213d850909fc9008f1adc0
  | 7, 2 => 0x19324a891923b1bc190748be18e03e2118b8ed9a18917f941873ad151867f91c1862f0f81862384b185ae16018491a921834a2371806210c17d6c2c917cd36ca178561bc1782dbd4176707ad175cc03e174eafe316d2946816bca63a16a0d74d167ebc1d16629d1215e38e4f1548cb7614ed843614d57a2914c1c47914ab877814a63cdc14a0bc12149a4ea11491a4f114871cc5145768bd1454aa95142837061425a5261419704e13fda56313fad12613deb8c613cb4ab113aae7ba137791ab132f5a0212dd98a112b28f8c12b0d965129ee5fd1288b046128657041280a9ed12587a01122391de11ffda5911e1a20b11d8b2a2119a2057118950971182c6e9
  | 7, 3 => 0x25305a4024cde724247297eb245dbecd242a74e023efb98523e95a4623e818dd237b121b233cd7e02334e37023132faa22b87cb022a6ae64229ba06f2287efb0222d6d2a22272e9b2223c7e621da3c2021d7edd521b9a9ce21808b85212098f02112506520b14afe20494a3d202a5b352016bee32013111e1fce16b31f8ef9a61f8d8b901f435ae21f296a971eee2eb11eb906901eb80c511e40dea41dd489181daf8ff81da30f6e1d9e4a5e1d7f6e6c1d7550671d1f2a2e1d134ea11cb5eb7c1c9533741bd24d9b1bba40231b8240731b01b5dc1af208751ac9352a1ac1d9641ab708871a9a638c1a9975e01a8dde0a1a76b50e1a0fd8341a0397ba19f12749
  | 7, 4 => 0x2d91b5eb2d5601cb2d20ce512d1fb4832cf45da32cd83e982ca922b82ca651be2c9474892c8171932c60eef42c4235d42c1be8522c06c5122b93415e2b8ad2742b8ad01c2b58942a2b457b072b25410d2aea05272ae3339f2addf2c52aca14b82abf74ef2a8b74442a3cb51a2a272d5e2a21e85529f74b0929ebfa5729e2cd87299a20d42996a85b2984acd3297add0d28f9fc77289b69732898a3ce288ec1a62874461f2866bf562822a2ec27f3768b27d7b59027d7578027c6230327c003a927bf8f0327874b602749269926d096f526bea96526954c562683594026382342261b04fb2611ef1a25d40c3f25c7bf3b25b7331f257036822534ac3625337d29
  | 7, 5 => 0x35bab5a6358af0353572de9c3545db6c35017f8434d92a7f34c3851934a173d83497f91d349084c7348a3ddc34879533346e1ed13464738834641e843446f1523434cfff343104be342c2e13340d29f033bd654d33b85dcf339c7f5033902a3e338929b933351b55331102a832f5b1f632e74f6632998b1f3233f9b83217043331a87dce319a2cef3176393e3175c688316f2b243142eebf313082ac311656bb3107d3ae30fab30230e3d55a30be2ae3308ead5a30503d2f300a04fb2ff00c9c2fb4080e2fa75c792fa5ae472fa25b1a2fa0d4092f8a59b22f4061782f2b004b2f23f8c02ed3da532e939f012e80ed852e802b212e4563712df55eaa2dd5e411
  | 7, 6 => 0x3e69e9703e51fe3b3e4f23393dd4c10f3dd1d9ef3dad09ed3da22b0c3d9603653d6b019a3d530b143d35d18c3d2d1dd73d03c2b33ca4f86c3c8ba8af3c5fea2a3c4e2a8a3bf3ddfa3bd23dc43bb02c833b3c37ee3b22fa393af5e5423ad5b8b23ac39a043a842e223a7e15863a1fbb533a046aa139f6081139bc1c12399ed272398321b73977cb6c392aa80c391117933910c9ee38ef73313898d3af38879a0738816de938773ab038650d4238610513383c828937eb4e1037ca2b8337c10e643789baaa377ae475376a4f693741517d372231663709314836d0471c36b2611f36874aba367a2d42366deae136593ec936445269361cbcec35d968a535c47266
  | 7, 7 => 0x499b5245494c90b8494bc3bd48e2a8e848bfb0db486b9cc54860daab485e935b485b67824827f3ac48026f4a47ffbc8a47ef4efc47edb25c47c2ddf347899ae0477c7877474faf6846fb816746e0cbc746da15bd46a5aa934653b437462101e545bd00e645b5059c459706d34591ff1b4525c93d44e9c20444cab21a4487715b43f2b28243c8224a43b434ec43b3b11743a70ae5436b4c154345d52b4344d06d42fb2e4942f2ba784258c7cf4242dd0841bbd4fa4197cdb1411ca91e40d500f540ad8b1d4093cf93407c91e1403960b73fea2dc83fe3f5fc3fe0c39e3fcfecc43fbc80243f96f1e83f85f35b3f35d3c73ef2c9303ee078eb3ed6aa253e99c32e
  | 7, 8 => 0x52f219fd52b8d9aa527f44e1526b581c521c23165206b0a252029f2b51e1ba9751818b88515bdc1551488c1350e99bcb50816807507c18da5072fcc4506e832d5056ddb94fe0a5e34fc3f8c04fa98ba54f41aba14f40a6e34f25ad804ebdb7684eabf50f4e8d82054e8144a54e54bcf84e18dc194dfedf824df6470a4dee85c84dde51224da940f24d8562b44d8180284d5a0a504d58e1f44ceca7044ca255224ca0b7c64c99da144c7868574c3481e84bf87aaf4b9c124d4b81ff2c4b4480574b38f0664b2cafec4b053a144af0b99a4aee95694ab096b74aafbd134a9f577c4a65bfe64a46619c4a4282984a39d3684a2a36374a10603449d78fd049b6faac
  | 7, 9 => 0x5c6ed33a5c6222725c52b42f5bbe4e585bae02ec5b6d297d5b3c72875b3bce105aef23a75aca5d735a7f1c125a56ee1d5a24f22f5a06e3f659fe281759da279859d2e09259a9369959a31f0859a03a3d5977c606595d5d225931249a59276f5e58fc5c9c58d6137558d34cee58c59bcf58a0143c589f9f435880dd975874c9ef58304ff0579345ee577dd5a2575aab9657430edf570a160756fc166256e55a4156dc0161567abd0f56711b3c563e7ee7560c36aa55eaa36555e1a67255ddc9fa55ccdafa55825803557784d65539a68b550d954954ed09cd54daeb1f548cc5b554573df8542a9fec53eb2572539837aa53334e99532868ae530dd69552f757dd
  | 7, 10 => 0x66ea28f066c18c7966af526f6699c4626678e449664bccff661bbe8c65f7ea356541ecd66527640a65131c6b64c1724564b5ceca64a5533a649b75b964762c7b6438425e63b72ebb636d93d4635eb40c635ccb646356820c63209f4062e6278762acd56d62a89ff7628c80ec6245d479623a555d622d0e0961d21e8961b2cfff616dfee36169880661646dfb614b4db761204c1e60fd5a8260ed4a4f60e8e043608f820d60867eb1605f5b23605c2bfe604d60856023b1076013f4555fe5b69c5fbe902e5fb9609a5f83829a5f63bb305f243f245edf85f55e814dab5e4828855e33342b5dfe75a15de14e8e5d10e5535d0c7e285ce9db475cafb8405c986ac1
  | 7, 11 => 0x705526b07025aaa370197dc36fed221c6fc2e2136f9d96116f9d17036f93c2616efb140d6ec93c686e9e44216e4253e66e1d09db6dbdca856d955f766d655e7c6d31c8a06d0ffe056cf7b6ca6cf3b7296cee2f236cc5d2916cc11c346cb455396c6c74b46bd0be576ba70ca76b9ca6a46b78b4ba6b2e708c6accd4e26ac5e7666ab9236b6aaaf4d46a9343e66a2f57eb6a0822086a04aed269c67d5369b46fdc69904ec96986998d697bee1b69742fbe69548d246946ec7d691e7a1968e6746468e0d73468b2c13468ab8eb6689eda76688509b6686279fb6858030f6845e9646842153267d6a2c867c664c367821bad6772bf216722ad00670425a966f46f47
  | 7, 12 => 0x7cd3ad777ca027e27c1554397bac4d1a7b86c1de7b8055d47b7c8fb07b4e81d47b38ee6a7b13c0fb7b0dddf37aade3e47aa5bbb37a8cab8f7a889f547a8570c37a5716df7a5120837a3e2a5c79dfe8eb7921bb56790082a578f708f978f38d40786dfc597862d6897856ad977846c68b77ce9f7a77ccf05577c666a777af7d447728366e77214f6d7693552d767ebb2775e4f32775acfccc75a1722c755f4484755497e57542c2f3753c1a057517258974e4177e73e89d1d73e4b94e73cb755b73c23b39739f2b3973830c2e7379e6a97367f393734994447323a9ac72ab28e57280a2717259ef8371d566ee71c12d577175e5ba71541dde7113677d707202f1
  | 7, 13 => 0x8575220f8574e5528560afcf855f5ff684fc591b84fb284784d765d284c313ff849badb08488066b847f8ea58457d78384493c958443902d8428a1a9841531ea83d7eb6d83b377ea8396fb72838cae8a834689b883354db183240ce48317cac383079e2782a62e81828b485b82771924825d3a7f824c8c68821c969e81342b6c81220cbe81103ad3810cd4e8810ac0a1805bd80e8032d812800f3b507fe08fc47fb1a60d7f7e231a7f6f8a4d7f63ca097f516ba17f456aba7f2c3b7f7f18940b7edd58257ea9206f7e9e811e7e6e11447e69f06d7e61e0f37e5eb0787e49c0ca7e3008187e151cff7dceb4657db3fede7d8d73d27d794dc07d34d7827d308eda
  | 7, 14 => 0x8f042eb78ee8cb438edfb5628eb054938ea832898e8fc5578e49b0f18e0143718decc4d98db99b488da3b4098d9225708d7869e68d6805fc8d10f3898ce6acb38c9030668c6f687a8c0b11c68c08a97a8bf5798d8bc6104a8bb3d6408baa665b8b90331e8b7e5d818b771ce78b74d89a8b670c988b4e15358b34a47b8b33bd8c8b226ac38ae0c1b18ad0456d8acf00458aa5b41d8a7a9db88a6b070a8a4f9bed8a1656d289c21aea89b4e72c89a5fbdf89a37f2e8994e1e58928487389148cd389106ba488fee80488d6051288cf83ed88b5d37e889adff9885d2c24883db4638820d241880e5c5387415c5b8733d9308604524a85fefde18583b1c48578a918
  | 7, 15 => 0x97fcb4ff97e6058097cbac6f978ea637977eaf299770af10975cb90a974a5a39971436c29708cd889702882b96fce5c696c71771967748319662c0bd965f7c3396305e1095c7433b95a8d53d95a7389d95522fc3954815949512b285950ffc1c94b4fa759476bea7943673ca940a32c993b657969344a7aa9338b79e93384e8a931f01e792fb6e89927e36f29226572c920b901a920028c091e3bdfc91d7069f91d183f2919d20cb91891ac59176a9b4915e54989140f1619134859e911c5137910db47690ca31ab908d554b90825d669050defa9045130b8fd08c178fc3b0598fb464b68f70e3568f5cf44e8f5934768f3d9c358f3124278f2f8aec8f295bc4
  | 7, 16 => 0xa1b60c82a1b586b0a1a4abb3a143ec0aa13bd84ba0cfbfc5a0809e73a06bbb55a06a0ba9a040fd68a0401eb3a03a73baa00649019fa032739f89f4949f7a2af59f06ead19edb144d9e7accc59e431b559e28096e9dfbc3f09ded70949dcd5a689d84f13b9d5a891c9d44baad9d3f16bb9d0216479cefc4da9cd5fbe69c8624179c7303149c35d68f9c2645f49c2541369c13384c9bea9eb89bbed0c59b65def89b5572649b2dce579af215bd9ae513969ae3d1ae9ad44bbd9ab04c199a5e5fd59a56ee569a4707359a21bcee9a093dde99e89b4f995d02aa993b856d993244bd991be7ad990e95b298e93d1f98b790f998b0bfec989179c89885625f9836ef26
  | 7, 17 => 0xabcc5075abc3dea9abc39777ab86e44dab65e7feab550995ab42c7e3ab2d0adeab02c147aadfb3faaacb1119aa76a33baa6e100da9ff89a8a9f79a66a9cb51f2a980e1fba9536d8da9374e82a8a22233a84a90f6a839d182a80cdc12a7f5defaa7de7870a7c25965a7baa73ba78d22eda778c454a759c07ea7376a35a7352dc1a7147ac5a6dfa824a6ce7e9da6bdcddda6a28757a64b8413a63952bda62d3b94a5a7a246a5375be3a52e65f8a4b7b929a4aa894da46f45c9a4626ff5a3e1dbf6a3b74bbea3902ddca36f580da3633449a35f5762a334fe9fa305c557a2f2388fa2f0d0fda2e8982aa2d58b6ca2c26954a28a69a4a24b4faca24a653fa223d9d4
  | 7, 18 => 0xb6d4d8aeb6bfb898b6b0cc98b6af85aab67046b8b63e8ff7b5fc08cbb5ca4c10b5902909b5739d95b52c4562b526af85b4b71368b4800872b4122ae2b408b288b3f1b570b3eb29fab3d80501b3308dd6b2e0ea4bb2bbd8efb27ab3a1b274a0a9b26d30a4b1cadc7bb1a60c98b1a525d5b14cd742b13f9c81b1345958b12db808b12a1186b1262eabb09ed18cb09ca619b0923a2db08e5b29b03b1c5fafa4b6f1af8ad50eaf56166aaed8e7ccaea45c1eae577f34ae49084eae463bb5ae398aedae31a2f6adf95653adf473f8adcd7a96adbb5be8adba574fad93afb8ad6bdc3bad480b68ad444677ad404c73ad12e024ac6a27a0ac565cefac08d977abd61055
  | 7, 19 => 0xc1287459c10c93d2c0bcc3eec09b4233c09a8ddbc034e408c00bc7c9bfa0fce0bf8fc338bf74c458bf653cc4bf58a54dbf54dca4bf4b8b06bf2c644cbf06a4a6bee4b902bedf663abe8696e4be5a800dbdc06684bda06875bd569d44bd48adb8bcf93822bce81b84bc994b28bc91f5a7bc4e049dbc356830bbe6e79bbbe153b0bbbb2494bba81f8dbb732667bb67b744ba5355aaba47a138ba26603ab9d8e81cb9d28616b9a901a3b9a1b450b976ee57b975a333b9432115b93df28eb93c22e9b8e7f6cdb8db78a7b8b4c543b8a25620b83cd25bb7d15970b791368db78699c7b777de39b749d50ab7401fceb735745cb725776ab6e6a261b6e2d1dcb6db8a70
  | 7, 20 => 0xcd207d1bccc52a17cc6e980bcc4f8ac5cc2a050dcbf80a39cb5fd136cb5ca53dcb50d9e6cb2186b9cac263f6ca826d5aca4926caca32bee1ca21b0f2c9f8ee7ac9f3d846c9f1574ec9bc3cfac9a339fdc946bdd2c93615f1c928a34fc8eec52bc8b0bc41c7dd2a26c7d0da35c7b5b44ec7b58e37c722c4afc7190b10c70a293ac6b536b4c69e7be3c68e1c8cc673f56fc66c1ee5c64fffdac5f8d762c5e44b11c5d895c7c5d82793c58fd823c56938b8c53ef78bc52b5e86c4e571b1c4cc83fec49e2c96c42d271fc3db5c70c3c1bbe5c3bb639cc3b3ab4bc373b4afc35920a9c31a44bac2ddf763c25f2efac24e1988c24d104cc23da4f7c22b236ac158b17a
  | 7, 21 => 0xd7899138d779247ad7560820d72eec8dd71460e3d70b1f32d6f841d8d6881981d687bc3ad6827ea1d5fe0fffd5ce9639d5b41e40d59398d9d580b342d57f7a4cd573dae1d556b1f8d553001fd5429448d5207e7ed4f57348d4f0f799d4a81675d466f399d41c3bccd3fcff7dd3d3e2c2d3ccb0abd3cbe778d338bdb8d2c53f02d2aa61abd299adc0d25533f1d244d044d211da2ed202c2d6d1f8e2cbd1ed9201d1d46c3dd1a7ae52d16db596d16ca0bed10b898ed0aa0524d06fa9abd00d6638d008a737cffc6687cfd9eaaccf8c9d17cf8afa0bcf73c5f6cf6baa1bcefc653bcee27a34ceb7a507ce317d5acde49ad7cdc18071cdbc84d6cdac9b27cd8b4378
  | 7, 22 => 0xe11c54f4e0e5d781e04a3743dfb96348dfa7293edfa4a646df986d64df8c2518df130c3cdee4c313dea63821de9849e3de858caade83b7ecde81e920de5592d8de49630fde123f38ddfe994cddf7daf6ddf7d386ddd3524dddb39b1edda6d9f1dd96d22cdd89a623dd63e1a0dd29ad5edcf8f7dcdcaf1abadc993ba3dc8e32f7dc656aa3dc4c4309dc15be7adbe31450dbcb2692dbc1030fdbb6cf20dbb4332bdbb4097bdb94eee6db5f4acddb3dab48db33d0c5da3091dfda1e2f4fda15412dda00ccdcd95b6233d95402cdd90ac85cd8efac19d8ed43cdd8b7b395d8b666fdd8b2be4bd8627df6d84ee2d6d82762e5d825c4b2d80f767ed7ae3c91d79eae7a
  | 7, 23 => 0xe9785706e95fb816e935373ae9060583e8f4ce52e8cea76ae8cb42f1e8bab8e2e89864f9e8822df7e87c7351e8756799e8634e53e7e8d16be7bc1e00e7965932e78ea7e2e7703620e72fa73be7038533e6cd35a2e6b6811fe6aded8ae66a462de63fb5b7e62c6855e61117a3e602b513e5fe5522e5ee38d4e5cdd772e5a85258e59a4bdce5671822e5644b83e5069ed2e4e86232e4c3e5d3e46f9d76e45e546ce455bb5de448279ee425a3ade423395be41c46fee419deb2e414a759e3ef8843e3c487a3e3b79e65e3aa1307e3120365e3106e12e300b827e2a3a791e29557f5e27552aee215d365e1f74cd8e1d1b72de1d0d371e19503d1e16fddd7e1309fe6
  | 7, 24 => 0xf32a4c71f31b7ab4f2ff5ba9f2d7e5d1f2d7cacef2b8f010f2b25795f280ddebf26eac3ff2640f8ef23fffccf21bf636f1fe0360f1dc0baff1c9ade8f1c0ad66f1b04e0ff1784439f165d328f159629ff1476d5df1243003f0c67649f0be3d76f048a8b2f047ce9cefcf5facefc05e19efa703a7ef95be8def8b2bfcef57b8faef1a9296ee894606ee37f083ee28865dedff4ae2edf9a4f4ede5b731ede237cbeddbee4ded81607ded4d54eded25ffc0ecdc901decd494d3ecb18e52ec6e8ee7ec460db9ec2ec555ec09513bebdf6cefeba2ffb4eb92a05deb406b8feb03f5d0eb019026eacdb883eac32e63eab1f4bbea90d1e1ea4ae76aea061c48e9840b59
  | 7, 25 => 0xfef61445fef3cdb8feee18fbfed51986fecf7cadfe69f639fe1fe484fe0f4c2dfdeaed64fdb9d045fda8919bfd8afa16fd48911bfd373359fd1b144efcb525fdfc97140dfc2d2480fc1e6b2bfbf3112efbdae3c7fb91db2efb7e0009fb50f6a5fb2ad608fa9ef1a2fa95f779fa0187f4f9f77a77f9b5e0ebf9208f7cf8d86693f8d06b49f8ad64c8f84f7ee7f821a1bdf81aa65df80527b1f7e75b9af7c43d1bf7a0f73ef75b3d8ef7568747f7270c59f6b5bc52f6b340d5f66671a5f64f8487f635a2a4f6071419f5faaeabf5cb8446f5742d7cf51e6bd5f4e32894f4a423e9f49f418ef4782ca3f3d347f0f3c44277f3a77070f37d4792f37209e4f3500a64
  | 7, 26 => 0xffbfa373ff3515b0
  | 8, 0 => 0x193ae906189246be17c02815179ba568178866951742223f1723715416fc4889168319a4167ebc1d167506e114f312d414c25be7147387c8144456111439cce4141f8fdd132f5a0212fd05a512ccf87012c7ac7e128177ed126f593f126ac74e11f546a611c9fc59116ab8e3116093e11106cdc710dfc44d10bcd6ce1044ef600f52f7e70eccb7400e62c7b30de1f81f0db3a33c0d4c5b2b0d359d660d2e3d660ce9f5680cd4669f0af1fed60ae68dfb09efeca509d69a7109508fc608cb2a35080127790790ca2a07540f080733838c072164de06d33f74056ee26d04be9b5d0499b2c1044918ea038f05d202c7e1c6020fff7e01c0cf2f01737d88002f4827
  | 8, 1 => 0x368a09ec36209e15356a86a334d1c21a34bd92e334bca48e34a3b43e3463105d33e83ed833ac49493354954533513a603265f7993263f9b83255b50f31c49cd931c32ec3315f0dca3123d1e430a6803d307681d72ff1212a2fd3ed912f21b87a2ea7d59d2cf45da32ccf19132c9d909e2c33b3742aa950482a136a14296eb02d28f2496d27f3768b259565192572009524f1d90e24ba3ed6240e55d523fc0e4423937e852359e13c2358f6eb220a9a9b21f40ce021da3c20212bd5321fbe639e1f505e561dbf2e791d42c60e1d0c61251c75d1aa1c3bd1d81b9b06e31b2750f31ae554351ac1d9641a52295d1a44266019edd2a919e4b47719b15e68196926bf
  | 8, 2 => 0x509f8ca3506e3a1a505960924fed6a864f85907a4f4e6d214f1c75a54ed13bb34dcff4e94d8180284d2e4be94c8d80f44c50a0f34be20cd84b550f714acbdc1e4a93910d4a2c7f3f4a258bc54a0c99e049e52408475675db4749554c470ecdb246e757da46cd9c5046bd3866458b61604541e84844d38feb4488eff643cfd02243cc419643a4ce57417604ab412582f0411da5b7400015073ff1a89f3fd89f2f3eca17bc3eb5e2393e518b853e0800243df0e01a3da3a9703da141243d9cd9ed3d7b1e3a3cec2ddc3ce7d84a3cc117773c79d3023c5cd0913bfb60eb3bcc4b8e3b6b92a3386dc675380b1a5e37bf22d737a5d9b5376a4f6936ce802a36aa1577
  | 8, 3 => 0x6f1f7e7a6ee55b736ea16f056e7be1ef6d97aec66d16df326bf2d3266afb3f026a20792e6a0e5a806999900369904ec96986998d690b81846874221a685bd80f679e3ab86722ad0067108e52655e0be1655be55d64ede01564d6e24c64bb1a6863ff7f47637ad31762a89ff7628c80ec60f5b642608a602b603fd0126013f4556001d5a75f8e85275ebd6c475e4f53365e471a635db7a25f5ce560465cb489cc5c4603675b7badac5a910ab55a24f22f59bf3e1358652e3d56cff38d56cdce4e564fc878562855b55619d07f55fdc57d55da7180557b785e557a73a054bb11625400b90d53ad13b6533d435d52d41b9452b235145287772751e6ac325111b384
  | 8, 4 => 0x8dfd48df8dbf9f568d8425078d4f66ca8c5ba5cf8b9a7c8c8b659dc48b3625d88ac1d32889bf9e398969c355895dd9a1895198f18911bc2488f2ca4188c8f86088a3b6dc86bb27768646d6de861a5c8185db4289857f3777849badb08402ce3783b31a7d838f9fac83490ab08260f229824f20f681a2fbbd8128f3f38124f5e78077f7197f2d59fd7ed5e67c7dd7bdf57d08ddb57cc8e7197c3a52057c1b05047b7c8fb07b4367897ac297f57ab727867a7938dc79fc07f67985c09778e4f5a278ba6f2e77afb27776b73a4776abcfae764401fc763d4dee75b7bbb075a337077584e27374e1c74f73f742fa73793d24719204c5712a2db970e422b070cd10a3
  | 8, 5 => 0xa77db8c7a7697e48a70cc526a6ea9da8a6bea662a648124ca643b4c5a61c3eeda5c3c151a57263d1a558841ea54e664ba4072725a3bebdf8a3ac4ce7a30cf008a304b735a1d1a5bba156df12a0c5688aa08ce91fa022680c9f2309dc9ee8568d9de979739ddb52d89d3b975e9c6b500d9bed4a379bea8a5f9bca85189b4c7f429b0132a199f9d8c3999e3acc9839f57d97aac54297a2ad889790a9e0967edfc8960bbbd995a70165958aec45956af0e49542aab194ea215094dbd1b49492ddb292e1305c92a935379244de839242763791ffdd0791eda2fd917f8e9790dec3a28fdd4beb8faa1b9f8f9730f68f0950aa8ef8c9ee8ed4acb68eabe4628e5c135a
  | 8, 6 => 0xc016ba9bc00c52d3bfd6d0e9bfa320febf75efa6bf74c458bf488357be769f18be01f3a8bd541193bc41653bbc00f525bb553d6fbab4727aba6f74b5ba427f45ba2b822db9eea521b9c192a0b9a45e1db981579cb940c30cb93140c9b750509fb6e02c80b68c65c3b5c668b8b536f93db535655eb4d33273b4800872b3f4240cb3ef6d88b3eb29e3b3c7f7b0b35ff266b34cace1b275c1e6b2061d32b19f34c8b141b29ab13c8e04b0b06ff8b0316723aff87daeae739e3fadf473f8adb8d1c0ad70b361ad1f9a1cad1974e1ab8e1314ab858806ab7128a0ab1ee052aabb0592aa70fe3daa1ba8b3a9e770fda99d0106a92e1f67a91c00b9a8fc3611a8aceb64
  | 8, 7 => 0xe042b81de03fa7b4df0b1436de88af93ddf5fcc6ddb2f137dd44ebefdc686214dbdd221adb7c6105dae1e332da067d68d9e2caf7d87e9d01d80e38fad7a6873cd71460e3d6a4388cd69e5019d6363344d4b4a79ed45050ead41e6794d4034cd6d3f99519d3f12e28d3ba0645d358ca24d23eabb7d189d4a1d118e234d0bc3a17cff609b7ceb7c1d8ce904c00ce16f6e3ce00b9e2cdef810bcddc4f2fcdc8ba32cd52d7cdcccd458fcb78c448cb694c08cade8301cad7f953c9ad816cc88323f1c6ecb69bc66eb0c5c6579413c6457565c58557c3c5547d17c492f2f4c3cfca56c3827a75c3753fb4c2d474bfc1ad5ec7c09467eac08d2267c0510313c02126d4
  | 8, 8 => 0xf9392866f911b28ef8ec2452f8437cc5f8350b36f8037aa5f7af6be0f7a272fef63e7977f5fa2ad6f4da989ff3caa704f3c7c4c5f31b7ab4f2f404dcf29bf981f27fda76f26d989ff24622c7f1de1c4af1dccc71f1cc6d1af198da04f179c596f029aa86efdc7d24ef9984d3ef2e9b0feecba126eeb98278ee9b0dd6ee18b783edf6a642ed6973f8ed070007ecc677f9ec663512ec4ae460ec3c81d0ec271b1aebe13684eadf4d6eeace13c6ea982129ea5d0618e9f6ba3be9e3dfc4e892c0b4e78c552be72b167be71fa43ee5d6a3fde4ee680be4e004dee47a7377e4386609e3e0a6aee3cc9162e3412cc1e27df1c3e1f09bdde1edd638e1c02f6ee0b0bd65
  | 8, 9 => 0xff89d50dff33d146ff257e59ff123350fee73185fe7afba7fe3ef46efd373359fcf71076fbadfa39fba0a51cfb1f7172fab21684
  | 9, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d67d24fcc077cbd18269904ec95d017f515c6222724e31041e46d9577144efaef6448b58423d084ce73ba45360358f846f196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a0101c6040035406048c00000000000004000000000a104001aa200246000000012324814006aa12091800000000006106ec9880b18a8040043406038c0bb26202c62a00800d5008123004aa1a0301c802000000000001c00000000000200000404c920400308868806020043440038c0800000006488300000000401060028aa021a606006250d038c0bb28202c82a0000118354123000012a8681c60695434020390052a86880072008000000002106c4b08868808040043402038c0b384aa1a07200e70d542412400
  | 1 => 0x300a29926040016002038c04002c00407181001845050d302000320b20a6000036416404c00006a9922098100000504c5203001b22a0246000000016434804000002c609010010d1500230200032030246000001816434c0400648a801181000c900806302000b001024600003250d008c08000018a86901800990590d3010008003024600000014043480c00001aa09100001495110d302000000101c4020000000324410004a80407180800190180e3010012a8681c6020060145434c08000018207101800d905905300
  | 2 => 0x86804406000014543480c008488009180000c5324063020002a8680c6020000806048c0000c4a1a01181000004340e203003128680c6040000816434c0800a482c86981000995110d3020021a2000c6020001816434c08000000409100000000000610b0000000012208000000020441000c018a07180800c943406302000002001c402003550d104c08000000000003000c90590d3020021a2001c6020025440038c0400868040318100006058c93020012a0301c6020006949434c0800c221a201810019431402302
  | 3 => 0x326a00c60200264d4018c08000a992031810000042504200000040b1926040000109048800000000407101800000180e202001922000c6040065105008c0000a2a8886981000004340e20200312869826040000002038808006082c8698100015434063020002a8480c6000042454008c00000000000006800c5434063020018a2001c604000010d0088040000000200858018943440302000040b2126000032440038c08000000c071008010d10006302002122000c6000010016434c08000002c86901800c943440302
  | 4 => 0x2808698a6020000806038c08002002c649810000041504200000000000000400604c9018c0800000800710100019350063020030082824600000010d100804006202c629808004005909300000320b21a6020043402038c04006480407181000000000000c000328a00c600006550d104c08008c9a80318080000018122000030a868046040000016434808000008009100000003140e203000320301c604000009503880c000018a01101800991500e301000040301c6020042406048c00000102c869808018051509300
  | 5 => 0x2120102460000614c9008c0800a01926298100000058c5203000320b18a604006150d100c080086a80629810009945006300002080b20a60000464d4018c0800a021a62981001404250530000000a0a1a40600654c9104c0800a4a8286981001410590d3020000000000002000000000000c002000c07180801495150d302001880b18a6040032541434c080064a8062981001450590d302001b22081c604000000000842c000c82c6298080099058c1301000800b21a6020000000000024008680c07180800c95150d302
  | 6 => 0x19262880604006250d314c08006282c8698100000058c5202003028680c6040051544434c0400c2a1a03181001814340e302003006281c604000000002842c000000000007001854340e3020021a628046040000015018804000000007083000c931402302000008680c4020001816424c0000c2992201810010d150023010000062982406000000000002800c0a928698100000434c12030021a6080c6040010006038c0800ca18a01180801845050d301002120100c60000324c1018c08006280c07181000c90180e302
  | 7 => 0x8681c402000011531080800001922010100000314c4202000006498240400001494348080000000000058000005406200000000001c2020000015018808000019203101000003240e20200000a09924040000040018808000000009080000000000e102000008480c40000000c5038808000000007081800001500e202000002000c4000061549434c0800001a80310080000000851090030a6480c6040043402018c04004c82c62980800005110d201000b20b21a6020060145434c04008698a20181000c10180e302
  | 8 => 0x868804040000105018800000021a60901000000080620000000002082000000141424800000012a821000000000000000000002a004402000010d10480400000800310080000434c5202000004a9884040000016324808000019262901000003240220200000001822020000105048800000028a649010000042402200000008680440400000164248000000000868818000000806201000008680c40400000c5018808000008209100000000000210100000848804000000145434808000018a0110100000000c5103
  | 9 => 0x6a004406000010d10480800000a8071008000042441200000008a00c400000000000840c0000182601018000040412200000008280440000000c100880c000002c60900800003250d202000002081c4040000054008808000018a03100800005050d202000000018820200000c5310804000018a609010000000806202000008a980406000014443480800000a8011000000042501200000008698240200000c503880400000aa6010180000454c420100000a020a400000000030440c000002c80900000002540e201
  | 10 => 0x8698a40200001453048080000028071018000005905200000006280440200000004144000000182031008000000101100000000001420c0000041038804000028a86900800000010d101000006a88240400001051008000000000030808000030406202000008a8824000000054048800000018207101000005150920000000a098a40400000c1038804000002c6290080000500c5201000006488240400000d401880800002828690080000500c52020000084a0a40000000c510080800001aa209008000040406200
  | 11 => 0x30040c00000002008080000000021020000000004200000000010040000000002008100000000c4102000000021a204000000031440800000002088080000000c1102000000008220000000004244000000000648810000000041102000000000c20400000000184000000000628808000031440201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200
  | 5, 0 => 0xc05c16160a8482813018482207080040a0c078381a030602c1409038200e06028100602
  | 5, 1 => 0x100d0183c1c0d040200b018483a030684c381a0b86c0207048682619
  | 6, 0 => 0x1c8347026120dc6c351a0cc6431180bc5c2d160ac54291409c4c0f128904622108803e0c
  | 6, 1 => 0x24028664711870162c0c10c8c45220f086421590480231f8507c3d1e0a8641c1d8e81802
  | 6, 2 => 0x7178ba2624170b65a2c164b0112b958aa540214ca43115144a02e279389a4c259285249
  | 6, 3 => 0x13898d61e261a8d26833998ca5e0c190146313188c24e2881068292f86cc05f208987e24
  | 6, 4 => 0x3d9e820793c1dcec0c131c8ea742b898e63c30108e452389406c7025894de6e369184c6c
  | 6, 5 => 0x119f49c85421901818418b4a2492a8f8365041139027a401fcfc0e011f45223131204c7c
  | 6, 6 => 0x2ca1c4c2c3408c448b1b228c42706098f40706a184c89302210e5e38078287a3090c3886
  | 6, 7 => 0x4b255143303a507c7a190292692448312225440d9208f0e238ea5819a34301e149c1182b
  | 6, 8 => 0x48098ce9d142704c9b21265348a162648a293d0603827219186084428b1301c259692e36
  | 6, 9 => 0x450b15eae56889585555aa9127954995506953a994aa419a8d44a10ea4d409f0720c869e
  | 6, 10 => 0x5d130f24b5c9c822b80b0a104b728ad96a2c5a1f166262d9d564240d8c008415885022b0
  | 6, 11 => 0x1d0fccc46329c0de430a040461060a148a57602ad7e695f050a2bd13149784e342ec7a1e
  | 6, 12 => 0x430cd76c432089065f0e12c2c77151f56a2b1308c380712a049cc32730838473f8b0983b
  | 6, 13 => 0x248710a9712080e069408a90e7a1c1242083132b58e416306110703d2518a7d36879302f
  | 6, 14 => 0x4c97c38333ea2454403d8946e873b83052570db20f4584693ca47417861023c46030c24c
  | 6, 15 => 0x6888cf07065b4078832186cca59679919c5d6686d12563b1501e8c0c299982e65b28cac9
  | 6, 16 => 0x2b200a85b18a3190d30a0b84e3256858de4d1a1b92046221a46ca327100c678508344cd2
  | 6, 17 => 0x1faf12a076b02890d512075a81e1209920ae1b0614610390a04c862c8995a904e09884bc
  | 6, 18 => 0x302f484610a0412eb86e095b4db0c2785a9d23368ae3613364aa340e195b0bf51b5d3061
  | 6, 19 => 0xa37d781c32ab4a2de1b938ca182488dae7e6e9a0901c17a1914624328446b534b00865e
  | 6, 20 => 0x109a0c404718a91ee27086d7a6012140968a43860b40c42b80e028670916c7d3a810aa33
  | 6, 21 => 0x3689c183e5d87038782e8a4f27d5aa49187512875ca5a0886030384d97c3c0c72041325e
  | 6, 22 => 0x272cc5ae938228708714878361d741388c263ea09ce1e63231cc7a5a0d85484718f0444e
  | 6, 23 => 0x6c5948adc8a4e0da190cc36509906562a1c1124d37979d4141718486324309804bf
  | 7, 0 => 0x75be5f0497ba3018f606bd914897abb5e8f3130449cf278bc04e7424bbc5aee76925d8eb
  | 7, 1 => 0x854261107394184ccf7e3da0a998240dff0225c06005e390a5fef67f3f4a0fc7dbe5f461
  | 7, 2 => 0x4d8e2164932c4e25112f924d44908c42010f8040c390e75abca22686c302299858450cfb
  | 7, 3 => 0x8f8463c4908c76391b7fc6818af08c6513187a844e8cf8bbe22d1579a65a41825c519ef6
  | 7, 4 => 0x792884f2082a66491508a70ca36919259e6a354884f0390ba640f684bb9a436802bd1872
  | 7, 5 => 0x8344a5af614cb2192b7cb49da267fbde552924c4cf0d29449d0b263292e2f258ebf838ff
  | 7, 6 => 0x8633de91010c5a01099883201294d92422f824c499e789841c972f924bdfafc76cb84e11
  | 7, 7 => 0x148610c659a994090a9704668742f8d89c7a9a4ce64118abe61300841c914fa138449311
  | 7, 8 => 0x84bbdf086451964cfa894906cf7131a5c92c973ea6e114547c92f514b48bd36454d09ced
  | 7, 9 => 0x904c9913e9e84640af9e12e773a16af272ee8a04600748587244fa28bd2130c83a267109
  | 7, 10 => 0xa13d6185e7da644d4176d01f50776cd06cae9fcc4c2f50c34a010289c4893377f2be528c
  | 7, 11 => 0x5e2be5c8c28938a289a3c80550384d1a611f0e0610d45453282315a2264e4ee25c1a0f43
  | 7, 12 => 0x84cb9db1398480ca78903d1f93d28925a4f98fc6611096e19652963a0a5fb2a4cc68f049
  | 7, 13 => 0xa389d9e4b1492631078ebc82320a4265ed089dbfa38eb8499641258cab8532c8345600ff
  | 7, 14 => 0x9a1e9ecf29609a00f5573dc394ca5a712c2667cf9f73a7c071d8fc25bb5eb4aa4bfa4496
  | 7, 15 => 0x7e3e8d46a8b9e0394e803c0393d24bd89343454b89300464e8d5393c3b4234d25d3492f1
  | 7, 16 => 0x4451023249240dc829a80a63b15a8071ea8c25845a48ca784607129f435fc58453f45211
  | 7, 17 => 0xa9bf22552973e030187cbd8bef646046a2d2270a5e2b384c1e5c720e40a2d3c94c01f305
  | 7, 18 => 0xe4c20eaf8b9e2332f91d51f04e8f89d130a77845db373c215de6584d0492f68c3d67449
  | 7, 19 => 0x67a6c4d307c1e240d232d589cf0748da4c589142aa4113d09e40498c229c9283c926aa27
  | 7, 20 => 0x89259e74abcf62e5f32bbc22276e2244e8908b4a102983d10d50d4c8622513464f1eb03
  | 7, 21 => 0x8c09e20f624ce9a525790445358a8424928532d2a1889a40d91236951962a51131e29b00
  | 7, 22 => 0x7692668eb4e1ea333557bb5ec4b8e222409ba80da0e650e0442319169e1e91508c2210eb
  | 7, 23 => 0x27219e8fa28c64f2117cbc9ef434504656494340a004e9c8a44cae85bf95d560c3e02359
  | 7, 24 => 0x7abb620ed84941f411a41615d3280c0a20d23a070389924c40550b93abe53224b145de5f
  | 7, 25 => 0x80044e8514509dda7aa70d8e8111b4c1e51032d4eb49998221f90928c70234439230e411
  | 7, 26 => 0x855709678a94b10b0ba241a24491b42e407896431db199c3feb6f79d07226659d3fde920
  | 7, 27 => 0x9a415ff072c4c9f2497bb3c9649273d4921190074972124c420f00289e8f28c77cca0ebc
  | 7, 28 => 0x884604fa8a9e2014d8e575deed4b4415c9c8522893092749e7c1176c328f4e27045a540
  | 7, 29 => 0x80c81a46aab40c3a4b88871f06599a26521108b3cbecf7cbfe68651a92ddb1a769467465
  | 7, 30 => 0x899423157209896117ecca007aa809a49177d0465c2985099fd2b24c89f31a4542e74fc
  | 7, 31 => 0x993d4931f8bd15e733788a63a1c694a275201389c30f69d938d5153d3ac086a690a63027
  | 7, 32 => 0x45329da7808bb49d5678c899489a3c368c9c91422548a8a535eb0e92196692b7c145df37
  | 7, 33 => 0x4e3f4302676926bd5087479df01a1472692d7ea89f6fa69126371f84c293708814361124
  | 7, 34 => 0x8cf912f9259a912297ec1e2f5b77c4cf10746226255f3d4ea1a294ca66306a391249d20
  | 7, 35 => 0x16c81144913bc86c368f925e31d77bc89303b019439099d4d22300088444d208f0446d05
  | 7, 36 => 0x8597a183686bf8ca8c08985f10a7e9944cf6722302279463e5f53c75a72215474af0f004
  | 7, 37 => 0x8845f15b4487215053c48022887eb486b1484c889d0308bce370884c5270362750d191b
  | 7, 38 => 0x76cca76d28fd5a84364b3da031869446a70b7c3a681107fce15cf97a19430f67cc5d5c49
  | 7, 39 => 0x79c05ed4e78259142739482940c1b33d2d297b185ea4bb0844f22608a32541828a15da4e
  | 7, 40 => 0x24cb22159914884d5465bb627158a512310a85c4a404e08a24e952a60d90d19148444e1c
  | 7, 41 => 0x249c9d932394920142973e5d70708cd22f3a46126bed2a39e66af37c89a206a3c4399f32
  | 7, 42 => 0x88c38cb3476938a324641252c6594270232a3c3fec0fa8b9ca8af832a2a3c96912293261
  | 7, 43 => 0x28b3e12fe24b3c184b7e4b2928a76c820f4a899eaad3ea63be38ffae061392c85bb65913
  | 7, 44 => 0x77c7ce50c7c40d9e11af89df28c7bc404d11a7c70ca043c9953611133f61300a4d7a00fa
  | 7, 45 => 0xaa92600657ac4e0119a3072291c1484422749e9c84d467ccc053348ac65fa1c7abdda559
  | 7, 46 => 0x8d320e04aad09a31f848da49099d348a2f07ec921309973ea108c3944c4f60694bda48a
  | 7, 47 => 0x2747ce50883c81b88c9945de913921265d2f86225fe4e7740022f806c2e28969048de925
  | 7, 48 => 0x89062401c653be40f18321897237a875f6f484d09f62683cd04f3a3d4489699a14a5e72c
  | 7, 49 => 0x8c6c4c96a5be21204903be3a78ae0d4e8f27ece9182d983ecf07880498531f13d4deb38
  | 7, 50 => 0xec75fd4e08c75332177d3662298417a808c0e0d5ec4e133d0c28c0e19453337e3d5db02
  | 7, 51 => 0x790a5da5114d4092490c0d9e68c7b3c512a6803d640f608845e94f0e3e532dc3d0451907
  | 7, 52 => 0x10b34
  | 8, 0 => 0x8c2bac751785a1eef18dd9eb4ed78d89e15808cbde100b33decb64b112612f1b258eb162
  | 8, 1 => 0xb72bac958b6da423688dbdc92aeb1bc2a211b4c26a366b64eac5619d412d764b55a6c649
  | 8, 2 => 0x573e6b16cb4bdd5d2fad598933aa8845372f97924230fb756adf687b846c363912be0904
  | 8, 3 => 0xb2d46d6ae78d8ecd6bb65461e9b87d6a016ab7bc2e11b573c15d5ab1046daf7b25bde365
  | 8, 4 => 0xb626d5cf7b6126c4f7b3d52135157ceaa368575c5eef07bdbecd62b258c2358b5846a969
  | 8, 5 => 0xb25b2372f825a6090f78846c304a8c6def6687d961e11b4dc6c411a8d92dc117bdc6a363
  | 8, 6 => 0x78dbad0f07858edd66b6d615c498c5aac76c97daec4f1ad2bac6afb93dc2211b456adef0
  | 8, 7 => 0x8c58ed100783ded1585759ec2af24bc42364a8ceac563b0d86d30497bc6a2117859de2ed
  | 8, 8 => 0xad2b95d1bb75ade36376da21ef0b63c2d57057dc6b13aad58a5f6fb52b9e0f7aa3b6a365
  | 8, 9 => 0xaa5a5e351b23de5eeda8d52d563aa5465f70a8daacf70b65c1ee497bcbec572785a1ef0f
  | 8, 10 => 0x78d8a4411b5bc2ce11b55a6c37057411e3627bd4675517bd96b56fb884422aeb643ecd2f
  | 8, 11 => 0x8db022f157c6c92f7b2da6c368b6ab9e2f078596c96e87a6ecb67b5d62c76ab0d8ae104
  | 8, 12 => 0x8db61e11b358a0011b3db6d049b159423679158ec9627bd8ed762b1d8ecd61b946e0958
  | 8, 13 => 0xb55c6cf51b8126a8f784ce9e36eb0c12d76a57552c61db45461f618c460236cb159422f9
  | 8, 14 => 0xb0846c211aa412cef0a8cbed56cb15c1e169b6dc5daf1a8c6de0f108d6adf6a8c5b6a963
  | 8, 15 => 0xb4bc2a2ae8dd46a36bb326def7024d955d0f24bde36f797dcae2aeb0d62c904b45509363
  | 8, 16 => 0xb73ded51bb85aae36c24bdde16d573dd5cf078d889371b4a6ed611b2d8e30f1a8abddb69
  | 8, 17 => 0x8dc55cf708bc2a30fb45b6c92f78926a8ae57046a2f7b1d96ceedac5aedb639156ac56f
  | 8, 18 => 0x10f4dabac69bb8da1e2ae08abde2f0
  | 9, 0 => 0x4dabd5e9b57ab936af8c26d369b8c2bd5eaf4dc615eaf8c26e311857ab95e9b8c2ba309b
  | 9, 1 => 0x57abd3718
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 5 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 6 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 7 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 8 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 9 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 10 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 11 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 12 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 13 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 14 => checkCutEntry dom_58 roots_58 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 158 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 158 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 175 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 175 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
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
private theorem z8_48 : ∀ i, 48 ≤ i → i < 62 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 62 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (14733469885941614343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128166__k11_aux

theorem PEqualNP.Outside.V_meta_128166__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14733469885941614343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14733469885941614343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128166__k11_aux.upper, PEqualNP.Outside.V_meta_128166__k11_aux.lower⟩
