import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128581__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xc5c5d5d5c5c5d5d5c5c5d5d5c5c5d5d5c5c5d5d5c5c5d5d5c5c5d5d5c5c5d5d5
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x31313131d5d5d5d531313131d5d5d5d531313131d5d5d5d531313131d5d5d5d5
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbb11bb11ff55ff55bb11bb11ff55ff55bb11bb11ff55ff55bb11bb11ff55ff55
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x33333333cfcfffff33333333cfcfffff33333333cfcfffff33333333cfcfffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf5f5f5f505055555f5f5f5f505055555f5f5f5f505055555f5f5f5f505055555
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xffc5ffd5ffc5ffd5ffc5ffd5ffc5ffd5ffc5ffd5ffc5ffd5ffc5ffd5ffc5ffd5
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xbb31bb31ffd5ffd5bb31bb31ffd5ffd5bb31bb31ffd5ffd5bb31bb31ffd5ffd5
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x31313131c5c5d5d531313131c5c5d5d531313131c5c5d5d531313131c5c5d5d5
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf3333333ffcffffff3333333ffcffffff3333333ffcffffff3333333ffcfffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfff5fff5ff05ff55fff5fff5ff05ff55fff5fff5ff05ff55fff5fff5ff05ff55
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfb31bb31ffc5ffd5fb31bb31ffc5ffd5fb31bb31ffc5ffd5fb31bb31ffc5ffd5
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (3, 7), (5, 4), (20, 4), (5, 7), (17, 16), (20, 16), (19, 18), (19, 23), (20, 22), (21, 23)]
def r1sG : List Nat := [1, 3, 3, 5, 20, 5, 17, 20, 19, 19, 20, 21]
def r2sG : List Nat := [0, 2, 7, 4, 4, 7, 16, 16, 18, 23, 22, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd0cb8306b6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0e3cf26a24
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (34, 2), (3, 7), (5, 4), (5, 7), (5, 37), (38, 6), (39, 7), (33, 32), (34, 32), (33, 37), (38, 36), (39, 37)]
def r1sG : List Nat := [1, 3, 34, 3, 5, 5, 5, 38, 39, 33, 34, 33, 38, 39]
def r2sG : List Nat := [0, 2, 2, 7, 4, 7, 37, 6, 7, 32, 32, 37, 36, 37]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 26
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb12743ee251dfc28
  | 4, 0 => 0xf027716eeb0a78f0ea1d2f46e1c9923ddb6b3943c694e452c5a79aa8bb4da4f5b6f5a4a59b62dff79b5b93198e460dcc7ea6ce1f76e5fe7b6ec2c0b36d592d15630cbc9356cab9b54504d59a3e9727f52ffd691d2d3420b52bf217322a11f6341e5b4ca90babb256
  | 5, 0 => 0xc694e452b6f5a4a5a7717904a58940fea25e47989b5b931992bf07eb8fe2317a8ac538fc76e5fe7b708f56693e9727f5385d57c42b6625b42b3eec7d195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa000000aaf0000000f0cc000000ccf0000000c0cc00000000f000000000cc000000c0aa000000aa
  | 0, 1 => 0xffee000000ee8800000088fc000000f0e0000000e05f0000005ffc00000000ff00000000
  | 0, 2 => 0xa0000000a00f0000000f3300000033fc000000fcc0000000c05500000055ee000000aaee00000000
  | 0, 3 => 0xff000000f0ff000000aafa000000fa0a0000000af5000000f5ff000000cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x418b24282ef4282cf4418a04302af44526043164f441a254340a043140f4419cd4430a0442ca044140a4498a0441cc54
  | 4, 0, 1 => 0x46cb74416f24464b244141a4416564414174464a04c18604414164410a04
  | 5, 0, 0 => 0x20a0ba01050591061140b8418a05418a0ba81062c9106282ca8d98a05418a09281062813a83140a03140f4418a302f106281506281ea83140d5
  | 6, 0, 0 => 0x418a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xefef1f0d63b180d613180d612b7b
  | 0, 1 => 0x1effff842b5f4c7c1e8fd613f84
  | 0, 2 => 0x85c0e0f29c75fec601484fffff84
  | 0, 3 => 0xffd3fffefeca0bd7d3f8e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe5a39f806bb9e8000384006a2968
  | 0, 1 => 0x6fe9ee04a39f8a7a1697e103e40
  | 0, 2 => 0xa5a0607f9479fe06a1697a5a2840
  | 0, 3 => 0xffe3f68e7e0000fffffee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (3, 2), (34, 2), (3, 11), (42, 10), (33, 32), (34, 32), (33, 41), (35, 43), (42, 40), (42, 43)]
def r1sG : List Nat := [1, 1, 3, 34, 3, 42, 33, 34, 33, 35, 42, 42]
def r2sG : List Nat := [0, 9, 2, 2, 11, 10, 32, 32, 41, 43, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x27c2dae9
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000c0c00000c0cf0000000f00c0c00000000a0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe8ebcc20ea8357
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a3cf32a00b12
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(34, 2), (20, 4), (38, 6), (20, 16), (50, 18), (20, 22), (20, 52), (54, 22), (34, 32), (38, 36), (50, 48), (54, 52)]
def r1sG : List Nat := [34, 20, 38, 20, 50, 20, 20, 54, 34, 38, 50, 54]
def r2sG : List Nat := [2, 4, 6, 16, 18, 22, 52, 22, 32, 36, 48, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 2 => 2
  | 3 => 31
  | 4 => 48
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x92dd481f0a461927
  | 3, 0 => 0xc898b54ec070b8f89be5791598bccf21938e518f839ec76675742cf16cce62096bbb1d1466b8664b653199855ceb36fe40988dba3c1fddff3896c8e933407966329839653028895b286a00ee26afda081f89e0081f183c9a1751e121145f91f813e55181134416a50f9f3c5d0c23324d0b7b8cd00523074900d07401
  | 4, 0 => 0xf21f3c2eefe098c6e96ca4c8e5cc79c8e4ad6fc2e228e26bd19745bbc0202339bfa127eebd9da288b926d8aab2b6f19bb26d5cc1a8816cd0a24232b986e9c2f88671bdde7f6b64f67a5915557910d40670456e53653199856405603c59976d4f5330ac994433b1b6442309b440988dba3fcfae593c1fddff3b85a34f3896c8e933c3841b2e6351432d33b64326a1320f2643a15e20a5c55f1df271aa15e9732b13e551810ee9ea8c0d51afe00a20c44009ca4578055195bd01e4649501c880a7
  | 5, 0 => 0xd19745bb9ac8fd7986e9c2f885bd89af653199855d3dccc25330ac993870716c2e635143165a03e51198c2390ee9ea8c0b24ce3b0784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00000001400002a802a80280000500050000000008800880088008910011001140156a802a8000000011001100100000
  | 0, 1 => 0xaa00aa0002000354000001540002800280028002800000000550044aa000000a0000044004400440046a002a0000000050000000500000
  | 0, 2 => 0x200aa000200ab400140014001028002800280000550055005000408800880080000140000000000002a80220028002044004400400040
  | 0, 3 => 0x8a00aa008a00ab500000014000008000000080000550055005400440a00aa000a00ab40010001400102a0022002a002254004400000000
  | 0, 4 => 0xa800a800a800a900010001000100800080008000855005500500050aa00aa0088008910011000000002a00220028000000000000050055
  | 0, 5 => 0x80000000800000000044000000448800000088000550044005500440000aa000000ab54014001540002a8002802a800285000500050005
  | 0, 6 => 0x2a8028002a802854005400500050aa00aa00a800a800014000000142a802a80028002d5005500550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x4220402
  | 3, 0, 0 => 0x6580cc10d730560cd50c735010cc121331520cc1443304b40c120a33ce0ccd0cc304b28c920330c718c51033
  | 3, 0, 1 => 0x36c738c888c828730610cc10e0314128c17c3305e0cc10dd37010cc120331431cc10db305a0cc16433
  | 4, 0, 0 => 0x9012c3404e2034389343404e2c3406a34340690e8404d20a404e9e6400120a338d0c7404e0e54901390404e0db404e683490138a404e6434
  | 4, 0, 1 => 0x14120340480ef404d0ee40480eb404d2ad400120330442034343ac74901383406c0e8404e9ca40010db3043a2b4001683390120340016433
  | 4, 0, 2 => 0x480db40480e248c12034075203404ed0348ce362404d0eb40480c74cc1383438d287404d0f24c4138340693434c240434901b03404e3434
  | 5, 0, 0 => 0x1343ad0138d0eb500138d0d0138d10350000480ce404e343502404e0d0138d20350013880d0138d0ca504e343894038d0c748c138d0d41d4e3435
  | 6, 0, 0 => 0x4e3434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6a06afffa84f95f95f9506a
  | 0, 1 => 0xf95cfaaee06acfa06af958ea
  | 0, 2 => 0x305aeeaeeffff95880ffff95
  | 0, 3 => 0xf95cfa06afff715aeeffff95
  | 0, 4 => 0xfffa8406affff95f95fff000
  | 0, 5 => 0x88000006afff305efedfb511
  | 0, 6 => 0xefeffffff204f95fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbf0a0fe0a400b50bff40f40
  | 0, 1 => 0xf48cf8ae60bdce0f4aa408e0
  | 0, 2 => 0x70fae4ae0fe40a0840ce40a4
  | 0, 3 => 0x7bf8e0840ff571f8e48f5840
  | 0, 4 => 0xaf70a4a42fe6ff50008e001f
  | 0, 5 => 0xa0302c48cfd307ef8df9519
  | 0, 6 => 0xefeae6ff7206f59ff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 31 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 31 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

def isoMv_53 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_23

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (3, 2), (34, 2), (3, 7), (3, 11), (5, 4), (5, 7), (5, 13), (5, 37), (38, 6), (39, 7), (42, 10), (46, 14), (33, 32), (34, 32), (33, 37), (33, 41), (35, 43), (38, 36), (39, 37), (39, 47), (42, 40), (42, 43), (46, 44), (46, 47)]
def r1sG : List Nat := [1, 1, 3, 34, 3, 3, 5, 5, 5, 5, 38, 39, 42, 46, 33, 34, 33, 33, 35, 38, 39, 39, 42, 42, 46, 46]
def r2sG : List Nat := [0, 9, 2, 2, 7, 11, 4, 7, 13, 37, 6, 7, 10, 14, 32, 32, 37, 41, 43, 36, 37, 47, 40, 43, 44, 47]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 19
  | 5 => 119
  | 6 => 122
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9b3f71ef959f1a7f34057a5eaddbe5ee04d9b65cc49f1a8cbf2de12b89daf85b77d340695138ea671bc994e7182d48f5323cb9e3c73134f3bf2f87b20a548721049e681061fae460303a4e2
  | 5, 0 => 0x638bcb0a62887910606c85b35f9de47a5c0f6e1655de5afd53a8910d520f1806500522014e8931f14bfc22cd4b791dd448dd25c24895639c46bce6c445bf42a244b15d904360c3c240ad272b3fb0a4863e567cc03c16750c3b869e6f3a9251ee371896cc3704f9af36dcd79e35a2d593359eac3d343fe85830a93f8c2edde7ab2cc0eefc2a1e13e32a05c55e2907e1b926631afb25bcf4cd24bcc620230353b72114de4c2008ff501f4525321aa6f51a19a50bc118dd5d5318227aa917fd468117468ce1161164ae1510fed214ef6d5d13f7efef0f6bdd990cfd36fe0af1ee9b06f6f792065899fd056b850704abef210291f4ec023a23f00215b14e00a6b81b
  | 5, 1 => 0xfed4d303fc2ad772fa6b8e02f3b8b91feb8d48c3e43552a9d7340028d1b16caaceca8ad7ce14d634c85013f4c807c373c6634d5ec44398a1bdf12f0bbd7bdb4ebc9aaea5b46b391db2e0b5abad675019a93b3f04a6740359a42759f1a16c76149e5c61f79be9e2969bcdf14090f5ae678e1187bc8c322c8f86d32491867ce0f08450bc0581920a2d7fa6dc4d7ea3af097cb595377ca7534a79284dd676db1d40723a9d6371f1c94e70e557e670ac79457026a4b66e6b327b6d9c65286d20bcd16ccc83c3683a5af26813567f6771477866867d1f6636395264f23adc
  | 6, 0 => 0x58329c115580c95555659c3d54ddcc1a520a4c4050ec74e04c7768a74617139e45e89c5643c98ccc43aa6ef03f84ea353eeadb903d6e2c573c202411374878f836b08dcd3654b14c36255c023602a4dc337bce433321440532acd74430e710b82f9f757d2e016b932d532f8b2ca0dbd52ba0e59d2ac37c4c26e19bf9246b0ba323941d5b204879841facb8561f7033c91ec7ac1f1cb071271bd883b61bb76bd819fcdcbd19e066be14bc681a140214ae137fdc2e12a2c9fe12550207115886ef114bc4d2112d08c50f49110e0e0202b80bde243f0af1ee9b09e86dfb09dfeacd09bd6021097b2278075a67fa06a6168f0628cfec05427a1e0514ee4f0352024a
  | 6, 1 => 0xfdcf4d87fb2154dffb1f86a4fae0e8cefa0b22b5f3b8b91ff34f8eabdf16e2f0d9437609d628af5acfd813ffce74a57dcc33711ec8a5e75ac70e3ce8bfeb6912bfbf85dbbdf12f0bbc9aaea5b656a56fb6522288b56b9880b4931f91a848e060a568b28ba426fadaa1ed2319a145a79a9fb6d0a99f1817309db35b6198fa57c19774e46f958f6af2915af28d8db76d598932a25c7fa40e6c7df175d97cf4cfdc7a2ae74279284dd67788e391752a9aed6eb024076cee0d7a6c512b576b6a5fa7683a5af267cd6ed167243b1366e558d1643bcb1262887910626ee82d5ec168625e850c2e5929e4ca
  | 7, 0 => 0xdb303c9fd37ae575d0d157b6cec1e1d59e01e506983672417bde9db26bca2ef03f42ac8c3c6da0a32c66de4114de6d040bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00fcfc00000000cccc0000c0c0aaaa0000aaaaffff00000000ff550000ff55cccc0000ccccaaa00000aaa0
  | 0, 1 => 0xc0c00000c0c0555500005555e0e00000c0c0cccc00000000f5f500000000c4c40000c4c4f0f00000f0f0999900009999
  | 0, 2 => 0xffff00000a0acece0000cecea0a0000080800f0f00003f3ff0f000000000333300003f3ff0f000000f0f55550000aaaa
  | 0, 3 => 0xa0a00000a0a00000000ffff33330000ffffcccc00003333f0f00000c0c0fcfc0000c0c0a5a50000a5a533330000cccc
  | 0, 4 => 0xcccc00008888eeee00000000ff050000ff05a0a00000a0a0f0f00000f3f3333300003333fcfc0000fcfcff110000ff11
  | 0, 5 => 0xaaaaff550000ff00fcfc0000f0f0ff440000ff440e0e00000e0effff0000aaaaaaaa00000000cccc0000cfcf
  | 0, 6 => 0xf1f10000f1f1fcfc0000cccc03030000fffff4f40000f4f4cccc0000c8c8888800008888e0e00000e0e0aaaa0000ffff
  | 0, 7 => 0xcccc000080800f0f00000f0fcccc0000ffff00000000ccccf5f50000f5f5ecec00000000eeee0000eeeeffff0000cccc
  | 0, 8 => 0x3333f8f80000f0f0ecec0000a0a000000000fcfcf3f30000f3f3303000003030ffff000011115f5f00005f5f
  | 0, 9 => 0x30300000303f5f50000f0f0f0f00000a0a0dddd0000dddd44440000444400000000eeeeaaaa00008888050500000505
  | 0, 10 => 0x55550000ffffeeee0000aaaa0f0f00000c0c030300000f0fa0a00000f0f0fafa0000fafaff500000ff50333300007777
  | 0, 11 => 0xf8f80000f8f8ffff0000eeeefefe0000fefe505000005050a8a80000a0a0eeee0000ccccfff50000fff5000000005555
  | 0, 12 => 0x222200002222ffff0000a0a00c0c00000c0cffff0000fcfc333300000000fafa0000aaaaecec0000ececffff0000f0f0
  | 0, 13 => 0xaaaa0000a0a0bbbb0000bbbb0f0f00000000ffff00005555000000000f0fffff0000c0c0f0f00000ffff888800000000
  | 0, 14 => 0xc8c80000c8c8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe2c50e40e686044061c09940e2421842e1cb0440e3021540e3021440e4c21240e4408440e2409040e1878e40e3460440e2c5044061c48840e18284406080804
  | 4, 0, 1 => 0xe6c21d40e24e0440e6c60e4
  | 5, 0, 0 => 0xeb40843ca0d6090211418702115aaa0e254a25061c4a808a0c3a10a114187129c728712980845069448108a1c0a41c794187460422970e0421f50e1848444a1d0861e1141a0120422870210f9e5
  | 5, 0, 1 => 0x61c08e3eae039b181141876e0422800e6c60440ed848c08a1c48108d54187680422830e2598450e2530464a1d331021141870a1122830ec408e50e847843ca1c48160bd41ae120472830e187845
  | 5, 0, 2 => 0xe2408488a0c3ad02394187861212c10e240845061c24044ae0389087541877e1122830e6c22250e0473e3ca1dd8b023943897a11e2b80e2460e50e1808f08a0c3bb08894389740422830ee52325
  | 5, 0, 3 => 0x61c4cc96a0c381087d4389021252830ee593e50eec08e3ca1c48c092541871258228304240b25061c2847ca0c1091c89418702924287129822250e246048ea0c3c6021141878a0422830e8478e5
  | 5, 0, 4 => 0x61c084a8a003861e110381094cf2970e0423e506080a41ca0c3d2488941d1120472874c042245061c484a0a1dd8b02114187029072830e3c24f5061e7011ca0c3ad1e114389363022830f342225
  | 5, 0, 5 => 0x60808e7ca1d30108f941d90404728712e53325061d88444a1c4934e11438902a6c2830e2428e5541c481aea0c10908894187135992830e0425550e2c4811ca0c109032d43844888f2830eb40845
  | 5, 0, 6 => 0x76410108a0c39b18115c07181122830eec0a45061c0c01ca0c13b02394187360472830eec08e5541e68152a0c3890a11438b120422830e0425b50e1113e3cae03ad181141820211228713686045
  | 5, 0, 7 => 0xe038c08f94182760422830eb42845061dd8108a0c3bb037143891c88f283040423e5
  | 6, 0, 0 => 0x61d68118119c030e246046000c38444f94003042408e5061d0890889800712980845541c48108798187be240846061c4811d2d8187120472260e2408c08a59c030e2408e6061c4814e1183897a0421e6bc0c38902118187ba240846
  | 6, 0, 1 => 0x61c48109618187c4240846061c48160118389720421e60e2498118118187c2042246061c4844509818712112226001c4844479418712042476061dc8108f98187123022260180393021141870211f1e60e240843cf1818712107226
  | 6, 0, 2 => 0x61c4d6021183d2120421e6061c08c089195030e2408e6061c084483981870211f1f6061c4810995818776240846000c3d20291418742042246c80c38902118187123c2226061e90108f9818712042636061c481092580030f340845
  | 6, 0, 3 => 0xc00c3a10211818712114a26061c484648995030f3408460e843090211838972980846061c48444f980030e247225c00c38908898003042408450e240843cbd8187120424b6061d0811e11818712042676001c084487973030e240846
  | 6, 0, 4 => 0x61c08448c9818713680846061c4b91e118187124c2226d40c389021180380e246045000c381483941870c240846061c4bd02118187023023e6061c0841cf980030e0421f5061e90902398187420423e60fa44810879818712042686
  | 6, 0, 5 => 0x61c0844889818786240846061c481087d9c030e042246061c481183980030e0473e5061c4b908c98187422408e6061c4ee088981870211f6d6061dd810839b6030e2408e6061c48109ad9c030e242226540c38902a580030eb40845
  | 6, 0, 6 => 0x700c38108f995030e042246000c38972c94187120475c6061c481095d8187120426f6061c484447980030eec08e5000c3890a1141875a240846061c4811e39b6030e240846061c48109218187021193e6061c48148398187120421d6
  | 6, 0, 7 => 0xc38109015c030e6c0846061dd8902398187a4042246000c39b021140030eec0845061c481e0118187120590e6060848108398187120473e6
  | 7, 0, 0 => 0x18712042246061c48118118187120420e6000c38108f940030e042245061e909021180030e242225540c3890211818712042226700c38902118187124c0846061c48108c98187120423e6000c389023970030e240846
  | 8, 0, 0 => 0x30e240845
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00c003fcbc08ff2f020374bf7ffff023c8b408ff2f0f0300bc0
  | 0, 1 => 0xce0b003c8b408ce0b003fcbc08fe2f023f8bc08ce0bf00340834
  | 0, 2 => 0xffff0fffffc3f0c02000c7d3ffce0b0000343f7ce0b0dfc8b7ff
  | 0, 3 => 0x1d00dc0003f700d0fdffcbfcbce0b003fcbc083c26f20034034
  | 0, 4 => 0xff2f0f3fffc08f02c020300bc0ce0bf0c0343c3ff2fff3c03000
  | 0, 5 => 0xfdfc8b408ff2ff23c8b40831f40ffffffff0dd2003fcbc3f
  | 0, 6 => 0xce0bf03fcbc3c00d0fdff8bfc8ff2f0f0340834ce0bf00374bf7
  | 0, 7 => 0xff2f020c7d03fff2fffc000034fe2ff23fcbc08ffffffffffc3c
  | 0, 8 => 0xf0f3c2fc0ff2ff200003f4cedbf0c0003c0ffff023cff43f
  | 0, 9 => 0xd000ff8bfc8ce0bf03fcbc3cf22d0200003f70dd20d0c09008
  | 0, 10 => 0xf22dfffffffff31f40f00340370c02f033f6ff7f20d0000343c3
  | 0, 11 => 0xcf0bfd3fffffffffffff0824000d02f03fffc3cfe2ff20000000
  | 0, 12 => 0xd0f0fffffc831240f3fffffc00d00033f6ff7ff2fff3ffffc8
  | 0, 13 => 0xdd2f00374bf731f4023fffc0800000dffffc08ce0bfdc340800
  | 0, 14 => 0x33c2c34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf98c48bbd0200a90b242b70bb2fff0803eef56fa90f2f2b70bb2
  | 0, 1 => 0x880b24148f44d8c4ba42a40000de70802203c9cce4bf43ecc8f1
  | 0, 2 => 0xfff088aa63cbe8c42a40c6d16fce408015bd36fce448bd48c9b2
  | 0, 3 => 0x2180088003dff56ffffea40143ce4ba43bd2e909c76e755bfebc
  | 0, 4 => 0xa9022c2b70200f9bc4be310b90ce4bf4d5bc343ef4fff3eef163
  | 0, 5 => 0x26cbeef122ef4bf43e6352e21840bbffcbb2adc0802a43cbf
  | 0, 6 => 0xde7bf47bd3ebc10bf7ff393fdca90b2c2a408b08c4be42b73fff
  | 0, 7 => 0xa902240c6d02fa90f7fc003cbcde7ff76b50200adcfefbfffebc
  | 0, 8 => 0x50fbd2fd0ad42e40003dfcdefbf4d190340fff0905cef46f
  | 0, 9 => 0x10b000f79efd0ce42e43ecfcfd000d030003dbeadc2ac040d00d
  | 0, 10 => 0x523f7feb70bb231b40b042d02f8c4bf43bf2ff2fb8d5895bf74f
  | 0, 11 => 0xef4bfc3ffffbeefcfff9082440ad42e42b73ebcffffffc00344d
  | 0, 12 => 0x4c0c0bffcb9021040b3fffffc56f0803bf0bb2ad4fef3ffefd0
  | 0, 13 => 0xadc2e43ffcbf331b0003fff64d00040bfffee90ce4fffea40000
  | 0, 14 => 0x2a42cb0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 113 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 113 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 113 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 113 then wireAt i else 0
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
  | 4 => 10
  | 5 => 114
  | 6 => 134
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe0d9173ccbadd61fc7f88deb723a9d634f578e6449be567a454375102907e1b914e091c90624d2ba
  | 5, 0 => 0x6616cfa2640f930e630dec1a610028c5609723715f40a30b5e21a0ff5916b55258a3bdb7585a206b56453ed755cbafb44f16b2dd4daa0a8449fd11e1488c0b7d488750a8483f416b465417d64566e80945574bf343c98ccc3fa56a113c752ac63ba04c273b576e7937f55c2d371fd3e53223f7342f5055152bf6e8582b389eb12856b883279a239c2619c5da246b0ba32334049f21c9a7e91fe1b2131f65f6131e2cc11c1d0bdd271c3865231bce423c193d151218745f7a165fe773121c335910752dd710583560101530120f8615460e10540d0e0202b80cf639770cbc667e0ae04f5807e7754f0633712f058fe4650576dc48052e6d760187fca400bf72e7
  | 5, 1 => 0xffd7ecf4fdcf4d87fa0b22b5f719cdbee2acd566db2016c6daec3e88d72813b6d24569e3d0d5aa20cef783cfcec1e1d5c93f4e57c7110009c2fb9e81bca2d123b9f448faaf8f23e9ad97e301a950621fa6a9ff26a53daaa8a3afc626a07541ed9e01e5069cb1171b9b0e200c99b79fa698fbcee796ed3c66965ead859561d875946490149377c443935a9674928514f28fe4b7e28f6cddfe8a3bd7e0888075028463ee5683ab68de812f08a57e9f9c477ce331f27bde9db27b27a2c67a6f9a68761748c26ed96584
  | 6, 0 => 0x6bf371d96a6fe8176832be596199633c5ac8c95f5916ad995903314658fb8eb355d9e04752d3673b50ae33c75014fdb04ff25d8b4ec423294bf1d4da4a9c291149b4a8a748e71ff1463cb7eb460f770545dc8d8144dfc19e40f974af40a7d96c3f42ac8c3b576e793b388eb53b28c1d23afda5203adc66a73752c90a37397a4e3645a90035ad773a348c7616315a125c30d6ffe2303e70de2f3d662029ce8d8622bc7a4a228b45be21de4b0821c360111f5500e11e8492181d9a71c61c5f9d8d198a91a4179fa9b714f61bf8117b9b0a10c838450ffda3820f7bb9480e7023560d8a78630bf0396e0aea33540a68c5030983cf420641460f0585ac31053fdb7b
  | 6, 1 => 0xec224d2ae90d2a6fe36264dde35cd0e7e2acd566df139509dee4b000de5a4849dc5b3683db51547dd7c2ee4fd70574bbd0d157b6cfc0bdb8c9cc12fdc5ac41f6b98a0a69b88456d4b84d2da0b784616ab097d676afeef332ae962dd4ae223ad8adee48b7ac6dc0fdabded2d6a892be35a873e607a835d8cba3e855ae9ffac4cb9da81bad9bc5e50599d71d2298f2bb289001bed48f6d2d8d8ebfa1028bf6bb2a89bd03a786e30040836770ce82168d29809264e57f841ff87dd631057cb1d1a97c8fff5c7c3a39737b34c34d7b1ed6077620d9db759fbe6d756727aa7553634273f775a673774c1c735d5bff71f6c4627167d63b6e9aaffb6dfce96c6ccdcd16
  | 6, 2 => 0xfe6d716efa8c0fccf71d06d6f2ac3561f1fb5e05ec8120f5
  | 7, 0 => 0xe2354b11ddfd62dfbcaa8a54a7be4e767f7c32bb67219c70578aea253c08d0233b576e7918745f7a058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8205100001013108000086082400000080e200002024610000041200800000100c400000440e2000020860900000492108000048988400002000e200000000000000012200800006080440000104402000001c05100000c531080000000042000000000001001024010000080008800004080c400000080a2000008203100000100288000084182400004108d200000006208080000130404908610a60148314c4300
  | 1 => 0x8020000000c0100000004208000000204400000000c20000000c51000000062080000002144000000182200000000a1000000020880000002304000000100200000000e1000000c051000010831480000408044000020006200000820710000091008800000700c400002040a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80003043082040
  | 5, 0 => 0x2da38c6585cd58a5555134d245018f38d30b2832481c6144
  | 5, 1 => 0x3088d388486059f5507573de39d70c28d18c2133cc6c530d
  | 5, 2 => 0x75030531252688498c89332290c94c64c31390c4e130c210
  | 5, 3 => 0x30c3213534a62e20a78853212ce
  | 6, 0 => 0xb2ebcd4f34f1c72a0da71a31c2f368bd3bad36cae9a8da68
  | 6, 1 => 0x4eca4ca13d7132932c30ca7436d4f1a29a29c5332c33230c
  | 6, 2 => 0x313b2ca53cccc8dc73c0ca6cc53c69becd72b4da0db0cb8c
  | 6, 3 => 0x4ecc4c370a53c8c36c34da53b4ca75bedb1334db0db8d30c
  | 6, 4 => 0x32cc29d6c
  | 7, 0 => 0x134d34d34d34d34d3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 119 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 119 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 122 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 122 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 0), (3, 2), (34, 2), (3, 7), (5, 4), (20, 4), (5, 7), (5, 37), (38, 6), (39, 7), (17, 16), (20, 16), (19, 18), (50, 18), (19, 23), (20, 22), (20, 52), (21, 23), (21, 53), (54, 22), (55, 23), (33, 32), (34, 32), (33, 37), (38, 36), (39, 37), (49, 48), (50, 48), (49, 53), (54, 52), (55, 53)]
def r1sG : List Nat := [1, 3, 34, 3, 5, 20, 5, 5, 38, 39, 17, 20, 19, 50, 19, 20, 20, 21, 21, 54, 55, 33, 34, 33, 38, 39, 49, 50, 49, 54, 55]
def r2sG : List Nat := [0, 2, 2, 7, 4, 4, 7, 37, 6, 7, 16, 16, 18, 18, 23, 22, 52, 23, 53, 22, 23, 32, 32, 37, 36, 37, 48, 48, 53, 52, 53]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 20
  | 5 => 73
  | 6 => 57
  | 7 => 9
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef703036ef432b98dd87f3c59bc38f4999a4d9e67f5481077b8b7f6b6f9e9b02697873b268096aa84937873b3596f9a62f0b3c832be0cc81178a5b45133f84d20efb1dba06a86a2b05dad6330164d3b8
  | 5, 0 => 0xbb5cb50eb4dc377db1a0630faf5dab68a33a27b2a1e6ffbf9f75db9c95b54042915f76988cc44a178a9183727ce5968a7b26855a78395f436eb751996c191d906b3fb8bc690f618b66a9103f665eae296213d7b66197ff3460ff993d5ee044da5878d24c567e5ba75336203b507cb71d4e02c5904c4bbf0e49841e57473484a6456ddebc453857c841d46af741c21e983efc2d6b32a0c5d43116e1033010d62d2e5101312df9b9732ccc0a902c1f76d027f7fc6426fcfcb023ad25f11faf63de1af159761873462b16e4cd021587127d12e314db129b5c1a113c3c0a10f1d9f410c69dc810a4e081109eff430ee080df0e5085a70b344deb05f3c7b2015eb384
  | 5, 1 => 0xebfc4092e085f5a2dd87f3c5d8ab405dd6e4eb37cdf9acc0c6aa8b6fc50a3a1dc437da08
  | 6, 0 => 0xfc89f3b2fa5cabccd619cee1d6128b22c8f7905cc1ead472bc67f6b4bc1842caacc825b8ab07f9e6a82ef62ba6bd2373a3e41fb8936795648f1cbef18ad5df2887ac81338544b8f7807acd3e7468deda6f7eb70a6e71fc026b4505db6959079860769a715eeb8f22595aa6a758c6eea058884692568436f953a251f45276fd384f577b814e2c26c549074e7a44a985df3f65ad7e3e5066413d7cca673c5175ab3aa3c6ac39f23b4436a95e2931d366d82de1b1662d32edb226f894a925afe322245cbb2f20e942121b3fc82615f2d63e1085cab81056e1ad03b8edb3021182490176ab71
  | 7, 0 => 0xd8f9f2699661eed378d9ffb044608fe22932dee32659db28236d2b7b11927a610322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00cc00000000f000f000f000c0cc00cc00cc00ccaa00aa00aa00aaff00ff00000000fa00ea00fa00eaf000f000f000f033003300330033
  | 0, 1 => 0x5001500050015fa00ea00fa00aafc00fc00fc00cc00000000ff00ff0f000f000f000ffa00fa00fa00eafc00fc00fc0000c000c000c000c0
  | 0, 2 => 0xfa00fa00aa00aaf000f000f000a0f000e000f000a0ee00ee00aa00aaff000000ff0000f000f0000f000fff00ff00cc00cccc00cc00000000
  | 0, 3 => 0xfa00fa00ea00eaff000000ff000fcc00cc003300330f000f000f003ff000f000f00000cc00cc00c000c0ff00fc00000000f000c000f000c0
  | 0, 4 => 0xff00f000ff00c0f000f00000000000003f0000003fff000f00ff00000f003f000f003f00000000000033ff00c000ff00c0ff00ff00f000f0
  | 0, 5 => 0x33003300330000fa00fa00fa00aa000033000000ffff00ea00ff00eaea00ea00ea00eaff00cc00ff00ccff00ff00f000c000003300000033
  | 0, 6 => 0x15001500150015f000f000c000c0ff00ff00ff00ccfc00fc00fc00fcff00ff00ff0000ff00ff00ff00c0ff00ff00030003ff000f00ff000f
  | 0, 7 => 0x3000000030ff003300ff00001100110055005500000000ff00ccff00ff00ff000fff00cf00ff00cfff00ff000f000f0f000f00000000
  | 0, 8 => 0xcf00cf000f000fff00ee00ff00aaff00ff00ff00f0030003000f000ff000c000f00000cc00cc00cc00ff00000000fc00fc03000300030003
  | 0, 9 => 0xff00000000cc00ccff00f000ff0000ff00ff00fc00fcff00ff00c000c030003000300030ff00cc00ff000000000000330033
  | 0, 10 => 0xff00fc00ff00fcfc00fc00f000f0fc00fc0000000000000000f000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32602844065cb0540654a0542648284422188044060428f406182004062830540638085406344044040428c4060828b406280854062440440e18284406080804
  | 4, 0, 1 => 0x2604e844061421c406182844066cd044
  | 5, 0, 0 => 0x604c0400a0d3180a1141810a112a93026820c5069028416a840850831419334105a93080058c5062408508a0c085088d48830c14228302142225068428416a8019b0a1141933e042a833c042845
  | 5, 0, 1 => 0x640c08508ac49810a1149814c682283601000b506042005ea0d701361540980a106283021422d506b00ab0aa655010a1141980a105aa02698d045021422818aa41810a114185082d42834e042845
  | 5, 0, 2 => 0x64c0857aa815260a115983026822b3021000c5660c20016a0c08508f15d8302142283741420b5724c28470a0c9810add49816c402283021828456a1c08508ad41860a1149b4101062b306055855
  | 5, 0, 3 => 0x64c28488a0c0c30a115a9102402291264020b56a0c28416a0c9940a2d59830c142280060808546a0c08400a0c0c20a1159835c042a9302142415064c40480acc284163141810a11fa837c042005
  | 5, 0, 4 => 0x3921420b5260480490a001860a1101938e142283265c28b507180940ab1419b0a1141932e04028360042005
  | 6, 0, 0 => 0x720c985082d89810a10650600449812011500354042846660c085093d81aa0e04284600d41810a1140032604a055000c09b0a1149810a1064e6000e6810a11660326042846960c9810a11888354042846064c084002d8193021424a6
  | 6, 0, 1 => 0x4e8810a114003265c08556a441810a11800360042845220c985082d89b4021420c600a808508314193681420b6000d505082d41b0021420b6220c98108019a835404284600809a60a11419368042006000d5010801419368044046
  | 6, 0, 2 => 0x2604284003189810a2020c6064c284002d81930a2020b6004c08400314003261000b526d28810a11819302142486064c085090181aa021420c6074d5010a118193a4042846000e4810a114003021424f5660c085082d81930a105b86
  | 6, 0, 3 => 0x327482845064c0b60a1199a006042846000d805082d41aa02602846064c290082d9c8326042846400c9b40a1181aa02982846
  | 7, 0, 0 => 0x88326042846064c085082d803306042845064c0852011819302142006064c08510118003261420b5000c9810801500326042846
  | 8, 0, 0 => 0x326042845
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
  | 0, 0 => 0xfeb046098c7e2c835ac398756b656dbfff04609deff7fef18fc5f814a78cf1
  | 0, 1 => 0x10804009deff7fef5affd970007dcfb39c0e81fdeff7fef5affd9263180300
  | 0, 2 => 0xef7cafb78c7e2fc318fc5f87ffe77dff83ff8418c615c2fffc39876b582304
  | 0, 3 => 0xef7cafb7f07ff0af5afd7fa9ce074dfc63f1641ad608c13fac1182631f8b20
  | 0, 4 => 0xfe3ffe418c600c00070006ffcfffc2439c0e9be00000347f8fff907fffabf4
  | 0, 5 => 0x294f1841deff7fec050006dffbffffbef7cafb7fd7ffcbbfffd59200a000d1
  | 0, 6 => 0x108350498c600c03fffff976b5ffbfefffffe49fffffc93ffc1382fcfffc2f
  | 0, 7 => 0x1a1f2fff080000c4100007dc2afffffe5ffffffcbfffc3b879ce02004
  | 0, 8 => 0xfff0ee1fffffffffffffffa14a0540bc63f1641ad61cf7c003ec7d14a00401
  | 0, 9 => 0x1b60001402bf8fff907ffffbfefff04608001e23c3fafff9200078cf1
  | 0, 10 => 0xfebffffdad7eafd35ac1182000788f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80a0001ce7f0f2000d79a7529642c8ffca0101ca7f0f239cfe1fc7fe50cb1
  | 0, 1 => 0x1ac0786fca7f0b239cff9e7001aff7f18c0780fce7f0f239cff840001ac348
  | 0, 2 => 0xe72e8591ce7f0b2394fe164529642c8f83ff801ce14f21fffff9e700000000
  | 0, 3 => 0xe73f8791f07ff01c00006188c603c37e73f8100006b0d23fc28040701fc348
  | 0, 4 => 0xff3fff91ce1402001f0005bfc7ffc001fc0796e000000c7e0fffa47fffc3f8
  | 0, 5 => 0xffca1901ce7f0b201f001fffe9fffc8a53d8791f07ffd3bfffe1e403e000b1
  | 0, 6 => 0x5ac2786fce7f0f23fffffe7739ff3fefffff901ffffff23ff28640fc7ffc07
  | 0, 7 => 0x7000161fffff2016b4de9b801aff4efffff90ff1fffd3fff29e438c600000
  | 0, 8 => 0x18c0780ffa7ffb23ffffffc0c603c07e03f8000006bcdfc00d79bf0c600c01
  | 0, 9 => 0x6fe006bcd3bfcffe407ffff3feffff8791ce1402c3e0ffe0000000c31
  | 0, 10 => 0xff3ffffdce7f0fe39c28040001ac378
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 84 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 84 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 84 then wireAt i else 0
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
  | 4 => 5
  | 5 => 115
  | 6 => 136
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa0bbc53355e0864d53fb876a4299d2263406938f
  | 5, 0 => 0x74ada41f70441e396ed937216c7176086a8e60ae69c9c4ab6930561c6839872867ec4dd86560836d63502a115f87cf805f05539e5eeb8f225ee665c6588846925308937c512dba7d50e8c5634f7fd87c4f1bb6794ce2e40a4abd8c8049369afb48447cd3451f143f3b692ddb3b0832f039fd607633115d7a324cca4631e2a7e72fc3c6682c912aec2c6206e82c51bf6c2748eefc25afe322241ad7e8236d2b7b20e942121e2da31e1c7e4f4e1ab2d628199d1172138c478711d274d711927a6111477f061122086510d7a64f10a4a0a4103fbfaf0c8ccfdc090e0fc8076c22010721bfeb05f74db205c065ca04ca7f9d049850f803d5085d0329a3ab02d6e978
  | 5, 1 => 0xfec9ef8afc89f3b2fb2212fbfa627befe9e6352ee59b5ebbdb2fc1aada218f78d6cab792d6128b22d580fe3acd14d12eca4de948c4f09bccc1c3a5a5bdda63d7b98f8d64b5929be9b56a2eecb04d3b1caf4377c3af06e65cae605594a7b4dc4aa78fd22aa644f84ba5e2e6eba58d915fa1cccc1a9d35c0fe9893590f9816e5b697c7f141972756029609884a95bb889d9408603b92b57b1f900c4ea58d334aea89993957887a739f885206a28738f4c58450b0e283e0d783815f4ced7c2e82ec79fa049d78d9ffb0756526df
  | 6, 0 => 0x4cb41cf049a9e3904973cb5a477f15a4459eca2345876178445c4c8f441b9413416dcc4a41189b3a3d2f91173d22f5d73c7becc63c0548d43c031f5737f33d3e37b848e43580ea2a331fa086326207383135faf82f7892332b4844bd2b02e9f02aa13bac2932dee328b2eab9284bd6bb27c6ef9a272081ff26f831bc25dd97ca25cd91e92573a1f82485f87922afdb28221606b121ce839f2182bb7620430dda18a5906f1831440d1757a8a7153da8bc14a6b23413d1ffbe13c0a56111cc4055113d355410710c500fa80a5c0cefa4f90ccf06a10a5e13fe0a1c195a09fa3b3c0728131f04e9a55004a480a003f2196303de457102524f2001e5f44701c448f9
  | 6, 1 => 0xbc5f6c20ba154586b81aba69b14e5d99b0102358afc2ea08ad371f9daa84bb06a96ded2ca6dc21d3a6a2efcea5e2e6eba3c9ec13a2103d09a13b8999a0dd3c669ced096a9b079ca99adf2fac9a1405af972756029661eed39495390991bc354e8fd40b788f79c49e8f028b4c8ecf85a18cef5f288c5f2bff87e8588e861e2514854ca4e8815488a8811e803b7fb17ead7df95a5e7dc654b37cf4d4877cd87af27a847ae579ebcb45783eeb3e75a9ceb2744373fa737c8a9572c2b7ec704b57ba6e01e2966c5436476beba3996b70d9b5692d799668111a2b66643a2463502a115d68cb145996289b57adc6a0566a0354551d18f75246f9235118d6724f3d47dc
  | 6, 2 => 0xfea998f5ece08e9de80e2744ca4e242cc5095a34c2da6426c1d0a0cdc0aa4293
  | 7, 0 => 0xfc6186b5fab4a6aeede69525bef1a836ba2e0454a5e2e6eba3f876e6963660d167d0cec23ed527902352f7d6199d11721249c6e8114541110ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c0510080051300800004681c40000244c02000011a031000010930480000648044000021484201000244090000000314404000100c400000008c101000822010000091130800000000000200000061010001c011000000e0188000000014202002400e2010020846900800000384040000000004000000000300122031000000e01880400030144020041081200a211a46180d20c5310c04a84691860344424c1300
  | 1 => 0x84101000006208080000130400000010a20200000411000000007080000003004000000182200000008110000000468800000010040000000042000000006100002106290080101230804000481c4000020406200002182090000081008800000000000000314c4201001920310080101310804004281440200304c02000010a03100800122348000048988402000180e201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40c2040
  | 5, 0 => 0x24744921645551348b45140f24b18e34530b18a109207185
  | 5, 1 => 0x4618121492087882887c924779d45c21b6893586196135c9
  | 5, 2 => 0x2281c9aa1229a269279893489444482112244448c76a1891
  | 5, 3 => 0xf22f20f54922e1c8bab722b6c26b
  | 6, 0 => 0xdf4a76d35c08d1126958dc33208c48cb0350454408248c70
  | 6, 1 => 0x5b920dc79d792b3e0d374291349ce9475429431278cf4350
  | 6, 2 => 0x411e31430c72c70c10409251209c70cf1c4aef1e96c4a239
  | 6, 3 => 0xc11ef1236231478429f30a4d408dbc370c72349430270c0d
  | 6, 4 => 0xa70233348ef7
  | 7, 0 => 0x29a69451a69a51a51451a69469
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 73 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 0 = true)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(34, 2), (20, 4), (38, 6), (42, 10), (46, 14), (20, 16), (50, 18), (20, 22), (20, 28), (20, 52), (54, 22), (58, 26), (34, 32), (38, 36), (42, 40), (46, 44), (46, 62), (50, 48), (54, 52), (54, 62), (58, 56), (58, 62)]
def r1sG : List Nat := [34, 20, 38, 42, 46, 20, 50, 20, 20, 20, 54, 58, 34, 38, 42, 46, 46, 50, 54, 54, 58, 58]
def r2sG : List Nat := [2, 4, 6, 10, 14, 16, 18, 22, 28, 52, 22, 26, 32, 36, 40, 44, 62, 48, 52, 62, 56, 62]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [50775875256834]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 4
  | 4 => 69
  | 5 => 181
  | 6 => 101
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xab901c405958b31155a84f220e6a8102
  | 4, 0 => 0xbc321a71b1e67ea4afc382c9ad303cc3a9906e159a689e6192e9181f8ff41e248a9e98e2877177ae7f040a5f7be7437d7aba984877b624b971ebba13700c6b636afcf25b6ae0c9116aa87ac567b2474964f1ed115e17d9295a128b7f5128c66d47bcf4894738cd254661a8cd4584c5fd3cb15f283bcc762f3ac617f336d9c2953693ff773508368534dec97534a5b39632a8b14730532eef2d7d33df279e13e6260a43e42596c97023852e98215fc3371e4c24591cedfde1158f6a79151f217912a7948410d8beb90fc43a420f75f0ae0f2f57180f24bf9b0ef527b50d0271cc0c182a140ab2c4dd09a0c43e08863c4006a7bc6403ce1c34037b747201eecd84
  | 4, 1 => 0xfbc7d744e4de4054d0791916c5303a3bbc615c06
  | 5, 0 => 0x2d9675162ceb4cbb2b4b67b32a7ab72f2a71f3672a685aec29426f41293ed89f2914f3f427262857268fce3e2495b66f23d8f7801fdcef291e08ca5b1d6940e71d1960e91d1697e41cf4aad71c4bdd5c1a5906b11a3a08f219d4c67b1950b3aa1808b75d18044fc917be5a6e17b67eee16b6ec3d15b3981f1567f53f1498939e1342247e13171e1c117fa3d5101075300f9fb8430ef75dc40e4cfefa0e2272750df9f5cd0dd77d6d0d9859fb0d969a490d8b5fe40d2698010c18cef30b039c260a3872b509c3cba908cbeb1608863c400834215407f9df3807cd8f6e0765a350058e2608057b8d7c04d4737d03ce1c34038ba2ac01b1090d015b3c490053c3c8
  | 5, 1 => 0x68a0cdff677061c2674d984465bfd43863c6559d6117b1d85f5c2f6c5efef69c5e743ed65df0d2065de4f8395d3a2cd05d02039e5be37f315aea7fe1580dd1ce54e6fa5d53b32f76536a863252fbde335226888851db45435184d7a9513189b450026b9f4df9d3374cea6b2d4b908f5d48ec748647662d0e473ad3084584c5fd45526fa6444b92d343d1f3c543a59c58435573b53f37539c3f18242f3d6713523d3226d03d2b0f413be9d4a23b8c9aa93b845ada3acc42ea3ac617f33a8166bd39f42960397f032a3864d2373760653a36ef63dd36a9a0bf35fd12b2359d0d1e3501bd0833d96c803352386d316304a6313efe7130abf9e22f205d7a2db4e543
  | 5, 2 => 0xfc5c2097fa3924bce5580520e09fe514dd052d86d99ff7a7d7a932b2c5ceb85ec3abbc83c2698b6cb529a815b448b408aed0d5b3a91272fba8672874a6d151d9a6442c99a3339937a1adbd11a166f9cea1374f709c0e03b29815c15b97600d2095bd7503936216798ea2d2028d4f61cf8c4b77dd8c1266c88b24004f8a9e98e289216adb878a2f2185f9061b84dd6e9a82b6317d80d6e2cd8072919e7fb97f427f8b7b1d7f775efb7e6759967d8f53847c1793ac7ad8517c73b47a9271ebba1371482d8f700c6b636c7c81966a11ad5068ea8c76
  | 6, 0 => 0x68cf341768a0cdff62a5bcad5f87fa5d5f0e35915dce554d5cd68481586bdc5854ae14a851db45434ebd82f34e43be274ce1e6e64c93db9b4b4bde274ad47ae34a70dfc0492a593548e9f6c24822e587473ad30841453e963be4ac673a8166bd38eb2da836c831cd345db57f3430462c33f56268339225153330c9512d8b32a72ceb4cbb2bcc839029e206dc29186e5426d2e27b2495b66f24708675226651e71e20ac6f19b565d91943b97d18c456a217b655ee167ceffa1543760313afef9c12a1467011b6feb810c692c60f0569e00e1bb5fb0de22c090b193d6e0b085aea0ae7630607f9df3807ebfddd064671b605ae739b04e11b6402587f5e023b7c80
  | 6, 1 => 0xebacf163dc4a21ccdacb947ad7c1ea25ca011d10c28db1a1b1c33a37b02713baac1b3a35a8e9e0c9a82a848a9f5c9c509ef53df79ec97306979de81297600d2093dd575c9373b4d78f4fdf338b03fdee8a2be4648634cdb685d4c82284dfda7982b6317d8176b9757b4d420b7b35d1fe7aa9ae6b796b456976a859d5725c789071ebba136e1a51bd6da0fbeb6d4e52e86a90c1b5
  | 7, 0 => 0xef945754e96adfeacd2bd370bc615c06a21300479e7b792b85d3f3cd4a8681082957f7c71a38d81402274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2222222222222223111111104444444682800002828000011111111444444440a0aaaaaa0a00001540154015401540282800000282aaaac444444444444444
  | 0, 1 => 0xa0a0a0a0000000011111111101010102a82aaaaaa82aaaad5045544550455440a0aaaaa0a0aaaab5445544554015402aaaaaaa800000005505550555055505
  | 0, 2 => 0xaa0aaa0aaa00aa015555555404044444000000008888888d0505050404040408888888800000001540154015511551000000002aaaaaaad555000050500000
  | 0, 3 => 0xaaaa8889515151500000000222222222aaaaaaa8000000044444444aaaa00000000aaab41414141414141428280808282800005505550055055500
  | 0, 4 => 0x80808080808080815151111000000002020000020200000505005055050050500002222aaaaaaab5151111151511110a8aaaaa8a8aaaaad151000050500000
  | 0, 5 => 0xaaaa0000aaaa00001414141541414142a802a82aa802a82c54555554545555508088888080888880404444404044444282aaaa800000005454444444444444
  | 0, 6 => 0x80800000a0a0000000000001515111122222222222200005050000054544444aaaa88880000000111100001111000022222222202000005050000010100000
  | 0, 7 => 0xa8a88888a0a000011111111111110102828000020200000545454544444444402022222aaaaaaab41400001555555540000000282800005050000000000000
  | 0, 8 => 0xaa00aaa0aa00aaa15401540154155416aaaaaaaa22222221111111155555555aa00aa00aa0aaaab55555555414000028002828280028284444444444445555
  | 0, 9 => 0xaaaa8888aaaa000004040404040404062222aaaa2222aaa8000444400004444aaaa8888aaaa888951500001515000028a88888a82800000505505005055050
  | 0, 10 => 0x88880000000000015554000111100002a2a28282a2a28280505050505050505aaaaaaaa2222222341415555414155540002aaa80002aaad555555501010101
  | 0, 11 => 0xaaaa000000015554000044440002aaa8888aaaa80005555000000000000a0a0a0a0a0a0000141404041414040408888888800000000101555501015555
  | 0, 12 => 0xaa00aa88aa00aa895401540154015556aaa80002aaaaaaac444000055550000aaaa0a0aaaaa0a0b4141414141410102a802aaaaa802aaad454545454545454
  | 0, 13 => 0xaaaaaaaaa8a8888945454545454545448080808080808085555555550505050a2a22222a2a222220000000155540002aaaaaaaaaaa80001111111111115555
  | 0, 14 => 0xa0a0a0a0a0a0aaaa1414000014140002aaaa828000000001111111110101010a0a0a8a8a0a0a8a800001414000014140002828000028280505050500000000
  | 0, 15 => 0xaa00aaaaaa00aa004444000044440002aaaaaaaaaaaa22250504040505000008a8a8a8a8a8a8a8a0001555400014142aaaaa2a000000005050505055555555
  | 1, 0 => 0xa0a0a0a0a8a8a8a85454545454545456828202028282020050505055555555520200000202000015554141555540002aaaaaaaaaaaa8285555505055555050
  | 1, 1 => 0x15555515155555152aaaa8282aaa8000000011110000111100000000a0a0a0a155555555515151520200000000000000000000005055555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x205063020504302000330201003
  | 4, 0, 0 => 0x21e000b402051d1c41b021a00409021900409180500409170500416020500402051315402140513412050011410020f0e4090d000b4090c050040902070b4090a05004090805074
  | 4, 0, 1 => 0x222251140902300042f02002e4092d0500409022c2b40902252a4090d002940228051340226052740908000b40226052540902240040205002340902222140902200740205001f4
  | 4, 0, 2 => 0x9023f2540226000b40902053e402053d134023c051340205003b4023a00394090d3800402003711402260507402050036409020535409023400433020532409020531402050e114
  | 4, 0, 3 => 0x90c000b44502130b402070b1140902004842f021a044090d070b40947000b40946050040902222544502054440943050044202383140941000b40902054040902000b4090805004
  | 4, 0, 4 => 0x2f021a064090d05074090249074090541004090205004
  | 5, 0, 0 => 0x902000b115090255050052f08005411500090d000b453090205005092f025200533021a050050902000b5152f02261a005502f021a005094f021a325000902070b4092f02274e509021a4d4c5094b02000b509024a0f005
  | 5, 0, 1 => 0x332f020500509025207515532f021a59509020513275095d021a00509021a3551542021a38005095c025b005092f025a0750902050059509021a00585090205005750902051325545021a051352f56021a135021a0507115
  | 5, 0, 2 => 0x902053d00509650205005021a00641150963080054509023c050050910021a0e5092f0262005090d1a000b5096100545150902602751509100205005090205005f5095e021a00502050054115092f1a4100509021a070b5
  | 5, 0, 3 => 0x92f471a00569090205005422f020f0050902050039509020500445092f021a685090205380750902000b29542090200255092f671a005021e1a0051509024a1a005095c611a005092f661a0052f021e1a27509080500545
  | 5, 0, 4 => 0x975020500509081a00515092f021a745092f0273005090205000e50902220025502051d00115090205007250902000b715092f08007056f090205005092f026e6d5090205130756c10020f00509026b05005090205006a5
  | 5, 0, 5 => 0x9021a07715695c021a0756c09020507545090205075020538001152f021e1a0750902053207509021a007a5425c0205005792f021a00502780500115695c021a355092f027700509020f0507500090205314092f0200765
  | 5, 0, 6 => 0x90200130b5092f0a1a005090205004e500090d05004092f081a07509020500515090205077e57d09020500509020054715092f027c005090238000b509021a0531509022c000b50902057b005332f021a00500090205354
  | 5, 0, 7 => 0x963020054509022205255450902000b509025b00515090d1a05005023a0500115090260052750982020054509020f000b50963021a0756c0205001152f021a1315581090205005098002050752f121a00115097f1a00515
  | 5, 0, 8 => 0x9081a050056c0902050e50963081a005098002000b509020500715092f025b07542090205075092f025a0050902050084509020500295000902000b40956020500500090805004090205078354209020531509020500215
  | 5, 0, 9 => 0x902050088509630205005090205380052f0287001150902052c005091a4100515092f1800765092f0805005094f02050050902220507500090222254092f0260865020500111c5092f0285075092f2d1a00509021a000b5
  | 5, 0, 10 => 0x9023f05005452f021a44545021a13515021a0751115090205001552f023c1a135090207545150902520071509611a007154502050013509471a0051502050007115092f0d1a0050902260500509020500895420902000b5
  | 5, 0, 11 => 0x45020513400020507114090d05000b5090205070b509022805005
  | 6, 0, 0 => 0x92f021a00156092f021a14006092f021a004c669092f021a0766c092f0200276092f021a008b609021a0500076095c021a05006092f02600500600092f025200542092f020500669092f021a3568a092f021a006092f021a850066c2f021a0f00600092f611a005
  | 6, 0, 1 => 0x69090205005092f021a001c62f021a00116a6692f021a00116092f021a002560009024a1a005092f021a008c6000902005451509021a005111669092f0200546652f021a00116092f02521a0060009021a07515092f5c0205006094b021a00516092f021a00866
  | 6, 0, 2 => 0x2f021a0711569092f020500609021a0051716098d2f021a00600332f021a0056c0910021a00642092f021a00600092f020076545092f021a136092f021a07116092f021a13326092f027b00546092f021a0751609332f021a00609021a0054516092f020054706
  | 6, 0, 3 => 0x9021a0013516000963020054509021a050051609021a05000b60009021a05075092f021a0057600092f080054553092f021a0060009020500115000902050051500090205000b50000090205074098e2f021a00600452f021a135092f021a00766092f026000276
  | 6, 0, 4 => 0x2f021a1d00116092f021a0072609632f02005460009021a000b5092f021a13076092f021a050764509021a00516092f021a004460963021a0054609021a003251609021a0f0051600000902000b4092f020500516092f081a0054609652f021a006092f023c1a006
  | 6, 0, 5 => 0x4509021a05006004509020500509021a050013609802f021a0760009020f0500509021a05380060009020500135092f021a000b600092f0260275092f021a7b006000902053800545092f021a0760980021a00516092f021a32076092f021a0f07609752f021a006
  | 6, 0, 6 => 0x42090205005094f2f021a0060980021a050062f021a00111c60009800205005
  | 7, 0, 0 => 0x92f021a00136092f021a050060009021a050050000090205004092f021a0051600092f021a0750009021a00515092f021a00076092f021a0027609802f021a0066c092f021a00645092f021a006
  | 8, 0, 0 => 0x92f021a005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe8bfffff301e8800000cfefff1c818301003ffc5d
  | 0, 1 => 0x369053ffc5dcfe1773f85dcfe1771c818fff1773d859
  | 0, 2 => 0xcf6167ffc5d000e88da414fff1771c818000e8be0fe2
  | 0, 3 => 0xe8bffc5dfffffc00000f83100da7b6301e8b3c858
  | 0, 4 => 0x369053ffc5d301000c57ab000e8bfffffcfeffcc07a2
  | 0, 5 => 0xf83f8b25bebc76067ffc5dcfe17400000cfe177ffc5d
  | 0, 6 => 0x301e88003a2fff174c07a2fff177e0c40fff174c07a2
  | 0, 7 => 0xffffffffc5d301003ffc5d000e88c07a2000e88c0400
  | 0, 8 => 0xc7a0731c818fff174003a2c72063fffff068053ffc5d
  | 0, 9 => 0xfffffc00000fff1741f01dffffffe0fe2301e8b3a854
  | 0, 10 => 0xf83103e0c40febfdb25849fffffcdf7bf07c077ffc5d
  | 0, 11 => 0x7c077e0fe2f83f8be0c40369ed8c07a20000001f01d
  | 0, 12 => 0xc7e0771c818f83f8be0fe2f97facda7b6c7e077fffff
  | 0, 13 => 0xfffffcda7b6000e8bfffff301e88003a2fffffc003a2
  | 0, 14 => 0x369edb20840feb150003a237defc0500906805325849
  | 0, 15 => 0xc7e074003a2fffffcda7b6fff1741f01dfff174da7b6
  | 1, 0 => 0x369edb25beb369edb25beb000e8be5febfffffffaff6
  | 1, 1 => 0x3ffffffebfd800000000e8bfffff30100000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5bcc8a90122b41e016fedd4bd6039c918b429fe90cdd
  | 0, 1 => 0xb6880290494efe5ff9c95d4be1ffffb18ffc803bd979
  | 0, 2 => 0xef6463ff22200048ada694a400039cddd0037fff0780
  | 0, 3 => 0x37f6da200a437fc00cddfc087eda796b69e03bc978
  | 0, 4 => 0xa41252d0200a41202d578903f7fed0fdd5bedfff0780
  | 0, 5 => 0xfc3f8125596e76467bfcff0021752f0224bc002d0edd
  | 0, 6 => 0xa4160000ddda43302d0fddfc080290cc0a41202d0300
  | 0, 7 => 0xb41e0290cd4b41a02daedd4bf7fed0fff001602d0200
  | 0, 8 => 0xe7a47b9c979fffb756ffffe725ffff780a6845a90cdf
  | 0, 9 => 0xfc3f8125020a7f37c0001dfc3ff6d0fc0ffde012a876
  | 0, 10 => 0xa40003f0ec0b6bf5925869ffcc8adf79f03c07fff220
  | 0, 11 => 0x3c003f0320ffff83f0200b69e02da7825bc8012f03f
  | 0, 12 => 0xe724779c91ffc3ffe90de0fd7fa6da794e7e47edafdf
  | 0, 13 => 0xffff77ff7b6128c0bff796ffde8800de0ffff816f33f
  | 0, 14 => 0xb69e7d20860fe88016f302b69e7c0500902805925000
  | 0, 15 => 0xe7e46160320fffff6d0780ed73f40f016fe8802dafff
  | 1, 0 => 0xb6bf7d6fb6bb41e5125dff100c03f5fe0ffffdbfaff6
  | 1, 1 => 0x3faffffebf800f00200165bfffdfa400000087f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 143 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 143 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 143 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 143 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 79
  | 5 => 189
  | 6 => 94
  | 7 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x974ea81d5fe22705
  | 4, 0 => 0x934f0a5b843f37bd7f90409a7ea777d97b482e4575ecc5616884e02368597cd6649473655f4e2ba05ea996bd52fbde334e43be274cb16ed44c22f94c4bfc2b614b1b1b3148a31116486aa406486a9e7a4323ac7c400cb8613ed5ac8e3e65da883ccb23693c3fb294398ffe0e3888639a318ce464316181173106908d30d28c522ef1126a2b871ec52b414fc02b291ee42b2825e22b15ec732a8cf6f72a1ae8c729ef857a27f7ecec27cc899f275d1d1426bad13e24c2a81a24c1e03420aab12e1f47302f1c0408b61a33382214d3abbf1172a2bb114501e6109e40aa0b270e170a00a71e099a1f9b07ddab4305965fb0056afc6304a79e8b046b983c0251a9b9
  | 4, 1 => 0xff97489aecfb0302eb1616bfea202436e47dca2fdc452f4bdc10ff9fdbef4caece7c52d4c5254205bbb4b4d0bacf0cb3b76fac649faa82439799b54e
  | 5, 0 => 0x2755477b261cb16d255adc752430a179212ffa8e212e88f52059c2491f23464a1f216cd71f1b9d6e1df507d01c671ebc19df4a8019943376196bb9931940564617f23f00179aca1f16151898159e65bf14c8c2261407adf81394e6e7137f825412cd41641215a8dd10c217821089b1ae0ea3c7480da455320d76710b0d6f7dc00d4243070d2a90660c99170a0c0b9dd50b7aadda0b06c7b70ab7b07b0a9ddb370a1d9d050957b1ff0910752f0817e18207f34c8b07e26a0707d8724f06e624b506df04f306b3a1a6063cba9a062a1e550621a547056afc6304f90bca04834add0459efa7042e8c5a029a8e1d02565641023b7c8001fae8b001bb2a8100c93a16
  | 5, 1 => 0x6812476363e501fe5f7fcbca5f6435d65e436e8f5db045455cd684815c62097a5be844ae5ad761f75abd0e255a7eb19e5a3862225a370fb3598b53d75815664757acab97572ea8c854df598f54ae14a85457c9a252291b525172f33350ce4c9d4ff9b6ca4ff65c5f4fb3757c4f5999784ebd82f34d64681d4d3904d04d1198cc4a5df82d4a0cea8d4825ed4447483cca45ba42e742cb4236419d03bc401b8e3a3edeb1c23d61f2063c99f0b33b365f453a8fd3423a6cc6bd3a2c7bed385daa823682182c36753d5035e357eb358d441b30d28c52300ad86e2c2707b22b2825e2297e844029699ce028e5b93a28a503c9280d8e3427d1486327b8c5702787a03e
  | 5, 2 => 0xf7bfe540f4d1823ceef717aeebacf163e7c1376ee6d7bb7fe1037268df820267d7a5a397cd2bd370cd1b6480cc3a415bc6e0b177c6bd79d6c32fbf93bf67c0bebc615c06b739a49fb392bbfdb2bd9d21b074f9adad0122d7ac6df98daa95ccb7a50493a7a3aabd63a3157dea9faa82439e7b792b9d4b957b9ce929d89b52d6359a29176f98dacc1a943b944892e045f9913a23c990cf0286905ab8048f50c6b88e9d958c8cccfdc18b6dcc6389c7b91288e7ef4f85d3f3cd83c729ef813e4b917f9a0d737f90409a7f28cd6e7c7c4b237c02865777ffc58e7645548670e26c3270aa0c766cb2bc186c3bc3ba68a13c286814cba0
  | 6, 0 => 0x861b12ef818518767b482e4578dcbecd715531f56db4f8616d738d916812476360f9d286608aba8b5d624b6a5c4358d95a555809582b078f4d61069f4a8681084a5d770a47cc3cf745093d4044bac60c42a4d7b04217d4dc41ec718f41682c4a3f2ed2b23c2f2c4e3af0c4b73a7cbc833a57df3a3429a5a1314d5d723121fa252fbab18b2f8e5a1e2b3a08d42b00e1f529fd525228d6cd9d27dd5e9b21fd93331fc573c41f7c0f2b1dec13431d27bc371729a81a16fe44cd133c174a12461eb011331bc90fcbd32f0f9f7bc20efafc5a0d603d620c99170a0b5e997d0b281df3096d5347095c70c30838bf6e07715fa306c62254065f30b00633cd630043396a
  | 6, 1 => 0xfd38dddbf70f6671ea202436e171decde106bd8adf8881bcdd789f2ddad059f7daa5b390ca05e28db4cb6d34afb786ceaf3f809fac1fffb2aab66ca2aa6ecab7a7e4669ba76663cca403bdbda400f5caa2130047a02e17639f91547c9e0b5b939a44a59197873abf93787a548e7760288d99ad0a8d40e429
  | 7, 0 => 0xb0c2758f616ad6cd5f32b75e3a2c7bed20b8053b1a3d9d9112ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4090906000014484300c00008a814031800009513484300002a0420046000051109304c0000a4a1a24180000d143048300002a2421806000030448300c00002401c01180001502100e30000000091084000035484008c00008a90826180000d51208c30000298209086000013412210c0000029080718000002048843000028086908600001204d038c000068a1842180000c1210c03000009086082600002100e008c00008a908201800014c2044830000028468906000021091008c03200a908072003641640484400
  | 1 => 0x408904000000104204800000021a4210000085048843000002c869086000005484008c000042908011800001642041300001a2420046000004500210c0000a4982241800015130484300002a2030146000052005038c00000009003100001500140e30000280868906000052041008c0000a212260180000d50488130000108688046000042484100c00006a82442180000911200e300000a2420146000043412210c0000a6202421800010443081300001aa4201c6000000084028800006a90826180001512100e300
  | 2 => 0x1014400000008d230800000012001100000001344c20000000269084000000041210800000021a241000000023406200000000700c4000000085028800000009001100000004108d200000002881440000000c900880000001080710000000304c020000000000000000000108134800000001c01100000001448020000000420044000000084100800000020242100000000488d20000000861024000000108104800000020046900000004008420000000800904000000048200800000009046100000000000a100
  | 3 => 0x822000000000008400000000046080000000000e1000000000098200000000012040000000a00510000000424c1200000002898040000000d10088000000014031000000030484200000008608240000000020188000000108601000000010440200000000000c2000000084030800000009a031000000021484200000004800c4000000091038800000002203100000002400e20000000090904000000006028800000010a0110000000234482000000026814400000010c210800000012203100000002340e200
  | 4 => 0xc100000000011a20000000001244000000000400800000000085100000000018020000000001344000000000608800000000084100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x100
  | 4, 0 => 0x1c1b091a191817081606151413120411100f0e0d0c0b0a090807060505040302
  | 4, 1 => 0x3534333231300b2f2e2d2c13062b2a292827260b25242322211708200c1f1e1d
  | 4, 2 => 0x3c3b133120133a3912253837341336
  | 5, 0 => 0x524b4f51504f3f4e4b4d494c4b4140494a4a4948473e464544434241403f3e3d
  | 5, 1 => 0x604f5f515e5d524b5c5b4b5a464f3d595845135351575156555322495413533f
  | 5, 2 => 0x4f6c6b6a691313535b4b3d6864604f3f4b674b5313666564634b3e314b416261
  | 5, 3 => 0x6f62222271706f134b6c4064505b134d6c6e47514b466d546651136c133d5913
  | 5, 4 => 0x13764f134f533d6c7113714f4b62506c753d4f22134f134b13614f744b73726b
  | 5, 5 => 0x6c74743d131379746c31714b53134b741331227813717077623d4b134d
  | 6, 0 => 0x8281808540408480807e6f83807a7e4f808281807c4f7f7c7e7d7c6f7b7a7a4f
  | 6, 1 => 0x7e4f806f806f406f40807e4f7e7e7a7e40864f407e807a4f817b7b4f4f7f807a
  | 6, 2 => 0x8380804f4f838080408080406f7e878284886f80407c84804f8040877e80
  | 7, 0 => 0x4f4f4f4f4f4f4f4f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 69 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 69 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 181 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 181 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 101 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 101 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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

def isoMv_61 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (3, 2), (34, 2), (3, 7), (3, 11), (5, 4), (20, 4), (5, 7), (5, 13), (5, 37), (38, 6), (39, 7), (42, 10), (46, 14), (17, 16), (20, 16), (17, 25), (19, 18), (50, 18), (19, 23), (19, 27), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (54, 22), (55, 23), (58, 26), (33, 32), (34, 32), (33, 37), (33, 41), (35, 43), (38, 36), (39, 37), (39, 47), (42, 40), (42, 43), (46, 44), (46, 47), (46, 62), (49, 48), (50, 48), (49, 53), (49, 57), (51, 59), (54, 52), (55, 53), (54, 62), (55, 63), (58, 56), (58, 59), (58, 62)]
def r1sG : List Nat := [1, 1, 3, 34, 3, 3, 5, 20, 5, 5, 5, 38, 39, 42, 46, 17, 20, 17, 19, 50, 19, 19, 20, 20, 20, 21, 21, 21, 54, 55, 58, 33, 34, 33, 33, 35, 38, 39, 39, 42, 42, 46, 46, 46, 49, 50, 49, 49, 51, 54, 55, 54, 55, 58, 58, 58]
def r2sG : List Nat := [0, 9, 2, 2, 7, 11, 4, 4, 7, 13, 37, 6, 7, 10, 14, 16, 16, 25, 18, 18, 23, 27, 22, 28, 52, 23, 29, 53, 22, 23, 26, 32, 32, 37, 41, 43, 36, 37, 47, 40, 43, 44, 47, 62, 48, 48, 53, 57, 59, 52, 53, 62, 63, 56, 59, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 106
  | 7 => 186
  | 8 => 75
  | 9 => 8
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2a6ca761
  | 5, 0 => 0xe22d262ad7f7b568bda05623a2278ce29ae0377691262c624cd75e004cb9adc83dbd11841b86aeb91843770c0ca3b5de00a4c504
  | 6, 0 => 0x75300ff76e3e271b6c7eecf46ab6a098693ae82c67ae2a066590e2bc65333af35f16df6a5d915def5bf1808957d4ba145317ee9052a6ae4651551b2050ff8b944b4d31944b0b17e04ac060dc48deb89247d91029478d163f472012d2443c538c4274edd63fe41e243fdd0eb23be1c8963af777873af3b84e377d550c347bdd6c336650fc31bfdf9c2f197ba52d93ce0e2b1e6b032aee85942a6414de260bdf7625999f7323e69e2921f3c77f197e5ef6163ee16815f51c06130cb009118b35df0f8ec4c40dc001ce0d7363490ca3b5de0b368f5c09a9f761080ee65a07d03541077a4967062b5a2605bcf4ba04ed280503b614af0349dee502e354b50176eeb2
  | 6, 1 => 0xfd03f230fca4f3f1f0a44ed6ef968559e22d262ada814efcd59e56b2d54243a3d3e52002d13790c0c8480c1ec2814172c1f2a3d0b93c6653b432ff91b2374e15b1ca4aa8af05ed80af058b94ae62d233ad44344eaa1c15f7a6e386d19e4115379c4138ae9b81225098f9b99d969b231f9043d7498e8fa2cc8c9dff558b063f4389f2d53c82c13d118233f4e27fce92327b95825779aa718a76c4582a75f4156475717c26756e872f
  | 7, 0 => 0x368109a13620a03035747c403551a029354c542734b9efcf34824e4b343ca414341c5d5032176792310d147d30efd47d2faa7f832f3d7c162d47d4242cba5f7d2bf0eb492adb479b2a6bb05328c3a7c3287632fc25999f732549209623a8da94222383cc218a64562156469b1eb1f0a11d58dc7a1d1ff9bc1c6686f61a758b3e1990580c189a81251798af2817919cb61789bd0c172babbb16df86af16c4ecbb15653d68146dd67810c9a576108cbea20fd8b3870fb14d190f4449ac0d39b4950c8fcf4b0b2d9dd90afaed940a75aa570a6e571a0a5667000a0eeb570a0d2c480831eded074e33b2071ebcc60532d23704cd92c7048198dd039a82b7028e4848
  | 7, 1 => 0x8f5565b78eb6e2ca8be51f988a224c2889f2d53c84b1beab810a9d7c7b36f6787a831aff77f91bf477dbdffd75300ff7731d845a70504f306fec830e6cdf4af96c3d6c836c39e43b6ad97ffd6a8d10a46a6356dd69da45856855469566c0728d63ae5c0963a5592a628c736e609ba7106061a65e5fe54eea5f16df6a5e4644e35d915def5d068fe35bf0c2225b1b4a615992e51b594545ac565a3d7755ca8454558acbc4556da6c75466d4b0539e2506522d1eb551d54e5151750ba6509cfade5047ce894c5123cd4971e1ec46e757da4566e49144cb9f154452afa343b89a5d3cc314d03c8345b73c6f81ec3c394efb3b8c54ab3a6372fa387cf53237c41bdf
  | 7, 2 => 0xfd03f230fad792e2f7e23b98f07522b8eeb5fbabeeb4623aedc3c90cde3480bcde165839d8028f11d6e7a459d4847d5bd2ff7e6bd1c6eaa5d0f86a60c9d81675c9791836c7e4a5b2c6459ca7c62abf24c29d9c4ec124aa0abfc1787dbcd7568bbc878051bbd5c741bb8e6e19b9a82248b89bc33ab82ebfcdb793cbc6b7794bf6b6fb5ba3b1918fb0af3327ccacd6670dac354ed9ab94a992aabb0592a70aed3fa6e386d1a6768364a383d1a09e672afb9e56811f9da9a9399c14133a9a42f02f99dadac597e4107296159a6c950f3526935b415d9309a0c3927a6ffc91b41eab907751c89063d3a4
  | 8, 0 => 0xc33bcbb0bd4946fdb96ac126b9653685b7794bf6b275c1e6b1838f47aba7945faaea7c7eaabb0592a12b7e5197e410729492ddb29452b81d92427637902d5b0c8e349d828ac1d328831991367af98ef1759045d874e4160d745985b369da458569415288679e3ab8563a363752652dd5509cfade4c50a0f3485c142b46f3f1d646e757da4488eff640fd5c893ff1a89f3c394efb3bcc4b8e3b8c25f93a4a87f93860df7e33dbc03533ac494933833edf30797d6f276f815f2563fe19249d63ef2238b79e2232fccd21f40ce01d43fbd41d291e511a51558f19e4b47714755aa712fd05a5122bc8a9108cbea20d31a8270b8bbf6b0499b2c10122554d002f4827
  | 8, 1 => 0xeee8ad45e45de151df8e4de3da5e734ed963f390d7cf11d9d676da41d0e21cd5cbd6d1cbc9d81675c7abb727
  | 9, 0 => 0xe5f2c308d43a869fb749d50aa0e187955d017f5146d9577144efaef63d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff03030303ffff0000ffff0000c3c3c3c3c3c3c3c3ff00ff00ff00ff00f0f03030f0f0c0c0aaaaaaaaaaaaaaaa33333333cccccccc
  | 0, 1 => 0x3c3c3c3c3c3c3c3c00000000fffffffff0f0f0f00f0f0f0fccccccccc0c0c0c0fafababafafaaaaaf0f0f0f0f0f0f0f03333333333333333ffff0303ffff0303
  | 0, 2 => 0xf0f0f0ff0f0f0f0fcfcfcfcc0c0c0c0cccccccc00000000ffff3333ffffcccccccccccc30303030fcfcfcfc00000000cccccccc333333330f0f0f0f0f0f0f0f
  | 0, 3 => 0xffffffffccccccccffff0f0fffff0f0f00000000f0f0f0f0ffff3333ffff0000fcfcfcfcf0f0f0f0c0c0c0c0c0c0c0c0ffff0000ffffc0c0cccccccccccccccc
  | 0, 4 => 0xf0f0f0f000000000cccccccccfcfcfcffffffffff0f0f0f00f0f0f0ffffffffff0f0f0f0fcfcfcfcffffffff33333333ccccccccffffffffffff0000ffff0303
  | 0, 5 => 0x3333333330303030ffff0c0cffff0c0cffff0f0ff0f00000ffff0000ffffcccc00000000ccccccccf3f3f3f3f3f3f3f3cfcfcfcfcfcfcfcfffff0000ffff0f0f
  | 0, 6 => 0xffff00003333ffff0f0fffff0c0cffffffff0f0f0f0fffff0f0fffff00000f0f0f0f0000000003030303030303030000cccc0000fffff0f0f0f0c0c0c0c0
  | 0, 7 => 0xf3f30000f3f3303030303030303003030303fffffffffcfcfcfcfcfcfcfcfffffffffcfcfcfcaaaaaaaaeaeaeaea33333333ffffffff0000000033333333
  | 0, 8 => 0xffff0c0cffff0000fcfcfcfcccccccccff00ff00ffc0ffc0030303030f0f0f0fffffffffcfcfcfcf000000000f0f0f0fffffffff303030303333333300000000
  | 0, 9 => 0xf3f3f3f3f0f0f0f0ccccccccfcfcfcfc0c0c0c0c0c0c0c0c0f0f0f0f3f3f3f3fffff0303ffff0f0f0000000030303030f0f00000f0f0c0c00303030333333333
  | 0, 10 => 0xcccc0c0ccccc0c0cffffffff0c0c0c0c0c0c0c0c000000003f3f3f3f3f3f3f3ff0f0f0f030303030ffff0f0f0000000000000000fcfcfcfcf0f0f0f0ffffffff
  | 0, 11 => 0xc0c0c0c000000000f0f0f0f0f3f3f3f3c0c0c0c0cccccccc30303030000000000000000003030303cccccccc0c0c0c0c0f0f0f0f0c0c0c0cffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x506288815280c50100a1418a2605428302008285064808f50a0c2011ca1419102414283023c7285063460150e0c58a12a1c4030805438506100a860a0c2015
  | 6, 0, 0 => 0x4aa01a73005838506a948160ea018a022580070a0c20154a141a74c05928506044a460a0d19802759105062908160e8018a30058f9e065409060a0c50c0275839c066009060a0cd9234058c83146008e60014198025d42832c28a816
  | 6, 0, 1 => 0x6ad019802cd828324680b260e0c51802c58388060449064a141b02a058f85062808060ea019802418385069809060e1418a02bd9703300480e60eb418a300582831444a8160a0d08120ad830506044906580c52102ad83a806293016
  | 6, 0, 2 => 0x6a1418112cd82831405cb860a0c51874398f850605c906100c90a30058f032428c0163c0c50112399403146008e60a0c51102e18283149808e60628c016e3983b6066009060e1418402c9838506288816001418a0201428324286016
  | 6, 0, 3 => 0xe2018a3005828324294816380c5011239838806680b260e0c51802fd82832a0483860a0c53002e582835405f0e60e1419a02c983050628c0160a0c51a02f5838506f008f60c1419a02c9839c06044906761419234058283180480e6
  | 6, 0, 4 => 0xe1419a03118283300483d60e141815e419a03300480e60eb419802418283369c08960a0c90a0225828378680bd60a0d815024192850648d016861418a2a05828314044bd60a0cc014909a08506280c060e1418a08059285069c0af6
  | 6, 0, 5 => 0x62a4980239828314540c860a0d38113099703146008e64a1418c02918f03246009063c0c0892039828336c0a8160f1c198024182838c5409060b1451802398283140578e60a0c918024183850634c0160e141bc08058f9e0628a816
  | 6, 0, 6 => 0xa0c51502e19d8506c0a8160a0c515033183cb0628c016001418a220542831a9cc0163e1418a2205828314540ca60e0cc0120fd83b60628c016
  | 7, 0, 0 => 0x4a7c28314540b870a0de303005cf85062981502e1c28330680b274a1c2834e300b870a0c54e3005c38506a8c0164e003b4066009060eb818a300483bb4a141a73005c0250a0d38112cec385062808970e201bc14600b873c0de0a3005c38506044909ae1c28330048327
  | 7, 0, 1 => 0xa0de1214044b8506f05180345c2832428c1a02e1c28314044b87001418a60540b050628d011239c39e0660a8120e141aa140448e73e1c283022483800e141a903358385062908112e1c2838c28c0170a0e80a3004eb8506485180241c28314044901ce1c2839e28c017
  | 7, 0, 2 => 0x1418a3005eb0506293950225eb070a0cc0120e1c283300485570a0c50112395b800e1418a02bd8283146008e84e0038506f00d46761c283300483870a0cc018041c385062a98112e1c28314044af70e7a903300483a20e141980241c28314600b21ce94283149c6017
  | 7, 0, 3 => 0xa0de123004838506a4c012039da870a0c50112e14192146008970e7018a022603800eb818a30058385066009070e1cf031462b8170a0cc1a024073870a0c5300225c0070a0cd9a02cd4283305409073e1419214600b9f0a0c5011239c0073c0c08920c1418a3006a0e7
  | 7, 0, 4 => 0xe14181124193873c0c51802cdc283149cc0c02e1c283782808970a0cc0120395b850628c150275ec070a0c50c02e002838c28a8164a1c28378680b85066c90a3005d105062938112e002832428c0160e141953404838506600909a39c283140448e3ae9438506293017
  | 7, 0, 5 => 0x1828314600b250a0d3981805d2873c0cc0120e141d0300480e70e1419802e483870a0ca811241da870a0cc0166e1c28314540b8700b018a3004730506600901c75d1070a0c50180e7c385065409070e7818a3004738506600892039c2834628c011ce9438506600907
  | 7, 0, 6 => 0x6a1418a300473800a0c90a340591070a0c08920e1419214600b270e1418a3006db870a0cd8a3005cf873c0c51802e1c2831498c0170e14198b404839f0a0c5150241c3850660090b2e1c283035049074a141c64e600ba50e141a70225c0070a0cd0164c1c2838c280897
  | 7, 0, 7 => 0xe1418a300643870a0c50112cdc3050628c0164eec2832428c017001419214044b220a0c5011239c3ae06600909ae1c2838c600907821c28314044b870a0c52102e1c385066060120e003880628c0160a0c515022473870a0c5302a05d285062938112e1c28314044dc7
  | 7, 0, 8 => 0xe2018a300593850628c017c39d2870a0c08920e1c283786808e70a0c5011239c3800e7018a30058385066c51a02e1c28314600b270e7818a0224838507185180239c39c0628c0112e002837848d0160a0c52730055b850628c0c0239cf85066c51502e1418a317408e7
  | 7, 0, 9 => 0xa0de0a3005eb870a0e80a0225d285064851802e94283140448e70e1419b14044bbb0e1418a3005c39e066009066e1c283780449070e141aa300483a53e141a73005c39e0628c1502e0028314840ab63e1c28314044b800a0e818027580050648c0120c00283022480e6
  | 7, 0, 10 => 0x6a14198024073870a0cd980241cf873c0cc0120e1c28314600c470e1418a30057b870a0c51802e1dd870a0d81802e1c28314680b276a1418a30540bb50a0c5180309c0073c0c50112c1418a02e448e7ac1c28314600b873c0cc012039c385077851802e1c283140603e7
  | 7, 0, 11 => 0x50628a8170c00f85065409060e1418a3006cb9f0a0c51502e1d105062939802e1c28378680b270a0d398024073803e1418a02e59d9f0a0c51502f603850628a817
  | 8, 0, 0 => 0xe1418a306808e80094283149cc0170000385060449064a1c2831460a8184a1c28314600c280e1418a300480e8001c28314600be70e1418a300483380e1418a30044be80094385069cc017001c2838c28c017001c28314606017001c28330540907001c28314044c07001c28314600a47008838506280897
  | 8, 0, 1 => 0x1c28378280897001c2835428c017001c28314600b370e1418a300448e800002832428c0160000283140448e6007c2831460a8173e1c283146008e83e1c2831460d01876943850628c0180094385062808970e1418a300472b83e1c28314600908b01c2831460d018001418a305408e70e141bc2428c018
  | 8, 0, 2 => 0xe141bc149cc018001c28314044907001418a4e6008e74a1c283149cc0184a1c2837828c018000039e0628c0160e1418a30540908001c2833628c017001c2834e600907001c28314044be7001c28314600ab700d438506600907009438506600907001c283149c0897001cf0314600907001c28314a4c017
  | 8, 0, 3 => 0x4a1c283146008e83e1c28314600b884a1c283146009080001285069cc01600ec3850628c01700883850628c017001c283300480e7001c28330048337767c3850628c018007c385062808970e1419b1460a818001c28314600b27001c283140448e73e1c2831460a818001c283542808970000f850628a816
  | 8, 0, 4 => 0x1c28314600b97001c28314c0c017000039e06600906001c2831462f8174a7c3850628c0183e1c28314c0c0180e141bc146008e8001c2831454d01700141bc2428c017001c28314600b87007c38506600907
  | 9, 0, 0 => 0x4a1c28314600b800e14198024180070a0c50112c1c2831460a8173e1c28314600b870a0c5180239c3850628c1a02e1c28314600907
  | 10, 0, 0 => 0x3850628c016
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffffff0087808fffffff00af80bfff0007fff80801ede76b002d803e00f80400060001e00003fc1008015d06eae36977700d00680340034
  | 0, 1 => 0xe121894ffd27fc0000000ff787f71e0e703036d837ff2ff9700878081fd06ebff797f71e0e703fc15fc000d0068fc387c3fff006ffff8083
  | 0, 2 => 0xe1f18fcfc927c8ff2ff970087808ff2ff970087808fff006ffff80b4ff2ff97fc97fc8ff2ff970087808ff2ff97fcbffcbe1f18fc03ea03f
  | 0, 3 => 0xfffffff03c783cfff18fffffa0bf0000000fc107c0fff006ffff8080ff2ff97fc97fc81e0e7030005800fff0007fff8080ff2ff9703c783c
  | 0, 4 => 0x1e0e7030005800ff2ff9703ef83fffffffffc97fc8e1f18fcfffa7ff1e0e703ff55ff4ffffffffcbffcbff2ff97ffffffffff0007fff8083
  | 0, 5 => 0xd0068fc107c0fff1897fffa0bcfff18fffc92088fff0007fff80b4000000003400341ede76bfc3dfc3fffffff03ef83ffff0007fff80b7
  | 0, 6 => 0xfff80007f4bfff18fffffa0bcfffffff03ef83ffff18fffffa088e1f18fc008200800d00680028003000ff900007f7f1e0e7030005800
  | 0, 7 => 0xe7680005f430000000fc107c000d0068ff787f7ff2ff97ffd7ffcfffffffffd7ffc15d06eae36977700d0068ff787f70000000fc387c3
  | 0, 8 => 0xfff1897fffa088ff2ff9703c783ce00f804000600000d00680368037fffffff03ef83f00000000368037ffffffffc97fc800d00680000000
  | 0, 9 => 0x1ede76bfc15fc0ff2ff97ffd7ffce12189403c203ce1f18fcfffa7fffff006ffff80b70000000fc107c01e00003fc1008000d0068fc387c3
  | 0, 10 => 0xff2189703c203cfffffff03c783ce1218940082008e1f18fcfffa7ff1e0e703fc15fc0fff18ff00820080000000ff507f41e0e703ff7dff7
  | 0, 11 => 0x1e0e70300058001e0e703fc3dfc31e0e70303458340000000000000000000000028003ff2ff9703c783ce1f18fc03c203cfffffff0087808
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff89000400ffffff89038403fff8007fff8000b8bcc5b253d913f98fcc44a262229e4a323fd05d1055c56e2e32173226f2b7fb7c7d3c
  | 0, 1 => 0x47433a4dac26ec00000076fffbff9e4e72492fa42fd90d4832505910dfcf7e3ff217329e4e723fd05fd026f2b78d8386c3fff885ffff8003
  | 0, 2 => 0x61b18db6d05bd0df4f7a3b505d10d90d4800000000fffab7fffffd3cd90d48048002c0df4f7a09000400d90d48048382c361b18dc02fa02f
  | 0, 3 => 0xfffffffb7c7d3cfff98dffffa02f00000036d05bd0fffab7ffff8400df4f7a3fd05fd0980c4032505910fff8007fffd910d90d48727c793c
  | 0, 4 => 0x9e4e7209000400d90d48727ff93fffffffbfd05fd061b18df6fffbff9e4e727ffc7ffcffffff8d8386c3d90d4876fffbfffff8007fff8003
  | 0, 5 => 0x26f2b78d8006c0fff9087fffa02cfff98dbfd00000fff8007ffff93c000000727c793cbefef7bfd3dfd3f9bdcdf27ff93ffff8007fffa02f
  | 0, 6 => 0x7ff800006c3fff98dffffa02cffffffc92fa42ffff98dffff800061b18d8000000020b0858003800300054800007bff9e4e723b505d10
  | 0, 7 => 0x6f780005fd30642320d8006c020b085f6fffbffdf4f7a7ffc7ffcfffffffffc7ffc55c56e3e725f3226f2b7ffffffff000000048382c3
  | 0, 8 => 0xfff9087fff8000df4f7a7b7c7d3cf98fcc76f27b3220b085c02fa02ffffffffb7ffd3f000000402fa02fffffff8d8006c026f2b789000400
  | 0, 9 => 0xbefef7bfd05fd0d90d4876fc7bfc410108402c202c61b18dc4afa2effff885ffffa02f000000048002c09e48003fd0591020b085848382c3
  | 0, 10 => 0xd90908727c202cffffffc92c242c4101080000000067f3bfcdafa6ef9e4e720d8006c0fff98d8900000000000076fc7bfc9e4e727fffffff
  | 0, 11 => 0x980c40000000009e4e723fd3dfd3980c40727c793c0642320900040000000000038003d90d48402c202c61b18dc02c202cffffffbb505d10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 96 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 96 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 96 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 96 then wireAt i else 0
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
  | 5 => 37
  | 6 => 255
  | 7 => 876
  | 8 => 336
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7a2d17bc4035024c158559fbce898e3b6eed59cb34936b0a252a2999cf8e6b69929b0f68cf3e8408bd3db658bd393937e2822a272488fa5707726c66eb3214261dec4f760fa3c3758cea4d958c8940854bd325c534e83744c28f69c47fc04fd377d550c3683ac832ddc110b28d7f3c01c8dbd9d1bc6ff971a3c32851460d08b0ee204da0d2e9dc80c3f047e059fff8202e354b5
  | 6, 0 => 0x291ea0cc279ae14c275b920526c8eb472510bac224df4e522454dddd23e56af623c2086f23a8da942230caa421f859a921f40ce020d39b691f8f9bdb1f3c5bd91f0a104c1ec1db811db6da5e1ceeaed11c582c861a403e2019b5255919a4c68718e27992187a49cf18766c7617d7dd89179b26d31789bd0c16a653091678d05415bc7c0e1582f96d14a22421146fc2a713df36781327e2a611a7a0ac10fafe6d1046f7790ff379610fb82df90eeb81ed0e3dfd090c8860980bc1f8050a0d2c48097b9f4108e7729708bd4ed506ded17405fe4b4f05cec3ef0540190f0517e5560508938403de16cc029b3eb6020c75360209839601b60b0f00bf18a700b29abb
  | 6, 1 => 0x5d5e5fce5b75431f558acbc453fac6ee532f1d3251ea31ac51a93456515a7889508ae5644ff6c8e54f39f1bf4f2e193b4f2397664e315f4a4dc98a5c4ba496aa4a1851ab49f1bf6949227ac448766c3847e7a2b845783b6d44e971ed443e78e943c5959a43b89a5d43aebfc642646155424b10224182607841458f7240fb93ad3fd7f39d3c394efb3bcc4b8e3b2f8f433aabda1739df6066381aa4aa35074ac834b9efcf33d88edc3390e857336981e932fc7e7c32ad2da3328b071532530d61310d147d2fa7b4fe2f4c07732db1ba902d5a113e2d47d4242d0021542c5f60aa2bf0eb492bea22bd2be8ef8a2a9912172a4c7b3629d53a2029b5cb38296734d8
  | 6, 2 => 0x98044914975f4bc09460030e93dafbde93a4b7de934c35989309a0c391bfc00d9195c51090ca340d90b2209290a68713908fd554902d5b0c8e348ce58a6367f38a19a66b8989ed48896f1db98798e6a7875d8dfa85639ad682e41c9180565904804771a28038f2337da59eb77d4a436b7c19adc17bcc9cb17ba536437b3832d67a4f116379f025cc77b7e213776f517974e4160d748271887425d717729bb8df717b8eb0709dd9146fdd1e0b6f049fa16ee173336d4d4e426c446d096c39e43b6be043656bba26016aba7bd46a2be5f169904ec96910f7ba67cb5035673069ae67090340669bffd36252a3bb612677395f07dd795eb484ae5e348aa25dbeadc7
  | 6, 3 => 0xfd3863dffacd09bdf13290eceea00210ed2150faec4b6c7ee7cf07efe63fba2de1e0d652df8e4de3de3480bcda02c20dd9b46e59d8e85ef1d7af397bd69b579cd52512f1d4b70da9d2555ac5d1c5a1a2cf994254cf352890ccec3d11c8bf4a13c802f5cdc5c11948c4bbb931c4b8fdc9c3919a62c29d9c4ec131fbacc0906a94bd930f95bd296e9fbcf7797dbcd5b388bb8acbeabafd0f51b9cdcf3cb9653685b876e661b7adbe96b36d65c3b2f6302eb2e4b1d1af2169c0ae6f8ed8adfb5f07adcc34a0ab7bd72da94457cea6b34128a5c1ad00a40fb824a1712555a09e519a9f64b6dd9e59fd2b9e181d509baf0b049aabf5ff9a42f02f980f20b6
  | 7, 0 => 0xa3643350a3514b60a1c88f409eae1f609baeccb09646595095537f90931d2630895d5190883b66b086df8bb083884a108359101082993330821c88007cb813407b8122807983db607196e45070cd44906d133fa06cc483f0694c235068d4b130686615c065df0bb05f76a1005f4b00505f3a13e05dba0bf05da15a005ab6a7705a7c76305a69430058964c804fa6d9d04dbe27c04bc825a04b2361a04ae6c650499b2c1045b3bb6041cbc310405c08203f06d2503dc30aa02a36d9d028ca67a02428f470212a70a018e690b016a1125012d94cb0129179e0122d8f80122554d00fb7f9100ef500600968f2000868fed0048bc1c002f4827001611440010041b
  | 7, 1 => 0x1585b988155737d014e20fca14b7c4bd14b703441410a82113fda56313f3fba013f304c213eef6541357233a1345c7c5133bd6551332ca0112ed65f812e220cf12819f6111abb530119bc96211999682115c587811514c77112ec5f51117f30010fafe6d10c2774d108dfb001082e40b107e292e104dd56b101cf3100ffd599a0fe714110fe704c20fb172a50fa4d98d0f9f8c4e0f66eb650ed4fd100ec14a8e0e61175a0e5b61820e5684bd0e4dee2b0e4d53920e41de8b0dec90680de050250dbbbcde0d6a41550d31a8270d22569a0c761d620c359da10bf1fbec0be15d200bcfd24f0b69d8880b56d81a0b36b2d90b2284d00ae4e73e0ad79ab60a3782cf
  | 7, 2 => 0x210940e420da045020d1d0a420b6d82820814bc4202d5824202b40b21ff253b41f62f7711ee942851ed593121ec8714f1eb4212a1e9a33da1e8931f11e2e9cce1df5c4f81df4fadf1dca328c1dc8abd31daf8ff81da432d71d57bc371d1e25bd1d1dc39d1ceeaed11cbca57c1cb356241c9476741c6d03511c54452b1c023d801bb5a1481ba9074c1b6db4001b1a2c101a90886e1a8db47d1a70570a1a35d2ba19e4b47719d6e254198257a3194a9f681929eff618e27992189eabce17978534178cea6b1747ce401734587416fc749216f1fadc16ddbd6216c75507166065a6165fb78c165fb2a61635ced6161b607615ebf2fa15e149c415c20c2115bf0bfb
  | 7, 3 => 0x2e28a2bd2e1f778a2dd5e4112dd212e02d7eac952d0b08af2ce31b062c60eef42c4ce0b72c0d41422be4e7ed2b8e1d652b3e9fc02b35dc852b08aee72afbe5a92ad101ba2acb0ae02ab0e0152a9ff2af2a9ac7da2a4e745f2a335b0a2a14a1692a05480829ffc1f429fa197129e3d32f29bfe79b29b5cb382961a8832954202328e13c0c28a2800828874da72880dc40282ec36b2817f98f27c3b72727759b6a2756ac292726dd472707962226fb2ed826931444266674dc26057a5825fd7cc625b75869259918d0257c50e3255eaa502538a32e253426f524be376824bcee0324bc32c9246a0b8a21f859a92185dc37217bcd7d21677a512118d8ca21125065
  | 7, 4 => 0x3d4a73893d323d673d1bf2473d1bc8603d084ce73cdef75a3cd54ec73cc98e253ca233863c88ceea3c83af333c5fea2a3c1fe1e43c117c583c0909523bb597783b819cd43b6671ed3b62a3043b0ed6ec3b0b4b273b02a7df3aa265f23a89167639df606638b467aa3893beba382d8f773805db1038019ffe37b032a8374100aa373557a1371be02136fb12e036c497c636a7408c35da7c2e35937adb3545db6c3509393734d143a234bde4113465f32b342a56d833b2c29e332b6cf032887c6f327f6bf23260b7ac31eb022d317bab92316e3c8730da716d3045a0523033c9c6302f8f99302c87ea2f9ebac62f26c8002f1333142eb4f9a72e65c3952e46958b
  | 7, 5 => 0x4a07ce474a00efde49a5c57f495a2b5d492a2f2d48fdf2d748b7e811489636af4869a69c485d290d485c142b47ef23c547ea9e3847cd22e34798a982478cd288470552fe46f81aa446f3f1d646da15bd46d9577146bc259e46b09930464f4da145eb319d459a7aba451526ee4508ab2444efaef644c798e44488eff6446a564444656a0c4420251d43ff470e43662798433f339e433f0da5432efcf84328f2a342fc4e1d42f1942f40fd5c8940e34bb340d19f57408d53e240811af0407b06a4400633023f73c4e33f633f803f19f54a3efbbcfe3e9bf4f73e682fc53e6756903e4191e33e294fff3e2424c43e098a5f3e0301fa3dd5c48c3d71fd593d5db278
  | 7, 6 => 0x5c5b81815c2c90b25b3254e55af399815a9b5d1a5a1effc559cb464e597460c858d6963f58b5a95e5896b7bc585ccce358543af758098ce158039e4a57f655b757db40a857607d9f57378c3856f6b12e565e118d563a363755f8209255abb4085578dba655676c7a553eb09b55255d8e54f26e4e54b85a2154920a805485ce805431b23f53dc75bd5270f6e45267f2a652652dd55247b91a52368d01515e990d5137f1ff51004d2d50f73d0950af34d550a374335052d77b502599394fdf1f864f0819274ee29ddf4ee201a54e832a774e40162e4dfbd1424da5a56a4d90707b4c9ad3b34b979ccf4b3dd80c4ae74f974ac781234a8e4a264a74d1b44a4ac2d3
  | 7, 7 => 0x6ac0491a6aa9d6126a8773836a4b76f669c1909169bc6b2669904ec9696f1b8969548d24693e0e7b68ddca6368badc8d689eda7668832f49685e4d49685d656867e20fe0679e3ab8679c455967796d5c6742a7d3670425a966e46e6666e015ce66af1a9a66824f02667312616661719b6658320f6653a3d9664adcf26625159d658fd57364ef0a7e64e344fb643bf4796417b39363e20f5462ddcc1362d6318562a26b28629b960b6242053b62415fa3623567bb623465e061d9161e61c7627361c5063d61a87c9561a5907461882e8060dd91ac608f820d5fe245c45f83829a5eba33625e0700445db8f5195d6df2175d6817ed5d2b433d5d017f515c870447
  | 7, 8 => 0x7eee8de77e9642097cf9986b7c9f7e7c7bd8a2127b6ea85d7b43b31d7b3759e07b31925d7b2108ee7a5716df798ab2f4790cff89788c2ff5782718a1779ec86577496a09773a9c7c76d0c1e376cc466276bbf7e376898326765f42f5764fd946764a93397614105e76010ff075e8794b75c0145375a7bdd07579e84875651cdf74f44fdf74e4160d749519cc748985367440f11773ff5c9c738a87c7729b3e55727d876d71daa3c271a90bb670e3dc6970db175f707543f16edfe1eb6ecaacfc6e3b3ad06df0fec26d7663b46ca5bfe46c6b07056c6660156c1448fb6bf616126bee0e686bcd10ce6b58ac7e6b45dd4c6b40c6f66b2864856ae082016ac103f1
  | 7, 9 => 0x908fd5549061903f902688b99022d1e78fdfe3ad8fa4fb548f6725d98f533e868ed340a08ec351418e567b1a8e29d7d78e26e5f78d9225708cdd34a38cb5433f8c764e5c8c491a168c3afb688c0f8f5c8bfc4e3a8bd60d088b793b1c8b33bd8c8ac1d32889fd92e489dea0d689dcda8889cb9dc289bf680788ddb23a885bec33881ee4ff8802cfa287d1339687a82a1f873c288b8737715887276c6e86b0492086453eb9864345b385a4cbd184eb872d84b77d6d848eec4d8453f5e78401ad418394a9d483324e8f831f98c68315c73282e41c91828ac9e382771924820ee789806943d1803070bd80231ba07fcc2fbf7fc8d0e97f7cb5047f6c93bd7f239d50
  | 7, 10 => 0xa2ad26aea2abd7d4a29f09e9a24ca910a21667e8a1f93736a1de28c2a18b31eea0e18795a098813da02300249f8adce09eb1c3c19e99c5e79e68ddc59d12b9ba9ce503cd9cdc8e519ca6e41b9c6d66999c3461a49bb392f69ba8ca2e9b5baa0a9b4d323a9b3dde339ae2292a9adf2cf29a83efbd99b1d5d89933d002990ffb6b990154d498f75e4d98f04ae198df764f98d545b398c6cc959811ba839791bdef9747c87496f7188d96e4c09796b9727496ae3f2d9677bd2a96134b26957c05e6956ad3289553e2e295522fc3951eb3b8950538a99492ddb294603ffe9460030e938b73e2935241a492e53e3792d1721092646ea39242763791a566ae91079944
  | 7, 11 => 0xbd341396bd16353ebcac7453bbe229d5bb742655bad421dfba89575cb9cd3fe6b91f90c3b8d3c4d2b8a23c8fb749d50ab6967739b62871f1b528e0d8b4868a20b4826f84b44ffd55b318891bb313de72b2e6e7d8b275c1e6b2126da6b1ea3e9eb1a2527ab1838f47b165918ab085131bafec201eaf7e5c2daf2022c0af0e29b4aec08a45aeb8f7e5ae7c8ff5ae7a07f8ae43e66cada685f3ac8c31a1ac7e3138ac49d75fac08012baba7945fab49c28aab277858ab253e7aa99fc019a9744f92a9208db7a919699fa71603c1a7153f15a715035ca6b0199ca66aaf8fa5ecf5e0a5a3cc47a4f38137a4a067c7a4835dc0a42ac53aa33c0575a317fe4ba2d8c486
  | 7, 12 => 0xe04d6edde04b75d7dfefc40fdfce52b2dfa08afddf8e4de3df604d6ade8ede08de4dbcd2de498400dd22f5f6d7f5b952d770178fd6e54e58d6d828a2d69b579cd4e60e6fd4e20f43d43a869fd39cc05ad36d52f2d2d79b92d1de9714d1bac628d10eeb0ed10ba971cfe93710cd8357a1cce7fbffcc6f3e13cbfd08b6cbd6d1cbcbb13bdacb914436cb349801cac05273c9c45eccc97ce336c8f8b2c0c8bf4a13c885a4f9c85246a6c84d79bec825829cc802f5cdc7a0b93ec740ca57c65854a2c6303997c4add3c3c3aa5cb7c35cbd48c2a65918c1732924c131fbacc10b07bfc00f909ebf5b1032bf3d3bf9bea9e84dbe30cbdebe196fedbdb23caebd78731b
  | 7, 13 => 0xfe24198cfd2dc956fbf1c7fdf964d1c6f900b2f0f895c760f8833478f6f4ac3ff66671a5f660409df517e2e5f3f82decf35482eff25261f5f0e4d49bf0b66f51eee8ad45edc9d09cedaa0321ed27dc13ec3a96cbec000843eba52384eb222eefead8cca8e9e08265e8bab8e2e75621b1e7464db5e731742de6d3c175e6c57e21e66b18fae5f2c308e5e191b6e5b41e25e529538ce483e165e45de151e40bfd58e351996ce258793ce1560784e150e5e9
  | 8, 0 => 0x1d26fbc01c91f0b51c3bd1d81c02e4e51b9b06e31ae554351a6beff41a52295d1a4426601a28899f19b15e68194eea6e18ed5c0818b98c20186b8f5c1867ad1418097fbf18035660179ba5681703b38d14c25be7147be17a14445611140ddc3213ec0a3312d88d1712a036a6128177ed126f593f126ac74e11f546a611c9fc5911b6e00f11afac1a10eee49c10bcd6ce109989db0f970d4b0f1c517e0ecd7e060e62c7b30de1f81f0cda57470cd29d6b0cc838990c5bdf350c11c00d0bedd9ed0ba05b630b5d6d290b15b6280a4a180909efeca509d69a710907828d0801277907852a5a07695452075d3abb06fed3e005152b650346c6ec01c0cf2f01737d88
  | 8, 1 => 0x4433319843cfd02243a4cbbe436b49e542ed440f42a809fe41e4c453409f8ab4409e34a43eca17bc3e0800243da141243d0bb5b13d084ce73c8ae61d3c05e1c63b9517d93a97ffb83a494961392a1219387f886f386dc675380b1a5e37fc88ca37a8b67b36aa157735e8537e35db23933578c84e34bd92e33263f9b831c32ec3313507a630a6803d3069bd2d2f1583e82ee5f83b2ea7d59d2dbb214e2d6782ad2c9d909e2b7a0cc62b5379482ad2a9b429e93d172990644b293de1852900b4f728a5bcb428910cf826c74c062639e611250036df24f1d90e24923197225227cd220a9a9b2205790021d460ea212bd5322085ba6f1feb40ca1feab86f1eb180c4
  | 8, 2 => 0x75a3370775910ad373e927a173be14ec735a86ea72f58c2c7278be2071e3fb2171cfbe3471801e446f653f376ee55b736d42739e6ce0bd3b6cd46e566b3d020a69904ec967af13ba6722ad0067108e52655e0be16438425e6430b85d63ff7f4763716914630363cc6107040460c081b7608a602b604bbc7e5fecffb25eec2d245ed2ab605e4e7aea5c0fa18f5b919bb95b7badac59428c4e567ab1f456713ef955b00d5b552f3dc75514da2a53fb90b353e32981533d435d52eda10b51bfab7250ba5f8b4f2308104ef5be6c4dcff4e94cfebf194bba97004b43cfa049e5240849d837ae490e14d7470ecdb246d95771465f78f845d1eda14541e84844ea4890
  | 8, 3 => 0xa3ac4ce7a184c90da08ce91fa05927dd9df24a1a9d717a869cf9c3bc9cee05e09bea8a5f9b2fddca9a02cdee9972845b97b3be83979476b8977c745d967edfc895cb9afe95a7016595546bd09460030e94213f909406f9df93a06ffc92e1305c9244de83915ed340915051968f9730f68ed4acb68ea1b5b78e5c135a8d8425078c0b847c8b1d15ca8ae474e1895dd9a188f2ca4187a84624877f470c86ac8c48867440dc84d2c17584d0ab2d84135e9583b31a7d83974926836a9b7e82fc9636824ebd76816c4ed88129707a8128f3f38077f7197fbb0c1d7e2a903d7bdc910e79373824779b444e776f517976abcfae76a6ae137673e45e764401fc75b7bbb0
  | 8, 4 => 0xece124ddeb1c83bee9f6ba3be9877a69e8a9e5dbe78c552be5f93c5de2760958dc06615adb747efcdb27b5cbd9f67adfd7fdd228d35f5289d2c7c583d0c3bd27d09be3c2cf7791e2cf352890cedaf033cccd458fcb884e68ca93785dc98e47ffc8bac5fac74aa3c2c6dc9e7ac638f60bc58557c3c5825014c5164b1ec11b76cfc0edcc81c09467eabab4727aba53eca2b9fc0058b93140c9b806c79fb7ba7b55b7acf0edb41a71fab399a266b15805aaafe37ca7af359018af1d0a4eae9fb3e9ae6ff2a8ae5dd3faadf473f8ad1f9a1cacab5189ab858806ab75d046ab7128a0a8fc3611a7787976a64e8b36a6183f77a4c9dd97a451de4ea404d723a3d3d878
  | 8, 5 => 0xfee14d72fddc089cfd2dc956fb8cf931faa3a2ccfa359d84f7fa7a3ef7e5a0b6f7a272fef779aaaaf542c7dcf5380deef26d989feeca28f2edacebaceda087bd
  | 9, 0 => 0xf61649e1c68acfd0c43bc065c0a94172c02871debde6d522b40748eeb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec9448b58423ef2c9303e51fe3b3ba45360358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b20b10a6060024016244c0c000d2a020980f6105059044032e2120b120801c841416411003b24202c42a01c704942484400e2312a810a801d841416411003b22402c42a007259021484400eca080b20a8079164085211003b22002c20a00f55884150440042034a810a801d81241621100fb24202c42a0007988415044000000000000005d940016405007b28202c82a0076005058404014ab1082a08801d91401614500492c420a822007604905884400c4b1082a08801d840416401007b24802c48a000000000000004
  | 1 => 0xaa281206060000000130414004c80c091800011812406303000b24880c6000065049048c0c000d288489800019021484300001320b20a6000061091028c0000c810a4218180195040503010020a0b0a06020024550214c00000c82c289808009914006300003102a8246000064085028c00008aa0842181800d945006301001b20a00c60200000000000140000000620828018014450301000b2800806020025406048c000048a90289800004912012300000aa281206000042416240c00002c82c48980000d500806301
  | 2 => 0x320428146060002812018c0c00c4a0a051800010105900301002320b0826020016109048c00006c8a805181800d94500a30300308489206060036414048c0400c8082201808001a255043000012a4a00c6000036514018c0c00c21224818000105059043000000000000000002540a048c0000caa08421800000604802301003002880c6020021016214c000084892481800011905885300000b24a00c6000012150214c0000c420a8218000105244503000000a020246020000012028800000a820281808018524490300
  | 3 => 0x20025494048c00000502403180001180140230100328028246020015406048c000082a080118080105059043030022a8a00c6020015454048c00008002c80980801154500230100328828146000040500018c04006a80c051818010942006300002302480c6000036416104c0400ca092091800010905890303000b20b1226060045514028c00008202c8298000115450063000020a820146000026504028c00000c20a09180800991500a300000aa2a0246060015454008c04002002c209808009525012303
  | 4 => 0x132a21226000026504210c0c002802c289808001a54085303001328a00c6000042406028c00004c824051800018841504303000920900c6000045550214c0000c4aa0429800010942006303000000b10a4000045514028c0c008202c829818018814406300000920500c6000065450240c00000a828091808005515012301003202080c602001540a048c0000ca20a01180800994108430000000030144000000054028800000d2a04298000119250063000020a820146060036514008c0400ca212031800018440500301
  | 5 => 0x8a00c40600000854108000000000050800000005406201000000b10a406000000604880400001aa03100800004141220000000820244020000016140804000012a03100000004500220100000820144000000040018804000020a821018000050051201000000b20840600001442448000000122481018000001802201000008a01440000000d502880c000022803100000001540a20000000489204000062505410c00008292a82180000590480630000292a420a6000046406028c0000ca8a0481818004805885300
  | 6 => 0x48814400000010140080400000900910000000000000030000084024406000010502880000000a0031000000004806203000004aa084000000012008804000000c091000000042006200000008a9084000000145404804000002c829000000021484203000000a00c402000004904880c00000a2281008000015402201000000900c402000000a048800000020a01100800005404120100000a212240600001502148000000004091008000015412200000002480c400000001202880c000022a011008000000806201
  | 7 => 0x82a084000000015140804000012a031018000025006200000000b202402000014941480c0000208091000000001012201000002a814406000005504880c00002a2429000000005412201000008080c40200000050088040000128031018000041012203000002800c402000010904880c000002c20900800000589020300000821084000000054048800000000c051018000052505200000008a00c402000000a018800000021203100000002140a2030000042908400000009504880c0000024031000000010440201
  | 8 => 0x420144060000054048804000010a051000000051101201000002a82440200000950488000000202091008000005904200000000b108406000011402880c00000a2281000000045040201000000b12040000001484148000000028091008000012006203000008a814400000011421080c000022a031008000015500201000004a024400000001624480000001280910180000144062010000080080402000015021480c000012005101800000181220300000820044020000114210800000022a201008000014406203
  | 9 => 0x420144000000049240800000002201100800004000620100000288a0406000009541080c0000208421018000015490200000000b20a406000004804880c00000a0031018000010406201000000b080402000008524480000002120310180000120062000000048014400000005402880c00000a809101800004540620000000020044020000145244800000002c8010080000420122000000008004402000011501880c0000014091018000012412200000008281440600000110408040000092031018000015002201
  | 10 => 0x80202000000002840c0000000480818000000051100000000012220000000001404040000000828818000000051101000000020a20000000000184000000000030808000000002101000000010a20600000004044040000000090800000000084100000000000c2060000000048404000002c28900800002440a2030000042a0a40000000850488000000200091008000015490203000000500c406000011502880c000029082901800004100a203000008a908406000005101880000000a0481018000005884200
  | 11 => 0x108206000000014440c0000000080808000000100101000000010a200000000041040000000000888080000000901000000000208206000000004840c0000000208808000000091103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x782410190c0082e160a8502612088401e0e06824180b050101208038180a04018080200
  | 5, 1 => 0x160e06c340a
  | 6, 0 => 0x1d8e872381b8d86a34198c86230178b85a2c158a8520b1409c4c251208c44211007c3c1d
  | 6, 1 => 0x2a144a6522894060002782c9c4d2612c6a4a2482c90472311488432110454401f8f87a3c
  | 6, 2 => 0x74985132990c66215984c05f2f174b85b05908582b10080b43800164b0572b0e09e55
  | 6, 3 => 0x3d1e4ac781c1dcec75371d0e67238944e056379b8da6c35888426a15000d2353419ccc55
  | 6, 4 => 0x4522510874314856854220cb482228a50229401d8f0513f8e0aa7e171f48a0b279f08a7b
  | 6, 5 => 0x100810c954a24caa004280066701a1d50e2349245208f4189d1c8d0ea1d044f00231164c
  | 6, 6 => 0x2aa78d2980594cce714ea7136612e0e102982a8a934954c92930971482ca08848a590441
  | 6, 7 => 0x2949888531f500a51f290400b518e07c452791500773a9c89ea25093c64a0150e0409f
  | 7, 0 => 0x432ad72b8592dd6cb55a0016600592b562b057ab816aa56ab156000593d54a93f82d50a7
  | 7, 1 => 0x672e59a2a62331960b65b2992c82131d8cc56210950c36130580bf5f0017abc58aed7442
  | 7, 2 => 0x63b709e4f6db6d80ae6202db4d964361aed666b5416296a34d4e0b690a854b400345a0cf
  | 7, 3 => 0x5a9d68b400335cc2a5eb7196e272b91c62a632c18cae712c5c2e06437dacd156b79baa7
  | 7, 4 => 0x5e3c9e2d0783bcfec6153b800cc76909ccec75ba590003fab5ac0b56ba98ae97432c9ee7
  | 7, 5 => 0x8132202f680321b0ff5a82dfcfd7c1fdf8fb7d3e49ef861bddecf55cb0d7ab143ac1e8f3
  | 7, 6 => 0x43c39b6005c02df8d75543618aa8342dc70a74c2573088380054b95d2ed5d0682baa0903
  | 7, 7 => 0x53909c2b065b389ed55cb51c71359c0a251165ac0fedc05c2801105535db8b18013e1eaa
  | 7, 8 => 0x57468000b5546630d9002d62eb705bc9a07f5eb322cc685c35720b74b7e2b1288c521e4f
  | 7, 9 => 0x9102d84ff6013da0e005aaa43208fc3635126b30000bc3fc78fede8ec71e9168db3dfb00
  | 7, 10 => 0x95381f4bf94ca1bce074c9dceb9728a9c04f6f424ff1e93430171a58aadef2577c9246ba
  | 7, 11 => 0x6c371733053cbe5d0b1521d72c096c4c9e4f8fae4552c5d31a472056b41922a95c6c164f
  | 7, 12 => 0x91ab9c6b5150a967185ccd4011f9a3fdc6b915301ce4f54aaa2f33604c816876f4c60cb9
  | 7, 13 => 0x27c899b0d05b358ae4539fde9061524d931c5b80270bc9b82e6cc85b0a9acc65935400c1
  | 7, 14 => 0x7fb79fd3e05c59ef28632d258de70b21e4d65cc9a7ab09b3f278c09dce8552c9cce1f6e9
  | 7, 15 => 0x541fe6d27643a4ff4162b354ec543cdc174060480fead96b321cc800335ac2a43a9e7ed5
  | 7, 16 => 0x842e4540ba3334012c2782d95457c2c66cf89051000ed74c7954dca1aac16dc5537a852d
  | 7, 17 => 0x74bce66c06e2be8a0b834d5caa7a3a1e18e884d189f065d335b139600a8544f6f02e7729
  | 7, 18 => 0x53b25b4ab9e305bd065d41000ff000a801066c30d54ca632d5c31673b55bb0e004f5d307
  | 7, 19 => 0x643a572d65b801727f71b8972fb66b0c552605b8da40b6351d9ab560345882aa2c100120
  | 7, 20 => 0x6402c16cc7b36289356fae590ae00358007f05b9d533a003599abd43c19b0c67082d54eb
  | 7, 21 => 0x8eb3d8d1a154498d1ca4b223ab956bed63487549c9ef37b29e08e05ebc9d4b98141a0d0f
  | 7, 22 => 0x6cab5c4e99eba5874a63d09ceca962f5bccb5fc5454e57fc95e27f83c21b912603728f12
  | 7, 23 => 0x72bd154b974379733c8e37190d67fb7816dca22e5722aa082d7a875cb2e16d797c462918
  | 7, 24 => 0x59b85e6b194475b5069636186dc27ab5b8c886abe5327a5c19aec77faaa40aa8602c162a
  | 7, 25 => 0x9e4d5b8a75cae59a936b35e98b15bb5dfe4f27aa9802a90b3554877e8aa5b16992e554c8
  | 7, 26 => 0x8a2ac160005aa854b176b19acda6f361c2e858bfda4ff8b534547f56b7854cd5529d8144
  | 7, 27 => 0x742f5c2b15cc81aecd6b4e9b8ad
  | 8, 0 => 0xb002ebf4fac55aab5ea7d5aa55dae56cff58aa56ab358abd5aab54a754ea551a83729f4e
  | 8, 1 => 0xab9fea35ea72f45550a7d56bf62a75389e2aad556a55fa7d469f4e3fd3ac354ab2f6a955
  | 8, 2 => 0xaf59ac152aad52c163add3abcbdaad7eb565b15557a0bb2556b550aa58e9cdcb0576bf5e
  | 8, 3 => 0xa8d3ea760b057ab751ac538160bb0556b76227d8eb15dadd3ead525ed60016227d46af52
  | 8, 4 => 0xb393ebb5db456aaa7faed92c552b455ab557b45a2c766a759ebd61b1d76ad4eaeaf6c95a
  | 8, 5 => 0xb457eaf58b25a2c154ad538014fa8da69d593fd56a956a7d589ebd5ed56cd5ea953abcdc
  | 8, 6 => 0xaa576bb54b3d4abd58b4556bd555e82eaf52af58ac6bdabd740168b057aad54b1d4acd5b
  | 8, 7 => 0xabd3ab000b1546a351aa53abd66aad66a154ac57ec0bdaf5817b5baa556c554aad8ac951
  | 8, 8 => 0xac13eb168acd6ab16ba9566af523fd56c6bdad592ad4faed92bd4faadaaab5bacd8abb62
  | 8, 9 => 0xaad797b59b1d98ff5e6e58d7a2a6e58ab366b25649ebd5eda2b15eaf59ad159a7d6ecf55
  | 8, 10 => 0xaad8d7b685ed56c766aad9abd68ab372ab55
  | 9, 0 => 0x371b87f6e13cfedc6e13db87f279fcfedc3f9fc9e7f3f9fc9e7f3f93db84f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 106 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 106 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_176 : ∀ i, 176 ≤ i → i < 186 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 176 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 186 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176))))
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
private theorem z8_64 : ∀ i, 64 ≤ i → i < 75 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 64 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 75 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 8 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18100454200797691861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 8]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128581__k11_aux

theorem PEqualNP.Outside.V_meta_128581__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18100454200797691861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18100454200797691861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128581__k11_aux.upper, PEqualNP.Outside.V_meta_128581__k11_aux.lower⟩
