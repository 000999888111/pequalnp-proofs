import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128616__k11_aux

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

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xcccccccc00ff00ffcccccccc00ff00ffcccccccc00ff00ffcccccccc00ff00ff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf000f00000ff00fff000f00000ff00fff000f00000ff00fff000f00000ff00ff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcff00ff0cff00ff0cff00ff0cff00ff0cff00ff0cff00ff0cff00ff0cff00ff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcccccccc88ff88ffcccccccc88ff88ffcccccccc88ff88ffcccccccc88ff88ff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfcccfccc00ff00fffcccfccc00ff00fffcccfccc00ff00fffcccfccc00ff00ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc0cccccffffffff0c0cccccffffffff0c0cccccffffffff0c0cccccffffffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf00000ff00ff0000f00000ff00ff0000f00000ff00ff0000f00000ff00ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccccccccccff00ffccccccccccff00ffccccccccccff00ffccccccccccff00ff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc0cfccc0cff00ff0c0cfccc0cff00ff0c0cfccc0cff00ff0c0cfccc0cff00ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xac8cfcccacffa8ffac8cfcccacffa8ffac8cfcccacffa8ffac8cfcccacffa8ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_42
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (10, 2), (10, 42), (32, 34), (40, 42)]
def r1sG : List Nat := [8, 32, 10, 10, 32, 40]
def r2sG : List Nat := [0, 0, 2, 42, 34, 42]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400000002800000028040400000404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 4 := S_42.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (12, 4), (36, 4), (12, 44), (36, 44), (40, 44)]
def r1sG : List Nat := [8, 32, 12, 36, 12, 36, 40]
def r2sG : List Nat := [0, 0, 4, 4, 44, 44, 44]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245880467456]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2ecd3e785c1e5a4376d40751135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2020000020310000001100800000008004444000000020200000202001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x529a84d466883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x21d529a9e2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f0e1c3e0f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (12, 4), (14, 6), (10, 26), (24, 16), (28, 20), (30, 22), (24, 26), (30, 26)]
def r1sG : List Nat := [8, 10, 12, 14, 10, 24, 28, 30, 24, 30]
def r2sG : List Nat := [0, 2, 4, 6, 26, 16, 20, 22, 26, 26]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbede929e
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500008888888954015402828282844440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0a6bffb3280
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0e6b1033390
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 10, 11)] (by decide +kernel) (by decide +kernel) low_42

theorem low_46 : Lower dom_46 roots_46 goal_46 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 32, 34)] (by decide +kernel) (by decide +kernel) low_44

namespace S_54
def pairsG : List (Nat × Nat) := [(32, 0), (36, 4), (48, 16), (52, 20), (54, 22), (32, 34), (36, 38), (54, 38), (48, 50), (54, 50)]
def r1sG : List Nat := [32, 36, 48, 52, 54, 32, 36, 54, 48, 54]
def r2sG : List Nat := [0, 4, 16, 20, 22, 34, 38, 38, 50, 50]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65319985
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55000000550000a000a000a000a154015400000002800000028000044004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39cb6bffa6290
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31c36be0063f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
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

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (12, 4), (36, 4), (12, 44), (24, 16), (48, 16), (28, 20), (52, 20), (36, 44), (40, 44), (60, 44)]
def r1sG : List Nat := [8, 32, 12, 36, 12, 24, 48, 28, 52, 36, 40, 60]
def r2sG : List Nat := [0, 0, 4, 4, 44, 16, 16, 20, 20, 44, 44, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [66229402337280]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 7
  | 4 => 18
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa2418f42902b42737dd1330e4c73a4ca48aec0153b4d844529ec50c4
  | 4, 0 => 0xfb0fa85af54edfc8ce5726d3c826285bb145ac0d92d4f9c09218d286826986a97b30a60275095f925a59c77a47359af8399e3e9938e5a697340ca7d330ad45580a13c525042f2eec
  | 5, 0 => 0xf07aa1cdefd9b35ed3febf1a4a69f4f619c518d40c74581d099c5c18037515a8020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88000800880008040004000440044022222222000000011110111111101118800880088008804444000044440002022202200000000011001100110011
  | 0, 1 => 0x8800880000000004044404440444046222000022222223010101010101010888808088888080c444040044440402222222222002201000100000000000
  | 0, 2 => 0x88808880888088c4444444404040400000000222222221010101010101018000800080008004444004444440044200020002000201010101000000000
  | 0, 3 => 0x1010101010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5580caa19a448328ce65118ca41988203
  | 4, 0, 0 => 0x130154288774289c04b087042ac74410e75428a80428a6042c9804288714288684488704489ec42ac6c42886e42b46c4
  | 4, 0, 1 => 0x15633288784
  | 5, 0, 0 => 0x92886c52886f6280a21d12c510d8a0289804014438214436514a21b26a510d805
  | 6, 0, 0 => 0x2886c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xca18b5f4afebcb59e0b4a34a
  | 0, 1 => 0xc00bde9f5b9cde3de1fff800
  | 0, 2 => 0x76bfde0b5463894bea421b08
  | 0, 3 => 0xb9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe10e101efe101e0e101ef
  | 0, 1 => 0xe10fff1eff9c1e31e0e10e10
  | 0, 2 => 0x1eff9c1ef063e101ef000e10
  | 0, 3 => 0xe10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 4 => 20
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x106dec0b
  | 4, 0 => 0xfe50c1dcfa8ee789eef66907e8951503e43e19d6b57fddcb8cb4b1ca7d0a44c876e2fe58729331ec597519913f82609434bcc2c12e5b6ebd2d5e6aac276c020a210aae061e14446e1915da020bb5b2eb
  | 5, 0 => 0xe582cae2ce11fda890cbf55b8d8adbd98a6aa157872987d5729331ec1edfd11c1b9eb79a1b2067e0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210040100801000a1000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xa2d0cd804263611
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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

def isoMv_58 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_62
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (10, 2), (12, 4), (36, 4), (14, 6), (10, 26), (10, 42), (12, 44), (14, 46), (24, 16), (48, 16), (28, 20), (52, 20), (30, 22), (54, 22), (24, 26), (30, 26), (32, 34), (36, 38), (36, 44), (54, 38), (40, 42), (40, 44), (60, 44), (62, 46), (48, 50), (54, 50), (56, 58), (62, 58)]
def r1sG : List Nat := [8, 32, 10, 12, 36, 14, 10, 10, 12, 14, 24, 48, 28, 52, 30, 54, 24, 30, 32, 36, 36, 54, 40, 40, 60, 62, 48, 54, 56, 62]
def r2sG : List Nat := [0, 0, 2, 4, 4, 6, 26, 42, 44, 46, 16, 16, 20, 20, 22, 22, 26, 26, 34, 38, 44, 38, 42, 44, 44, 46, 50, 50, 58, 58]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 50
  | 5 => 856
  | 6 => 1620
  | 7 => 446
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb123b979
  | 4, 0 => 0xefb01aadedcecc7bec521d52e9e4b15ee5618978df34b565dead96cbdd4a0be5d7f4303bd527471dcd5529cccd443442cb1902f5cafbe8bdc6c12b96c68d3007b98781d5b90b679ab49caee4ac56985c9e62f52499e53c67966d21af93d6513d7f72e20077e3cc38708ff8ec5bec6a5a57e8738e4e64c2484d52534442834ffc407ee63d3eaf7e1236ba0b7034e0929f34ddf0003451bdd4327be5b030b7267a2f0449be2df9d9fc275702f522f0117c22ed6edd1d68c0c91204b2a007e1d0ef07b5eb7c015b747d
  | 5, 0 => 0x119d529b11220fcd10e23a5810d9d98b108d08e710888d1b1079f51b10211dbc0fc43a420f9dda5a0f3cde7e0ed0668b0ec6d3160e6349f80e29b8120df7d0b90d8bb6740d0643350cd463020c88f56e0c5b1eb70b504cc70b024f5e0af45d310acd79f30acad7540a97b53a0a6bdd9b0a639f710a14c5940a07cf4a09bf3cd909be130509906673098a75fc0971722d090519f90822b28a0820a69e07caf109079b461f071f597b070668590704fbef06bce44f06a97ad50656663705cd3d2b058fb10a054b220f0437541e0416d71d036c052202e4069402a9540b023c50e501c93a4d016130f80139d61301127cdd008e7d8a00475b0f0041c06f0038daa8
  | 5, 1 => 0x261ccaa62587c85124999554247f4ece2427cd1b23d3a60223b4b5b4234f49f3229c16a0223212c2221efc4b221e78fc219dc80121975070215fc33721005b1620cfe8c31f10cf411dc652731dc3afd41dbce2b41d7906fb1d4260e11cb3b2951caf57e61cacd1a81c5b7f321ba86acf1b03a86f1ac02cb91abfa3c51abd8a1a1a80426e1a1f6863197b20041954f71e18f6c26b18d5d7221897e320186c5117182dec741804156b17c6b2fd17c3331a16c3fd3816bf28eb16102f2d15aac36c157d75ec14f2a2eb14aebe32148fda57148fc38b14706a1513c242f1139a5c991370997a132b623c131dcdc912b7d7ff126e5db2124b8adb120c5c8611b53acd
  | 5, 2 => 0x39385c2838f7435b38efee3a38bd6089389a7b9538063f8937c07566378a6097376bc1b7366e83a63638131835e8a88c356e4bba351ad26534dec975347991243363487f33518b55332868a332fafaa6327f558b327a2b833233f486322b216931ff1f1b31fc7c7c31eb570d31cc53a231c95a6231b86d2331a4c68b318204c6314797c7300ad86e2fb043012fada0622f687b5d2f2b52a12def36912dddc9b72d7a6de42d5643902ccadc732cc13f982c7156f92c0fda232bb0570f2b86d6dc2b1cab0d2afeb75f2a6cff132a5cc02b2a049d862918345128f9a02b28a8c17e280c457a2790af7127794d0227675e58270b7b2b26c4a6212685a0112647e521
  | 5, 3 => 0x4dc0bc404d87275a4d5253444cfc56504c7b131e4c5e2c4d4c06bd8a4b26dae94a7e2f394a4320ff49e81946497b7fd1496e998e4965ef394928e16148e2ae9948c44a1048c0bd5448bac7e34870aeea4864bf98482203a647cfc98847a535f647a31488474e3f6c4719ce5f46ba5fbc46854f154630fea94589b2f24557faba4452049e4418fd6843e8582143dc999f43812f19434193a5429d8bbe42736f00421fb3f241dd33fe41dbb6694128bc803ff365a23fe1bdc83f6de0e93eb9a5c63eaf5c0c3d7b5e8e3d6cfdb33d2f8a5e3d2c193f3caf1b143c51c9603c429c483c2448133b845ada3b62d1543b61d2213ade56563a7254623a18775639a9a551
  | 5, 4 => 0x603e1a9d6028e8835fa8d06f5f56da845efef69c5ef05e8a5edac9355df097245dac29245d8e515c5d8156d45d21d5da5cf989fc5ca015535c5de1f75c14e1e05bec6a5a5b3c27105b1af45e5a20316759c2b45759c011b8597e16cc595c889a590732af58fe92bb58ccd6c058cb546858b4dbaf580f2c3157f0bcc357d85ddd57b05bd1577293e35755b5ae573c6c6a57083e715655da6856148311560f37d3555edac85531d9dc5520dbb9551bdb2654cf685e54be54e654a60eb0544efaa353f16adb52e437945193efa75164e5e751354b0e50c5e0084fcfd79b4f77c0ba4f566e1d4f4e28184ef50bdf4ef25c844ec4de7d4e6ba9de4e0595e44dfa087e
  | 5, 5 => 0x72915a4a72143dc87204b9cd71c32b3571a61819714cfa4c7148b8e271183d97702787856ff835c56fb3043a6fa6f0ab6f3fb6976f379d6d6ef869c46ee7032b6dddd4806dbdf9656d9555426d7bb1fb6d1d7b1e6d1add8c6d183aed6cb6e1c46cb624006ca37d236bacf3e16b6d32f76a9f2f8b6a5488926a2e8cee6951911a6938c70368e71fef68d2bec668854036687fec41687b038068430cdf67ec53cd67a985f567a4f604678498b6677b32e567132f3c66d59c5e66b259de668e444e6596c2616577354964f97f5d64ecd3c364803dd76339407b632dd88762e8f60562c56240620075d561e7fa9a61a1e08c6171417560b49e32609d779e6076b48e
  | 5, 6 => 0x87cbea9887a859b68648b546860715e785fe7b9485b048bb8593cfa0858c9e3184678d0684257e1b839b0a2c834ce7f382af7b0882a92a1781e24d5e81dc530a817c88008171190381087bcb80afbbf4804e2af7801a738e7ffa8a3e7f7572657f72cfc67eac597e7d481dbd7d40dcfb7c80402b7c75a8ae7c6ec3b77c4d804e7c2de9447c1ee3577b07dd287b0417107af74c1f7ab171eb7aa5e25d7a42926279cda7fd78eb17d278e8753378c6800078731d2a786e48dd786d6b3e785d150177ba7e3a77b761ee770586c67647aef57635d6ba75c0efaa75468aea7529b57c7523d26874df671374da822e74da3dc474c1abad73e3465273645abf729ddbb8
  | 5, 7 => 0x9b2702f09afffed69acc16349a7288c99a54030a9a3e245a99d15360993fb80899003ed5987a5e0a987986c5981da39898014e5b97e7330a97b4092f96727c2a9640edb8959737709537343b95126871947f8c80941f625993e3147893ae3f0d93ab9c6e93787a5491e46e5291ca666291441ecf9114f09c90e4dca790b6a14190387e598fd3f41e8f395c8a8ee5a02f8ee363448e79fc658e73e9f88e5d06f08e268a5f8dd13ada8d5f77018d42f5938c90485a8c721e388c698e918c663eff8c0be01d8bb91c8d8ba9e4418b9cf65b8b765b228b46ee708af8a7ac8ae563828ac4a4db8abbc3268a791d118a6ae5a38952bb0b88d8b71d885100b488414ab3
  | 5, 8 => 0xab2a9fc3aa1af731aa17f764a9be2957a9a12cd5a997d75ca95f5d4ba95977dca90a91f3a840dcf8a8247582a7e43f4ea7e14681a7d9c028a78d258da755fa07a738d2e4a72a1354a710c321a70e2082a6fe3bb5a6eed0ffa61ee491a6009584a5ec262da539ceb5a50dc45da4cec79aa49adccaa40f3b98a3e09118a3a42b72a319a396a295f6f9a287889ea26f5bb3a1f065ffa0b28a08a08d30f3a07f2c87a056725ea01a1a5ba00fe7609ff997a49fd526b39f390ed39edeaa509ea3df5c9e95a9619e5e3b069e3c14659e27bcc99dd368059db1b3269d86193c9d62a9de9cc27f7c9c8a26b69c7b393e9c7a175b9bf350d59bbf1eaa9b8bcba39b6985b6
  | 5, 9 => 0xc3d8a85fc3b35b3dc37d6733c1ed3a8fc1d80875c1a02a01c15ce069c0d957aac0a424c7c06443a7bfd198b2bf6c9bcabe7590ecbe15a8c7bddfcd7fbd5506c0bc633b3fbc555755bba99d51bac4d1b9ba98ddb9ba86746ab94478c8b8d71322b7fac6b0b7f48289b7cc0012b7c5f410b7b03758b793b50eb6cffbabb6614430b62932a7b60a2f3cb4fa808eb4bf379db4b0499cb45a426cb452aa5eb2e495a8b2a56736b2a2c497b2a28d47b1c25a31b181ada0b1545137b13f995cb0db82d7af72efdbaf6fdc32ae95e546ae860aaeadc14381adbea0e2ad6a3a7daca4b40dac7a9820ac6cca21ac35d769ac303874abe656b2abc0604bab98cc0aab572343
  | 5, 10 => 0xd53bdaa6d485df7dd43bcc69d431f321d408033dd31af101d2ca7132d2c75d89d1f1de17d1a26b63d181e21bd17948b1d150430ad14b7666d120ff2ed09c07e7d03c371bd01d33b0d0111f09cff5a699cfe03448cfc44b78cfa7612dcf8bf1fccf4b2fa2cecc9b10ce74f094ce6543f2ce5f080ece5bb87ccd66bcfbcc4e4f7dcc2a2d68cbe13b6acb361b8ecb1727dbcb07161dcb04e8d8c9fd811fc9bc2ce4c9427f60c938923dc884bc50c83d6440c7eddfbdc7c5e79fc75ac4a0c6ff50e4c6dc2453c6ae4cf9c659994ac6330426c603be69c6011bcac5e18f7fc5cb991fc5ca2d10c5bc939ec5144f7fc4dd5cc7c4d6801fc4a7c4d1c43220f0c41f9962
  | 5, 11 => 0xe9093de2e908b6eae8af67ace838f954e779c16fe5f61604e59f1f7ae570b792e4df9120e4b461c0e47db65be3fba61ee3f17360e3b00425e3ac2c79e38a59fce32e3a24e2d72701e296693ce25edbe6e22a6604e1b5e043e1b498d4e19273b3e1547482e0e4ea96e0e17694e09c293edfc3b5f8df8b30a6def0613bdeeffcedded960d2dead96cbde757f0ede4445b0de329dd6de2fa38bde27b086ddfca040ddc21089dd1698d7dd02e810dc003f03dbfc6004dbac7a02db939148db7cc7efdb116b7cdaec84c4da32b065da0465c7d94baa25d8fc3080d8b4a6b8d8975762d830a7e6d7db0e3ed7d0f5f6d78c299bd78986fcd719901cd6dd18c4d5926644
  | 5, 12 => 0xf84f2025f8188b69f800e924f7d892a7f71db6cef6d9238df6cf35e4f694ad4bf6920aacf6419cd1f5a695bcf508fc07f4e277adf4a7c461f3c4a9c4f389e6d1f3798654f30f34f4f27f7d4df226653ef22351f6f1f7fb20f1e79e4bf1c51d43f1c437f6f17bb1c9f150b300f13edcc0f0e158bdf054e835f035aff6f035a8c2f0330d57f00cb33aeffdea40efde0a75efbe81ebef925810ef780e35ee364912ee155ef1edf9c8fdedc8a0c8ed7f5b8bed683c7fed1e2315ed0ad840ec749dc3ec4d4a99ec402aa7ec1a0595ebf9bd14ebbea29aeb889f12eb6f51bfeb092602eaaf0c5be9f7188de9c9f00ae9b09530e9a48975e9700700e96bb2c6e95779a8
  | 5, 13 => 0xff98b13dff60d318ff601b20ff41f2aaff328e7bff02f77efec77af4fe94c83efe6556c2fe1ae800fda270c7fda07805fd67f02cfcaf1ec8fcab46d8fc1b8c4ffc171740fbfd0932fbeed8b9fb032803fa297dfcfa05a8c1f9632921f85392e2
  | 6, 0 => 0xaa46e0d0a97b53a0a6374660a33b15009e2d53209e0b10209cce1e909a3d86f09699bff095a65360916324809044ebf090390ad08ec35fa08bbe3ad08a7709b08514989084644960843a1f70838bf6e07b841c5077a356d073af07507231fcf07022f1706f4b6b406ef9f1906c6225406afbd0206840df906748bf10667bb3406134596060639ea055c6c69051f0cfe0502d1060480980c046f0760043edab10419fed8040f8ba004026b0903f2ec060378f852036e871b02fccd9e02e4069402dd47d102d2178a02b0f064027a4c7302274ca801e6c92c01cbdcec01c93a4d0192db44018ba9ef01689d2600ffe30600a3e5a60085318b0071b204005dde9e
  | 6, 1 => 0x14d541c1149b741214183b9f13eb7c0713eaf83d13da2e3313ae7dfe1397d12f1380aadf137d07531352fa22132b623c12e7204b12cb42f812ac373a1295a8a61293b1b71249a947124461171188ef0e113d7a2210faba9710e6ef591063a88f101d52f10ffd05e50fcbd32f0fb37ba20f9dda5a0f968ca50f8ab47b0f36a4ac0f066df00efa62fd0ef7f5280e910dd50e3a84df0dfb81030dd5380c0d603d620d4f12330d448b8c0d281b5c0d0c25610cfd5a8c0cfcb6460cfab7ed0cc0023f0cb950230c9816230c7b098d0c70c05f0c3ba5e80c1494a60bd6997d0bbefc5d0bafa0820b720d5e0b5f5a2c0b281df30b139cd20af3f5660ae767d10aa9d631
  | 6, 2 => 0x1e03f1c71df257191dca61691dab13001da1a4901d8bfcc61cdd1df91ccd8d441ca9f0671c9abd641c8353921c80b0f31c5e06571c185e931c0e46851bd08cd21bcd7ad21b9eae631b86b2901b79593d1b40efd71b21a7391b1217ba1b0511051a46889e1a3d9d911a23ec0d1a06094419d4c67b19b565d919aa5ef619a28b4e1973d17e191164481903200418e1198a18cca47a18cc313f18cae1d4183fd8cf18141b6017f4878517e341ca17c8301817b72a4317a2b9c017238b5516c23c9a16c101f21686284a167340ec163ac9dc16102f2d15fa4a6315f7a7c415dd45f515acfeeb15aac36c15aa5c4c154b657a154434ba1515e62a150b757f14e0f4a2
  | 6, 3 => 0x26d50a9d26bd120d26ba6f6e26a8758126a7d8c826a3a13426753ad626749b65266e72fd266bae4c26002e4725b8a1e725ad04ce255adc75254ef49c252bc5f325205f6024bb8c30248a8db22454e25e244abdba2446d0862427cd1b2400400423f9fe3a23f5d9a623d5027a23c109bc23bac90a235b38e2233f3a98230fda8522db36ae22c72bd0228f65252281fedb226651e722599ba022454aa02244f16421eefee921e332d22170fdeb21241d3821218dda20f8cee720cc5aad2078518b207819f5206fc97f2045ccf71ff3064e1fc0466a1f893f6b1f5b853f1ed2dcd31ecbf1fb1e993ead1e5dafe41e51df251e3e90081e20ac6f1e1eae861e0ae966
  | 6, 4 => 0x31ca2eb731c95a623197a60e3178c05f3173b69d312dde4630d5410e30d4066630a95259309c0ce3307d75ec3071bfac30268562300ad86e2ff2c0c62fe977eb2fe912702f9385702f33b9ab2f1584722ea27b962e1ebf902e1cd8122e0939a32def36912dbb551d2d8b32a72d7a7f0b2cf1538c2ceeb0ed2c3a001a2c0fc8bf2bd5441f2bc532f62bbf7ee42ba8cae02b9099ca2b4b67b32b1b8eff2b0bc6c52a8790be2a67ec762a43b9942a33170b2a30746c2a1beedf29fd525229cdb58d29c73b302989fded2946741129186e5428b3edc0289078e82844220527dd5e9b27965c082759ec602759126427579000272b389326e8400426dec9af26d6c1b4
  | 6, 5 => 0x39e5df8639a9b8e53964056b395f8f70395cad84394bf55038df016938c0158638b4a4a0389bb6113889af2e3877d0723870b458382f257838169c09381583ca37fa522337dd65dd37a1d8d9379f820737882cec37868d6337761b5d375dead5373518643727700136f9648336bcf4db36854018367b5424365d2899363ea1a2363813183634ff6f35e61fde35c232b435bb09f735af567e359d0d1e353a1ca53510930434f5143734f2448534ef840134e313043494fb79347955b334584003343c8eaa338242f63331ed5e33126f613300027932ff583632fafaa632d04c7a324f3ba7324edf1b3245f358323d3741323a3cf632117f9c31f2a49931cca9f4
  | 6, 6 => 0x4563143144ee87dc44b485bb446cb85444461b7f444378e04427a84843c5721043934ea74366b93b4326a972431d74f7431c11f54319568542befb0e42999abe4228a80341d4ccb341d33a3341b1e79641a9607c4197afda4189f4f641782dc64156b7384121e2c040fa74b440d54fd83fff155e3fe964233f960cb93f6de0e93f691b6c3f1e97c93f1c20c33ecbdd173eb9adfb3eb9a5c63e9b34083e6e04163e3f74ae3dfba2d23dbb050d3da32a103d8eada03d8d94bb3d3db53d3d13d74d3c98609a3c5e25813c4392bf3c2f2c4e3c23b2963c10918f3bf4526c3bc7f6e53bb099443b845ada3b52e0d93b2fb92e3b0bd35b3af3a2453a74c4763a00af6f
  | 6, 7 => 0x4f5259324f384f124f2cc5764f1cb44d4f15e0194f133d7a4efb8ecc4eb69dd34e60acb84e2117234dfd3f054df53c0e4dd65d884d5eab4d4d54d3a94d3afa434d36b7554cd359394c5d15204c4ed2444c49e4e84c2e4ef44bb9f4bf4bb084194b86bb114b6755274b5a4aac4b2850394aed78b64aec73f44aaf11574a82b9ea4a74304f4a0cd0db49d3b2d549cc1cbc49b12f27498932ee497ad99b496ce947496a3a9e4963b7ea4939d9cb48f9162848f6738948f1cf4d48b25dcc48ad984f482203a647febe8c476948044719ce5f46c0f6b946be541a469820df468a16b8465fc7b7463f7de1460647aa45ebc7d445e8489345cd20d5459c72bb456980ce
  | 6, 8 => 0x5909f39e5901fc9958f064ae58d9169658c255ed588b0df7585ce0735828e11c581566475810a0ca5801fd9157e83cae57644855573787295734e48a572e0e8b572036c456928f37568e7d495672e7555669f0b8565ef0825633a72c562a26dc55ed1f3355e65bb455c76c0e55be471155a2865c559ea9bd559d74af5520dbb95517c06254ff7b3654e95eef54ad4c6d546f7c435443741353a34aa8538627a2537a43e45340f942530cb3b45309d84a53079ab852546c6051f7c9e351c4ee7651a207e5517e5000514bd803513642ae5100f51a50e389b95084eb3b504da6ad5049f76050495e375007a29d4ff924524fd4a9d74f97a7cb4f85b29f4f841d30
  | 6, 9 => 0x64aea47b6481377c646d84ec6413f2a1641054e863ba17d263a873c56363fc716358dad962c5624062c09cc362a401bd628de576624dd5b2624a60d06217f8a962061a6e62026a2460d21a07607b59ca603074d4601d232e5fbbf19b5f8dc6625f5c7a9f5f32b75e5f1f783c5efef69c5eaf07785e934d325e8fcdf15e1f5eff5dc8ac705d4da9325d3f5eb35d10cdad5d0ee82a5d0026035cf95a825cf26ea15cc431455cb7dc245c97d9d85c8237115c536f185bf046185baced635b91576f5b855a2c5b80dd615b6e1b275b34e7345af95a305ad7736e5a866d6d5a72549f5a117ffd5a07de4259a61fcc597cd536596705d4594eee82592f25375910d8c9
  | 6, 10 => 0x71ce493f71c54b22717678037169db4b715e9e5971329355712ddedf71212e76711e53d870a982ef704625f36ff756026fc96e066fc7bc226fa947ce6f8942426e8280b76e2ea1576e2a7b956e10a2af6dcc7b086db4f8616d8fbfa36d5f90896d015bd66cd73de56c8815b16c3885df6bb439126ace96a36ac9c2566ac8e4b76ab36eb16aa1c4a86a6c73d46a5c62ab6a4ff6426a3a421469dbf2956955fee56943492b693fc9ea68f17cbe689ebf0b687b038068650c36685d33ca6816db266787a0be67363b026735fba7670a286566d84c9f66ab87f66692ab186666dc74662499356616f5f165eb532365bfd43865a5e81c654269df653fc74064ecd3c3
  | 6, 11 => 0x7b143de37af2d96f7ace22627aca7e837ac3ab527a9cd6fe7a5f98b67a2fde807a2833e27a2764117a0afd4779e24b80798c60ac797e162d7967763279457aea78f9e33078eb17d278e8753378a651a67874e7057835483c77e3d3957772ae78773811aa772f56c3772c524b771b280e76d1c53b76cb314676a4ac2176a209827664350b7620cfd276034a8c75f683a575b74b2d75a8616c759a9bf97592c0797574d4eb756f30227548ab18752c2745751c6fcd751148f774fff23b74da822e74c3ae527481783e7444c898740b5db073fe109a73f8e79a73a25c7c738fd9aa735440ee73476e4872a9da8972a503b1723474fc723253c5720e8b3271dcf10e
  | 6, 12 => 0x84d1b017849976408462fab684411089840c070383d6e4eb83d04dc4839435fc83706a15831fd68883048132829edd93829c0a618298c0a9824505c4820ce30481c0355d81739c31816b23b78155252381204a0780fd8a2a80d575de8090e75a8090ad85804e963c804d91ff801a738e8001b3698000ff177fdc51a67fd2c5617fd0e2217fbaf07a7f0e61d27f0950ca7ee9505e7ed1e78c7ecb75c87eac632a7e6c085b7e6759967e18c1f77e0117047df92fe37dd902e87dbb74cf7d7476d47d1800dc7ce565107cda884f7cbe872b7c19d7447c0006f87be28f4e7bccc38f7ba480947b754b027b62296b7b597ee87b54e9d87b3e03167b2a193c7b153628
  | 6, 13 => 0x8e5e24428df030768db74ff48da777998d6745628d259f0d8d208b7c8d1e7d4a8c740f078c716c688c6f4db18c3d87d18bdc23338ba0a9ac8b94fa028b9126ce8b7d250f8b4ab69f8b4597c98ad5003e8ac78e468abc87638aa9da908a791d118a5eb73089f341f789ee9fe189e5bbbf89be5dcb89b2ec9d896e05c28906aff288da588588bba42d88b72e328872a8e9882dc0638767d63f8751f0e58730e7338706bb8f86eb0e1586c0fb0f86beb6a886b8280d86a05135869b1a258689eef68672d8d68670c2b48642689e861c1907860715e785d2f2e685c73d8685bd171c85b8ebb485b5e65085a4f9988595096f85949afa858c9e31853e8f6684de9fd1
  | 6, 14 => 0x991a699d98fb232d98a8847598a02c6f9889069a987a5e0a9850b4ea984e124b98496e0f97e7330a97d06aeb97c9aa7796d18d5196b4604f9604a79995bcb4fc95b76679952a244c9524bf9794d0c13b9442e2f4943ae17f942748c593d9543d93d3a2d693ad4c1493a1c48b93794ea993787a549377c982937203e192fd633392fc86f392f0429c9295601e9284610092832658927e96409255111d9233e60a922eaf8c91682406915cd877913a23c990d4224d90b9b47f90ae55fa90833642906da9a19056b7fe8ff3b6008fdf97088fcc67ef8f99a36e8f64bbe48f4f3ce28f31d1008f1df8f58f166cc68ef62a8e8e9681408e7576068e73f2e08e6c5945
  | 6, 15 => 0xa14dadaca1183b5ea0fa3f01a0cb2c81a0474fa5a01cbcfaa01a1a5b9ffff8ce9ff64a2b9fd86c919fc48e2a9f91547c9f85ee3c9f429f839f3b0b0a9f3174549efc99819eb9aac29ea9f7f49e9d5b149e78a8d49e619ab49e5638aa9e21ffda9d86193c9d859a7d9d64524b9d285c729d1c90549d1a586f9d0a80149ce3e2039cd597849cbe94699cbaf34d9c9eefc89c9a718e9c5980089c1879679c08f21d9bd08c7c9bb58d929b843def9b73e16f9b505ba49ad87dd49ad083e49acf11b79aa5df949a6096739a1fd44a9a1b218f99f2e1fe99c6162d99b36eb399b32e4e99a82f7a99944c5d998c85cf9986b9b3997cf62d9953c1c499393ff099216646
  | 6, 16 => 0xab13cc82ab12d7dcaaef51d1aae4771faa88688aa9f29b7ca9db6f32a9a1b9d9a97a9527a944d574a92b7524a91752eaa8c2be7aa89f0f06a8889954a86ef86aa85ed653a84740d1a80334eaa7f76650a7f0f797a7de0fd2a7c215faa7ba7c0da7a6e7cba7976885a75f422fa7599c53a757b4d5a755fa07a750ca0fa71b783ea6c60f6aa6b8298ba689b3dba66a4e0ca602634ea5f53b71a5f298d2a5ecc350a5a723e6a59bcad5a54c983ba5426e99a515e5d3a4fa5ba7a4cb1d88a458e6d6a434c3e6a3eaf04fa3bbde13a3a0003ca3610788a358806ea304cd06a2e32719a2d8cfd0a278fa8da2534b17a243cc14a240d1b5a2056289a1cb55aba1ae3550
  | 6, 17 => 0xb3b79946b3711837b366c638b2e562a0b2bb88e9b29ea9b0b28a5633b25ab3acb2515e38b23bd84bb2340b2db1cb7437b1a8e2edb1a84444b1a3da30b18d3f86b17870b8b173f272b146c7bdb10e7ab2b0e491c5b0dbd1f0b0d10a65b0c2758fb0aa99b9b06e6b67b02a8e9fb0030e90affe92a4affbebbeaf33a48aaf0dcb3faee47718aea4f429ae3f02dfae2ff0faae1cb33dae12029cae0c3512ae06903badbefe3fad67e6d2ad4ae149ad39bea2ad35db03ace1ede3aca7d264ac8b64edac650946ac5e3149ac46ea7eac389fffac337a87ac31d9dcac0e4b8fabdbe112abc85509abab0ddaab97c7faab5d056fab490b7fab45957dab39ea67ab261b9e
  | 6, 18 => 0xbe648cf7be441a03be187e2ebdca8772bdac654dbda1e105bd4a6355bd0aafa5bce40726bce26f11bc5f1069bc5bc974bc17a65dbc07bb6abc06d4f6bbf3080ebbdfb473bbd686abbbc139c4bba8e237bb9ee09bbb94e257bb459590bb298edcbafad075bade4529bab30a89bab11c8bba98ddb9ba88e31cb9eb7105b9d7929eb9cf9bfbb9c525b6b9bfc0bcb98b764fb95fca4ab94478c8b8f21cdbb8ae3703b88e7d9fb869af75b8680ad0b7fffb1eb7db82a1b76e79e8b76e7596b7540012b6cffbabb62d1fdbb6178b31b5d61797b58fe44ab56a0911b5688252b55e8770b4bffec5b4a2ecf4b4882589b448b408b43c87cdb429de0db427bc99b3c10c55
  | 6, 19 => 0xc7a494d5c79a7315c77c1925c71f91adc6d77658c6d617aec6af9d1cc68fb06cc67464f6c666839dc6368a06c6330426c62e3ea9c5cfe48dc5bf74dac5aacc6ec5760a8bc5692bb7c522d702c5132b72c4814f79c46fbcb5c43220f0c3f2941fc3ee49a7c3abbc83c3a3d2fdc3950681c37c78a7c33a1f99c30ca9aac29b9dc8c26c9882c201794bc1eb80cbc1893b6fc163dd84c12e7cb2c1281489c0e4404fc0dd318ac0dd1bd4c0caa856c0c0bd6bc03eede3c018510ec015ae6fc0110a33c00db739c00121b1bffece45bfb78d4cbf8f52aebf8283c6bf6ffabebf6d94c8bf5f5726bee12440bed6ea03bec6c7dbbea9c8f6bea2891abe9df0f4be66fc16
  | 6, 20 => 0xd3ad3162d35a8fe7d3104f32d2e0fc8fd2cd73cad2c2333ed26519f1d25490ced1d89570d1b80cabd1877251d184a29fd16481c6d14b7666d1207b33d1167f96d112f85ad0effe7bd08b1d04d0601cbad040244fcee85bc4ced739a2ced30339ce92bb7ace88c6d6ce867e28ce5bb87cce39f27ece118e6fcdd84168cdb72832cda354cccd66e63acccc670dccb9d76dccb0eb11cc6db820cc5f1ea4cc470fa1cbc44c05cb1727dbcb102031cafe6922caeee9dccab11daacaaa252bca26d59eca0ef032c9e179d8c97f33c4c93a2125c938923dc928f111c8f204e7c8e4d72fc8bf14f4c8702f0bc8188d4dc7f99dbdc7eddfbdc7e9c554c7b364b2c7b0785b
  | 6, 21 => 0xde200b41ddb1024fdd5d5476dd53a086dcdc4cd7dc344660dc2c2255dbeb7b3bdbc130ccdbb2f321db4a608ddaa5b390da99eaf8da61719dda557198da51f257da48223fda3446a9da1c054bda142625da0547a8da0309a7d9d1d6f1d99fa2dad980993cd92abeb4d8fe1221d8d82e45d8c18a68d8b6c7fed8b49307d8a653a3d8770a81d8722671d86d9421d818fd0ad805284ed7dfa6e0d7d697c1d7cbdbaed7bfec5cd7b4e579d7b26a7ed7a5a397d7457652d70f1a9dd6d7ea33d670ba5dd649c4edd60b7d9ed5f2b8e7d5999281d585a26bd57e359cd575bd22d5517beed530cd1bd4fc985ad4cc3432d4c1a657d4baf868d485df7dd44f0a1ad3d2c530
  | 6, 22 => 0xe7e3eda8e7da12fce7cbb9a9e78262ede7765d78e742af5be7068e69e7033ddae6efe625e6efd524e6892fabe6722318e65ead90e64ada2ae6325221e6121aa8e5d4ffcde5b933dfe5313637e4e3eabfe4b3a124e4905defe46a57c6e4537499e42a9522e41e00e3e3f678cbe3de8d89e3cb9e78e35eb41fe3564f9ce3535220e33bd1dee2ed20d4e2e3044be2c881d2e2489426e240074ce219fb64e2132d13e1f5724be1ee14d3e1e6d5a6e1b79949e19b9b5ae102bf3fe0c27d81e0c012abe0b36170e070d86ae025acc1dfc3b5f8df7bb149df503134df3735cadf36160cdf262fe6df146c46dec720cedeaba4fcde757f0ede4106fade4030c5de3b59ed
  | 6, 23 => 0xf091a75bf08e2d62f01fb990f007f1a9effdea40efed1aadef0a9841eef14a4beecd9d3ceeb20748ee9a3e45ee25bafaedfe8b15edda8dacedd0af98eda33940ed8a82e0ed52dd47ed39fcabed2bffb1ed19fc25ecfd7f15ecf4b7bbecdfd83fec84f775ec58fa82ec57b090ec562df4ec54b6c0ec4b622bec45beb6ebd406ffebbea29aebba3f66ebb4f88beb89e088eb776096eb700ea4eb4146abeb332dd9eb243947eb1d25b4eaae70c6eaa36485ea9ac4f6ea8e40c4ea4b8723ea36880be9b58c03e9b2e964e9ab2abae98691f7e97db3f9e977730ce9744500e916f631e8e42491e8d94390e8d053c3e8b15058e8a84cefe8701b01e8562155e82492e3
  | 6, 24 => 0xfb609372fb5dbffdfb2bd1b5faa44f26fa720a2dfa2e3919fa297dfcfa129bdcfa01e3dff9f6bf98f96a02dff961e1d2f94a3a3ef9185dc8f9057d40f8d96105f8d74d7bf8d5b6f3f8acbddef882a432f879feacf845e4c5f7f1b1f0f7eb446df7eb2a83f7da7c6df7cdb544f7478091f74144bcf704b2b9f6ef0747f6e2df4bf6c6ba7ef67abcecf6562d31f652dd9ff5f202e6f587d09df58397c3f582c2c8f560d4c8f51dec03f4df5d57f4d5c5ecf4ac8325f497ca5ef424b3c6f4184c1cf3dbe676f3b6b8dff36f0f0ff2b95817f2401118f2325634f1da8a92f1d2df89f1d2ae15f1bc4c91f1a2d5f2f18e07f4f1587ac6f0fea3d5f0fad623f0cd18e7
  | 6, 25 => 0xff975a82ff82b449ff6faa79ff61bcaeff328e7bff30b509fec97861feb9a006fe796c29fe197c94fdfd34e7fdabc640fd9f2a0afd647821fd63d3d4fc9158f2fc0fb665fbf52c67fbeed8b9fbc51578
  | 7, 0 => 0x22448be9214c664420b8053b2078518b2051a90c1e20ac6f1e19899d1dec13431dc3af571d44b5ab1b0c963c1a3d9d911a38d81419b565d919a66dcb1943b97d17b655ee16a6373316463ad9163958e91619e36c156fc0611539161d143eac4b136733c712ad228512a1467011f3356d11b6feb80fcbd32f0fc70db20f9f7bc20f9ab6450f0569e00ec7ac510df60a700de22c090d603d620d4f12330c8f8ce20bb0ff430b5e997d0b281df309ec976e083b58230838bf6e080f00b6080324a107715fa30718dce906c62254064671b605ae739b0594355204ef2b30036994cd035c15e302587f5e02274ca8018fa1c000ec874e0095fe58005183e90043396a
  | 7, 1 => 0x4082b7d04031f7c54003d4223f2ed2b23ea55e613e55aa113e3c9fad3db5c4253da594033c89f64e3c2f2c4e3c04803e3be4ac673bd653143b4d48c63b0dd7453a7cbc833a6b1b713a5fb8e938fce69d389af75a38289a4e37f56e2136c831cd35c232b434f514373490b0e33484217c346e472e345938ed345551e23430462c333fcb4b3330c95133170ad7328a33f031c95a622ea484632e6c0b082e5c8bc22e57c6452e1ebf902d8b32a72d4f1bbe2bbf7ee42b6896532a9c8e8b2a7fdd4329fd525229e206dc29a42bec29186e5428d6cd9d28b7b111289078e827dd5e9b25f45a0a258313ae256f1b312495b66f244abdba23bc3a9b22dd9ca4226651e7
  | 7, 2 => 0x6787a0be6735fba766a0421165eb5323655fb6a16546c2d96505540265007d2a641ad7b96304fc68616ad6cd60bfae8a5f32b75e5e1f4b135df839d15d844b105d0ee82a5cb7dc245c4358d95afa38845a81a7f05a72549f581a250b57e336d55719467856f90c6b56dcb0f556ccb4fe5520dbb954c0ecfc5494958f547c4b6f5468780953dc7c3d52feffc15242a53052013f2e4f6c36f74eddb08a4eaee8914e0866dc4df35b904d54d3a94ce1e6e64c8498174c7fd29a4bd84eaf4bbb3c214a70dfc04a5d770a49656ec4490f2e3148e9f6c24822e58747fdffd546c3f182463c5ecc4563143145093d4044f41d0b42a4d7b041add2ab41ac8afc41782dc6
  | 7, 3 => 0x9560467f9409aec993b1d15393787a549373b4d79196cede9179b1e4915cd8779141f5f090f8d48d8f166cc68efe3bb08d943e6f8cfc79258c7b4dc38c218fa68be7ff488b03fdee8ac78e468ac2c8c98a2be46488911e03871dc1d08634cdb685fd3e0485d4c82285d3f3cd84dfda7984de9fd184a4a2648337133a81b7988c7f28e16c7e7f6fcb7db42a847d2307bf7d1800dc7c4ebb707b62296b7b35d1fe7800731176e7eac775cfcb6c754bf8cc74685c7d7351a58f72b13d5d7284e5f0725c7890719696316fa947ce6f0a97d76e9142d06dd95f946db4f8616d4e52e86cd73de56cd278686c9c546d6b77f6f66a90c1b569ab8c82696f52e967ee39f2
  | 7, 4 => 0xb48fc164b4047721b29a675cb28a5633b28590b6b26930b2b13225f5b0c2758fb0278771afb786ceaf9bf0daaf84222caf6a0245af57cabfaf3f809fae1cb33dadf05bd0ad39bea2ad311586ad0c9604ac1fffb2ac1b3a35aaf9db27a9f7b89ea9ad1fc7a92b7524a91889b5a90a14a1a887d2a8a650ab2da62ee4aba62453c0a540dc19a5170262a4e5cfaca48f84a6a403bdbda3a24136a2c7f440a21ca4bba16944b8a067ae8b9fd82e499f91547c9f475e479ec082bf9eb9aac29e8d53559d6e51559d4afa529d0f3ed89c0957f79aa2ba4a9a74054a9a47addd99f2e1fe99ac43889850b4ea984e124b98029d5f97a135e5979de81296cb22e995b3f9e7
  | 7, 5 => 0xdec25b51deb473fbdde55a01dd789f2ddc91e419db726faadacb947adaaf8c40daa5b390da3f6721d9d1d6f1d88a11b3d86d9421d7784025d736a5c2d72cca32d70f1a9dd6177c6fd612b6f2d5e93bbcd49b80c5d3f3557dd2c4f68cd1f4c782d1229a47cfbca813cfaf19ffcf600c8fce870163ce14dabfccb0eb11ccad6bd0cbf33e0ecb100c80ca0de3f7ca011d10c79a7315c738785bc6b0cfe5c6847878c6330426c62e3ea9c528ed43c4e163c0c28d1a22bea2891abe66fc16be623699be012b86bdab1f0abd4a6355bad97facb9f5ec8eb9d7929eb90b1695b88e7d9fb81aee53b6d6810ab6cffbabb6cb362eb6ae9b28b631ee78b5ed04e6b4fb7aab
  | 7, 6 => 0xfdfd34e7fd89ce1bfd4f6edffc0dce55fbc51578fb3ca939fb1051ccfb08b190f9b78f6ff9219bcdf7892ad9f77f7000f70f6671f6e4c00af66b0519f65de482f64e657ff5584717f4d5c5ecf4aca09bf490117bf4275665f424b3c6f36f1f65f34d38eef22af4d0f19c03f3f18e07f4f124f1daf115197ff0da5903eeafd16beea23994ee9efd09ee8379feee6b2fdeed2bffb1ec84f775ec3ce714ead57825e98c72b6e84d7c5fe7de3c41e7d99207e707fc9ee5418878e501d4c8e48dcfade3fe4f6be36f554fe3583137e3289260e3097015e276f2b0e1b00d1ae171decde12916b5e02c2911df87792adf503134def91588dec720ce
  | 8, 0 => 0xf9219bcde96adfead1229a47c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd8159b5297d2307bf616ad6cd5f32b75e4a759e843ee0119020b8053b1a3d9d911a38d81412ad22850c99170a02274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000154015401540154028a88088a8a88088d555000055550000a0a0a0a0a0a0a0a15555555554015402a222a222a2200005050000050500000
  | 0, 1 => 0xaa00aaaa00aa01555400000001555402a802a802a802ad555000055550055aa00aa0000aa00ab40154015401540162222222222222220000000055555555
  | 0, 2 => 0x8888888888aa88ab4140141541401416a222a22000000005444000054440000aa0000aaaa0000aa1414141414141416aaa80002a8000005050505050005000
  | 0, 3 => 0xa888a888a888a88941414140141414140002aaa80002aaa8505050550505050a0a0a0a0a0a0aaaa44444444444444442a802a802a802a85550000055500000
  | 0, 4 => 0x888888888888aaab55555555555400022222222220022005050050050500500aaaa0a0aaaaaa0a15554001555540016828282aa828282ad050505050555055
  | 0, 5 => 0xa0a0a0a0a0a0a2a200015554000155402800280028002805544000055440000a080a080a080a08141414141414000028282800282828005050000005050000
  | 0, 6 => 0xaa00aaaaaaaaab4141414145454546aaa802aaaaa802a8055000000550000aaaa0000000000001414141414140000002aaaa8002aaaad500550000000000
  | 0, 7 => 0x2020222020202235554004555540046a2a2a2a2a2a2a2a55555555050500000a0a0a0a0000000155554141555400028282800280028000000505000005555
  | 0, 8 => 0xaaa00000aa000000015401540156aaa8282aaaa82828505000005050000aaaaaaaa0a0a0a0b5554141555540002aaaaaaaaa8000005050505050000000
  | 0, 9 => 0xaaaa0000aaaa22234141414101010102aaaaa802a802a800000000000005555a000a000a000a0000014001400140016aaa80002aaaa8280000555500005500
  | 0, 10 => 0xaaaa0000888955555555555554028282800282800000000000000550055a0aaa0aaa0aaa0aa0001515000015152aaa80002aa800001111111101010101
  | 0, 11 => 0xa0a0a0a0a0a0a001414141414001402aaa8088aaaa808884440444044404440000a8880000a889414141414155555622222222a2a2a2a4444444444444400
  | 0, 12 => 0x88888888888088815111511150015002aa22aa22aa200005051505150515051aaaaaaaaaaa0aaa14001400154015402a802a802a8000005555000005050000
  | 0, 13 => 0xaaaaaa00aa0000015415541554155416aa82aa82aa82aa80555055505550555aaaaaa00000000015400000154000002aaa8000aaaa8000d050505050405040
  | 0, 14 => 0xaaaaaa00aaaaaa01414141454141414400000002a802a805555050055550500aaa80000aaa8000111111111111000028282820282828205040504040404040
  | 0, 15 => 0xaa00aa00a000a0014141414000000002aaa80002aa2000044444444555555550a0a0a000a0a0a015151111151511112aa2aaa2aa802a805050000055550000
  | 1, 0 => 0xaa00aa000000015555555541414142aaa8000222200005555555500550055a8a8a888a8a8a88951500001111000028282828282820200000000000555555
  | 1, 1 => 0xaaaa0000a8a800001554155401540156a222a222a2a2a2a50505050505050008888888888888a8b11111110101010100002aa800002aa80111011111111111
  | 1, 2 => 0xa0a0a0a00000015400000156828282aa82aa82ad555555550500000aa88aa88aa88aa895001500150015002aa82a802aa82a804444444454544444
  | 1, 3 => 0xa000a000aa00aa000014140000141428282828280000000000000050505050a0a0aaa0a0a0aab5401400154014002aaa8282800000005050505055555555
  | 1, 4 => 0x22202220222022200140154001401542820282028202825454545454005400a8a80000a8a800015555555551115112aaaaa802aaa80000505050405050504
  | 1, 5 => 0xaaaaaaaaa000a00111111111111111540002a2a0000222200005544000055440a0a0a0a0a080a095555400155554000000000002aa82aa8000555550505555
  | 1, 6 => 0xa0a0a0aaaaaaaaa0001555401555556a82aa82aa802a805444444454444444aaaaaa0aaa00aa015555414155554142a802a802aaaaaaac444444454445444
  | 1, 7 => 0xaa880000888800001454145414541456aaa80002aaa8008d555000055555555aaa00000aa00000044444444440044022222222222220200505050505550555
  | 1, 8 => 0x8888888888aaaaaa00001400000014000002aaa800000000000550000005500a0a00000aaa0000014141414101010108888888888880005444544454445000
  | 1, 9 => 0xa000a000a000a0141414141415555682828282aa82aa85051505151515151aaaaa0aaaaaaa0aa0000000155554142aaa8080aaaa8080d500555555005500
  | 1, 10 => 0xaa0000aaab5400000155555556a82aa802a82aa8055505550550055000a0a0a0a2a2a2a2b5541554000000002aa22aa2000000000000000055550000
  | 1, 11 => 0x22002200220023555400155554015682828282828a8288005000500550055888888880800080014141400140014028280000282828284454444444544444
  | 1, 12 => 0x222222222220222155540045555444448888888888888804444444444454445aaaa0000aaaaa00155540001555404068282aa828282aa80000505000005050
  | 1, 13 => 0xaa00000000015554140155540000282aaaa80002aaa8000555500005454a0a00000a0a0aaab5401554154015542aa22aa22a802a805555555505000500
  | 1, 14 => 0xa0aaaab5555555400015402a82aa82800000000000555400005554aaaa00aa00aa00ab51511111515151502828280028280000101010101010101
  | 1, 15 => 0xa0a0a0aaa0a0aaaa0000000151515152aaa80002aaa8002d5550101555511110a080a08080808080001551000011112aa82a80282800001111111111111010
  | 2, 0 => 0xaa88aa8888888889555555551111111202020202828282855555544555500000000aaaa00000a0a14141414141410100002aaa80002aa25050505050505055
  | 2, 1 => 0xa8a8a8a8888888880000000044444446aaaa82828282828550055005511551100000000002200231155115511551156aaaaaaaa82828005555554455554444
  | 2, 2 => 0xa8a8a8a8a888a889414141415555414222222222aa22aa25554555455545554aaaaa888aaaaa8895400000155540002aaaaaa82aa82aa85555555555555550
  | 2, 3 => 0x88aa88aa888888895555555555115512aaa80002aaaaa804544454445444544aaaa0000a0a000015555555551515152a2a2a2a000000000000000055555500
  | 2, 4 => 0xaaaaaaaaaaaaa0a00150015001500152aaaa2222aaaa2225555505000000000aa00aa00aaaaaa000140014000000002aaaaaa82aaaaaa85454545454544444
  | 2, 5 => 0xaa00aa00880088015151515151500002800000028000000555555555555554400aa00aa00aa00011115111511151116a802a802a82aa828000000050500000
  | 2, 6 => 0x20002000200031515151511111112a222a2222222222000000000000005500000000aa88aa895555554155540002aaaaaaa800028280000010100000101
  | 2, 7 => 0xa0b5511551155111112aaaaaaaaaaaaa2a454545454545454588008800aa00aa0155555511555555128280028282800285555555555554444
  | 2, 8 => 0xaaaaaaaaaaa0aa01115511540000000282a8000282a80005555555554005400aaa0aaa0aaa000014001400141414142aaaaaaa80028002d555554444444444
  | 2, 9 => 0xaaa0a0a0aaa0a0a15555555555515552aa82aa8282828285555540055555400aaa8aaa8aa88aa895401540014001402aaaaaaa802800285500550055505550
  | 2, 10 => 0xa000a0015555540155554002aaaaaaaaaaaa8005555545455554444aaaaa8a8aaaaa8a955515551540154000002aaa800028285555000055550505
  | 2, 11 => 0xaaa0aaa0aaa0aa011111111115151516aaaaaaaa820282055015501550155018a8a8a8a000000015554014155540142a802a802a802aaa8000000000001111
  | 2, 12 => 0xa0aaa0a0a0aaa0a00000000000140016aaaaaaa800880088000000055000000aaaaaa00a0a0a001555555414141414282aa82aa82828285544554454445444
  | 2, 13 => 0xaa00a000aa00a1555401555554000000000002aa82aa80055005500440044aa000000aa00aa0114011401140114028282828002800285050555550505050
  | 2, 14 => 0xaaaa000000aa00015551555111111112aaa802a8000000055505550545054500000000a0000000b5555540155551002aaaaaaaaaa828280101010111111111
  | 2, 15 => 0xaaaaaaa0aa00aa015551555141414142aaaaa80222222005554555454545454aaa0aaa0aa80aa811111115511111154000000000808080d454540054545400
  | 3, 0 => 0xa000a0a0a0a0b5541554111011102aa82aa82aa828285000500000000000aaaaaaa8aaaaaaa801400000014000000088008888888888000001100000011
  | 3, 1 => 0xaaaaaaaa000000aa015401540140014222a222a222a222a5555555055555500aa000a00aa000a015555515111111112aaaaaaa802a80005055505500000000
  | 3, 2 => 0x80a080a080a080a155115511410141002800280000000005555555501010101aaaaaaaaaa00a0015555554155554142aaaaa2a2aaa80005544544455445444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x980c120840882c060940202c20094038103419403860140940202c0617403858120d401054280340384c121240880c120f402040120f40700c120d40602c060940202812084038100c0540101002034
  | 4, 0, 1 => 0x18241e1d40701812124038184809411818121c403888140940384c420940202c40094038103e0a4020183c1a4038101409403078121d402024320840202c0609402024380d403818020040701836094
  | 4, 0, 2 => 0x2078120d40202c121240384c520940202c061a4020183c094030785009402024240f403828121d403058120840200c340f407018062740202c0625402018341c40580c121d4130083e0040200c4a0f4
  | 4, 0, 3 => 0x70185409403810141a4
  | 5, 0, 0 => 0x38e8000906a8080e111c82540e060484870a020200c34375038300c2004a81c08061b02540e350484868a070207c000d503810200906a81c6606048c940c03048c410a02160c006095038100c2f04a81c0c03048b940e18030245aa2c030ac12085
  | 5, 0, 1 => 0x30ac121d04281c28030483540e182582494a410880c120d503924060906a81c0c031292140e06018248ea07020e41246503914124406a90c8406048ed48204200241aa0702018063f503810521a06a808081f0a80d40e3e030f406a3c02018123b5
  | 5, 0, 2 => 0x2b044600304a81c0855048354183001824a8a070c018a60950393c0c3604a81c060906949404511800c12a4203024240850104460030d280808300806940430018243aa0702018065050393c0c4e04a934083904821466061502498a26010103e035
  | 5, 0, 3 => 0x38600c1a09281c062506875408060497810a072e8183e03503810245c06a81c08360483540e0601824b6a0702018b4095000380c0304a0100c032c821404300182490a0702018525850101012121ba81c22061284940e040f8ac1aa0601824ae085
  | 5, 0, 4 => 0x1044600909280808300199d40e03310243aa0203810cc03501010ca0304a8100c64048214c6070c12c12a06018247008502000c4090428100c290482140404308a812a073001834125038100c092fa8100c032e02146a03048d010a06150243a085
  | 5, 0, 5 => 0x10106003392808d6041482540e04388241aa06080243a08502018e009042808de110182540e0437024bca073692c341d5021b4126c042808d66a01825482040316812a07348180609502018d0090428100c3d1582140e4f0300c12a070201842095
  | 5, 0, 6 => 0x20a4120d042818f04b04821422060189410a04030404a0850101c083904a9dc220304821408032c83410a02039a852095038100c7604a81c7c060484940e060186890a041482410755039d00c092228082261018254e6060182410a020218420095
  | 5, 0, 7 => 0x3138121d04281c3e14018354fa060182410a07020186c7c5038100c093da81c084b0497940e4f018241aa0702084120d5038440c1a09280808303d00d404070207c24a07020184017502018547204281c0879048494000703058128180300c34085
  | 5, 0, 8 => 0x38d406092329dcd4090902150c040302438a04030a83408501214600304a8080e111582540803048dca8a8403810520950101c088301a81d04030483540e04408241aa04030242480503818121224298c087f3f02540e2c048481aa070881840095
  | 5, 0, 9 => 0x11bc080304a81c1212068754223001824a8a04180401254503818061a44a81c080601a21404041802424a84018250e1d5010100c2a39281c0803310694c0060484810a0702018ce125038183e032da8f80c0304821430060484810a041800c2e545
  | 5, 0, 10 => 0x2018068a04281c08831483540e8f018241aa070212c124a53692c121d04281c0809470494a2060182410a04032340608508818061a0428100c100d02140e04460241aa0702024f60d50300c121d04281c080601a2d40e04450481aa020207c06085
  | 5, 0, 11 => 0x24818061a042808083001961528043f0241aa023580c121d503a4c589201a81c086204849466030483498a044892c12085019e0120d042818060924021408060189410a2c018241a0850101c304b04a8100c034802140004030243880702094240d5
  | 5, 0, 12 => 0x38d40c2904a93422030482140407148243aa064d00012085011ac080312a8440c090902140e040f80ca8a264c8181212502018066704281c08060d825408064c1652ea000200c120f4039a842094b281c08064a82540e060484912a070202c06095
  | 5, 0, 13 => 0x128406090ea81c080604a81492060484810a04018941a0850381012124fa81c000906a7940e04030253aa063f0243a9c503a4d24030ea81006094702140407020a44aa070300c4e1d503810e41206a81c08094d835406090687410a070201840095
  | 5, 0, 14 => 0x300c12a8042809420401895404070200d4ea02021fcfc09513008082904a81060030495140e223692c12a07021e8240d503810960953281c08095283540e220300c12a070224d4803542010061a43a81c0ca3019f150a062702410aa2020182a035
  | 5, 0, 15 => 0x307c061d04281c080601ab9400040580c128070300c12ad5038440c092f281c082004835404070182558a043692c34085038100c0955a904080604a7540eaa000241aa06018251208502018fc0954a81d32060491140e040d8241aa26038183e005
  | 5, 1, 0 => 0x2019680304281006094f821404070207c00a0235810061a542010121243a81c08062c04940eb30202424a0742824240d50200ce40d04281cee130182540e0c0300c4aa070207c964a5012c8600004aac406090e9d54080601ac010aaf02018fc1a5
  | 5, 1, 1 => 0x381806ba0ea81c08065c84940e0404ae01aa63020c020095021e8060d04281c0c4e0495d40407020a434a02060c006095430100c1a5ba81c8a06019c9408060484810a021800c12b65010ccc20304a81c44030483540e045a92c12a0721018061a5
  | 5, 1, 2 => 0x1c080a04a01c080660849408063f06938a0702019800350104406091ba8080810048dd404bf1800c12a07088182025519818360926281c0c091907540e0404af81aa075e8180609520af00c0304a81c7c061582540ebb018241aa0730018123b5
  | 5, 1, 3 => 0x3068241d0428100c032c02140e06000258ca02018258ac45039080c0909290c08091d83550a030483410a0601b0c120850381012c206a81930090ea5d404070207c56a0719818360950128408030d2898660909035404070215412a023581012125
  | 5, 1, 4 => 0x3b20060962281c08934904940e0601a9c3aa0702018125e5038100c27092808083001ae940e0c0300c34a07018241a31502024240d04281c080a2582540e2c158241aa0702018523f50202c600304a81836090e82140e040300d8ea02088c020095
  | 5, 1, 5 => 0x381806170ea81c0806390c940407021c412abc0881806095038100ccc04a81c080632025482040300d8ea020c0c00609501284080909281c0c03048e140ecb0300012a0702000c4095022c4061a3aa8100c035c821578060182594ac90300c12085
  | 5, 1, 6 => 0x38300c0909289866060189d40e110304034a071112c124a50328c12120428080e110f80d404070207c20a070200c1409502018720904281c84090903540c6a1482410a07158241a1d50201806c104281c30062586940e04030a84aa02020c056095
  | 5, 1, 7 => 0x3810125e06a81ca6096787540e060802490a045882424755038100c1a19281c08032c83540404180a812a040307c240850101052090428100c4004a0140e0414824eaa07018241a57503810dc1a16aa1808063f09540e04031c99ca046692c12085
  | 5, 1, 8 => 0x38100c1033a81c08060d339408064180c10a6b0200c1254502019301a4ba81cda182586940e061e80d58a075a824241d5430100c7e33a8080e1f0a00d40e04148241aa0449a48060850101060030ba8100c031382140e2a048343aabc0302424d05
  | 5, 1, 9 => 0x3811a84b0d281c0c360487540e04032e824a07080241a1d50381052092a2a1808063f1c940e04380241aa0418080125450201812d3042808223001825404041804012a63023489609503810d00906a81c083d1583550c7e048343aa02688b006095
  | 5, 1, 10 => 0x38112a0923281c9a35018254040401825aeabf0300c12085130380c0304a81c7c060182540ebc0306c12a070880c4a0d503810202506a8100cd60484940e0403040e4a0c0300c1208503811aa0916a81c08b5048b540e73018241aa06018256c085
  | 5, 1, 11 => 0x3938120d0ea8440c100482140e7d018241aa0702018201a513044060906a80808302702544c330302464a02038103e0350c018960904280808302a825564000483410a07020a8e40d503860061a06a8080e04418a5404d1018243aaa10200c12545
  | 5, 1, 12 => 0x3810541a06a8100c0919021404a10180012a070302424ac50380cf00906a81c08036c03540e043692c4aa0c018241a0850001c260304a01c08530d33d40e060182490a040300d74085021b8122d04281806590e82140e04030494ea021800c4a1d5
  | 5, 1, 13 => 0x3001806090429b4304b04821404070202536a0703084121d501011a23d01a81cc0090903540e420300012a04031681280542011620304a81c08b50d04940e18048481aa0724818061a5038100c17092ac80cd90482140e6a148252ca06148243a085
  | 5, 1, 14 => 0x2350960904281c8406048c940e4d02025b4a070200d140d502018160304a81c08061516140e51018241aa070880c340d503810201a06a81c06090687540e04049b094a04030259c085038100c550d2a18087e0d03540e043692ccea070201802035
  | 5, 1, 15 => 0x201812b74e281806095602140e04030a972a020234896095038100cdd04a81c0c090914940e0425825b8a0203aa800095020ac12083aa8100c2a04821408030483500a07018241a485038100cdb09281c0803128354080601a9c10a07021b496725
  | 5, 2, 0 => 0x38100c2a60a81c22090903540e6d2582512a04158241a08503810066706a8100c400482140e060182512a0703024f61d50c00c120d04281c42090687540e044900dbea021800c341d502018061704281c08060816140e85030d812a076f01806095
  | 5, 2, 1 => 0x38100c0a04a81dc4060182540e0670825c0a000381012194038100c8c12a81c6a1101825408060f80010a4302019300950381800091928100c100482140e06128483aa26198a8120d5430100c7e5ca81c8a06048c940e9a000241aa070980c12965
  | 5, 2, 2 => 0x3a149c0906a8086009090754046b0880c12a023581020095038100c5009281c080304a7d4082a0483410a84038105609522818124404280808d104849408061486810a04298259e08571818060904290c08b5048ed474060002410a260100096095
  | 5, 2, 3 => 0x380c120d44a81dcc060182540e040300dcaa070201806e450300c125204281006170682140e2c030254aa021828c0609501010608c04a81016030495140407020257ca045a8242408503050060904281c08061509d40e040308434a490300c12085
  | 5, 2, 4 => 0x300c4a1d04281c3e030687540e040300dcea07021b4140950880c120d04281020090682140e0403230e4a56359a806095020183e2b042808c2030487540e4b049283aa040316424085020183c094e28080e1114825404041809424a040315412085
  | 5, 2, 5 => 0x38100c8c0d281c08060d1ed492030483410a070306c121d5038300c030ba81dd40304b1140e047487c06a07030254a1d501284220304a80942040802540e4f0302424a07212d412125740100c091da9580e6a1482540407160ac12a020218406255
  | 5, 2, 6 => 0x38100c2012a8080861019c940c033c06810a02038ac121d503b240c0304a8109c09068214086d2582410a0706018200950381806eb04a81c0c2004875408063882410a070201800a75038116a092f281c08063300d40e04048481aa040300ca0085
  | 5, 2, 7 => 0x307c280304281c080615a9d404041808012a070d0481a1d503810065806a8100c21048214600304874a8a070880c1296501988121d042818060976821404041806824a046880c1254520810121206a81c0c0304bb1404a10215412a070305428035
  | 5, 2, 8 => 0x3a140c033e28cc0c090913140c780484810a04018241a085038440c035d281c0806082e940c820182410a041800c4a545020190209042898040415825404043080c34a070212c344a516018121204281c08060d9c940407020a412a0702018349b5
  | 5, 2, 9 => 0x100c121d77a81c080646161408060f1f812a02508100609503bb80c0909281c08060f02540407021c012aaf021f8120d50381812c20ea8100c7e04a7140e0401ae41aa076480c120d5038100c0313a8080e041e8ad40e040309570a07030ac12ac5
  | 5, 2, 10 => 0x201918090428100c093d82140e42018241aa04032282408502019e40304280808610484940e0403025e2a070201856f055e018060940281d460909035404041802570a07020e4120d5039a812124b281812120e82140e040306c34a070200d820d5
  | 5, 2, 11 => 0x21b43e4b0428100c1f0182150c040307812a0702028124a5039740c0353a9240c9804a5d408061284810a070207c240d503818260304a8100c831482140ef30202424a8f0300c12085018681a1d04281c18060182550c0404adc1aa0702018401a5
  | 5, 2, 12 => 0x3818280353abd80c0304b1540ebc0300ce4a041800c345450200cc41a04281c44060186940e044180c1aa075a80c121d5038b00c6404a80808f50484940e4d0225412a070881806175038100c100ba81c0c0304bd14087e0483538a070200c4e0d5
  | 5, 2, 13 => 0x201806c740280008060f02500e040300d74a04031c82408502018129b042a8c06090682140e06049783aa07018241ab653500c12960428080e3e018254081f01820eaa09090343a085038f80c6404a8100c7e04bdd40e040306970a0702025a60d5
  | 5, 2, 14 => 0x218100c1a1da80808f90182540e0403094bca075f80c120d50207c060d04281c0c640487540e040300df0a06000253c085130cc0c1b04abcc08030482140e9351a4806a020234456095038100c0919280808030483d4084b0492810a070600c120d5
  | 5, 2, 15 => 0x3b9a8520904281dfa060182540e850302584aaa03000120850201836090428100c7a090214080604a9410a330300c4e4c5038100c2912a81060090915140efc0300c12a043102424085038100c097daaf0060906b4140e220302424a070300c12fa5
  | 5, 3, 0 => 0x3818060980a81c08068002540e0401ae81aa02020c052095038100c0353a81cee6a1082540403048dc3aa07030404a1d5020184009042810c2030495140e04033fc12a02020c0125e503810dc5304a95866610182540806019f1fca0708840120d5
  | 5, 3, 1 => 0x1011a21004a8440c030493140e040300c2ea020200c4a37502358060906a808083034025408060187812a0203a6800095038a4120d0ea81c0c2904b1150a060484810a02020ac1208503810123206a81806270e82140e0415824eaa07021b496a75
  | 5, 3, 2 => 0x381012ce06a8880c030482149a040484810a065180cf8085010c020090ea811300906a5d40e60018241aa02020c0e0095039140c72092808080b0182540e22048481aa07022d4061a5039080c1a09281c840604911404116880c12a070202424465
  | 5, 3, 3 => 0x381056092a281806098182141c060182498a070201812da50201812be04281c08060d89d40e0403068bca02088c00625501010601012aaec0c03048214080604ae010a07021b412195039740c0304a810341206821404610180012a070201813025
  | 5, 3, 4 => 0x24818065904281c086d0d1b140e040185c1aa070208096095011f4600304a81c060906ab150c063f0683aa07070180609503818360004a8100c096102140e045a82424a0702019143b503810540906a81cee6a049ed40e0401a9c1aa04100241a085
  | 5, 3, 5 => 0x200c124604281c084004835408061ec1410a0703040341d543010fc0906a80a080401825404070f80c3aa070302424575
  | 6, 0, 0 => 0x4301c086d2582580c3d5180c120868301c086d2582580e04018241a4c64301c08060182584c02020c0060960001c2203048354000702040120d5022c40c0909021804070200c961a67b01c0c030487580407021b812126038100c301502580007020183e2b5021b40c4b0482180853018241a086
  | 6, 0, 1 => 0x38100c0304c2d804070200e140960326006090e821a12070201806096130ccda060182580e040302424c5603c2008060182580e06019f8341d6038100c090915180833018241a0861301c060906875a0c0702138120d6038100c030d1b180f075f8180609603810062b0483580007020186c095
  | 6, 0, 2 => 0x3181c0c030487580e11030c006096038100c300802580806018241075603b4458060182580e04369fc06096130cc0c030483580e040343c1212603811260604af980e0403138130e6868100c030482180e04019f8120d6011ac08060182580e0403000122d603812180601825942040300c12086
  | 6, 0, 3 => 0x592f00c0304821800021800c121d503c4408060182580e0601824761d6038100c031486980ebc020181212620a1808060182580e042980c12cf603810da090903580e7402018060960101c08060497984c04030a8120868801c08060182580e04030d8130e63181ca20601825800020234406095
  | 6, 0, 4 => 0x38116a0304849804070200c12c46038100ce101825808061e80cf80860101c084b0484980e048a1b4960960001c08063882540e2c0300c12df603810da9201825a0c0727818060960101c0806148258086d0300c1208603b4830060182580e04018a8120d603c4c080601825808068900c12086
  | 6, 0, 5 => 0x80830018954ee040300c340860101c0806340258000702138120d52081c080304835808060182411186038100d170182580806018241a0860001c086d2582550c070300c341d60201a2c030482180e040c00c120d60101c22930182580e040300e2a0960101c0893080258c6070201806256
  | 6, 0, 6 => 0x381006100483580e0403024245e6012840806018258040703040121d603b440c03048758089303024240860201806590425d80e040300c12d7603a4c58061582590c04019f8120d64301c08030483580e040300cb2096000100c032c82140407020c0061a6038f80c0304b7da0c070201902096
  | 6, 0, 7 => 0x38100ccd0182580e2c0300c12086038100c038e0258091b0300c120861301c0803390358c602020c006096038100c36018258080604adc24086038100c302a8258080601824105468d01c08030483580004030a4120850381a32030487580e040314c000963181c08060199d886040302424086
  | 6, 0, 8 => 0x38100c030d129808068780c12086038cc0c030493180e04031f8122d60001c9e06018254040708818062560101c0806080958080304834107560101cee11018258000702018420950101cee0408025a3a040300c120860381806096f87580e043700c120d6038100c302702584c020201854096
  | 6, 0, 9 => 0x1301c0c7e0002580e04018241b22603812280304835800071601812125021b406090682180f210300c121d6038100d201502580e0651a4806096038100c038f82590c0703024241d60001c0c1f0a00d60c0703024241d6038100c030d2799280702018fc0968f01c08061582580e450201834126
  | 6, 0, 10 => 0x3810126c09035804040192c1208603810060906a5d809230300c120862b01cee6a018258780702018121264301d1e060182580ea10300c000960101c083004849800070200c120d54301c0ca30182580c0304874104c60001c08064082544c0702018121263b8100c090902180e93030ac121d6
  | 6, 0, 11 => 0x201930030d021a0c07020183e03603818064b0d075a34070328c060961301c0c2a000258080601824d808603818060978075804073e818060961301c08030d03580eb236818000961300822060182584c020201820096022c40c03049d580e4f0300c130e603c90080601869928070201854096
  | 6, 0, 12 => 0x101c58060182580e0429800120d603810060906c3980e06018243a486010100c0304b1580407021840609603810064e0483580eb203000120d6038100c3d15025a3407478180609603aa808060186980c033f0243a08603811a2061e80d80e06018243a0864301c08060f80d80e040880c120d6
  | 6, 0, 13 => 0x38100c030d0ed808063e02424086038100c031282180e040314cfc0960001c0c09090754080604848109c6038100c3d01b7d80e0601c28121d6038d4660601825800410200c120d5038100c090912990c046a018fc0960200c120d041518c60702018061a60149408300182580e040300c12966
  | 6, 0, 14 => 0x12f008060182580e77359a80609603810dc06048b580e0449818c809603810060906b3d8000702019180950001c0806049ed4000702019141251301c0c0304b8180806018a412086430100c3d3f02580e040306c124c603811a8060802580f140328c060960000808300186940e044981852096
  | 6, 0, 15 => 0x1c08061284963c0708818060968f01c08060802580e0449818d0096020180609044a180e04498187a2b6038100c2101825a4e070300c121d603810064b0495180e04030f4200960381190060182580e0401c7c120d60001c0806418a540007018681a1d52b01c08061502580e040300c13266
  | 6, 1, 0 => 0x1806780482140e0403084129660001c086d0f92d44c040300c120860201930090902180007020183e035000b00c030482140eb20200c120d6038100c7e0d04984c0702024240d60381252060182590c06018243a0868301806090e82197804018241a08603c4c08060f80d804041800c121d6
  | 6, 1, 1 => 0x381860030d07580e03048343a086039dc0806148258c607020181212603810d409090358009402018fc095038100c0304cad80e6d0c01896096038100c03950258040728818060967401c0806018258040708818061a60101c080608069800330300c124c50101c0c030487580e046901896096
  | 6, 1, 2 => 0x3c94083d0183580e351980c120d61301c080601b0580e04048481a4a60101c0c0304921804073b8100609603810060906a5980e040300ce40860000808300484940e04034b806096038100c09090ed8080601cb4120862b01c2206018258ac070201820096038300c0304951a58070201806096
  | 6, 1, 3 => 0x201806094f02180006018243a0850101c081f0182580e046a0189609603c8408060186980f320201806096228100c09090218080601824940869881c0c030487590c070201834126038100c0304cc1a3c07024bc0609603810a67e0483580007048481a1d5038187a030494980e03850241a1d6
  | 6, 1, 4 => 0x38100c033e439a3c07020189c0960000808610182540c0304874109760381806090ea2584c0703000960960001c084b0492940e04018241b2660393c0806018258000702018e412503ac40c03048758000702018129b50001d46030483540806018241133602018000909021800073500c12965
  | 6, 1, 5 => 0x100c0312821400070207c060d503810dc060d04980e6d0c01806096038100c7a018218040726844060960001c0c0004a7940e0436b4896096039dcda6a0182584c020201806096038100c03049ed8000779810060950101c22060484980e04688181212603810600304951804070201806676
  | 6, 1, 6 => 0x38600c030483580c03258243a0860101c06090687580e040300c4a126038100d3501825808030483410d06038100c0304cd18c607021fc060968301d0a060484980e04368185609602018067e0d02184c04018241a0860381860090907580e03048343ac469381c0806019c980e040346412126
  | 6, 1, 7 => 0x101c0806019c9800070201812a55039dc08290483580e04030ac120d6038100d2f2702580ebc0300c124c6038100d200182580e04018241b2b60381860a30182580e040302424df603810dc030492984c070201806276550100c030482180e4d0200c12466038100d360484980e044881852096
  | 6, 1, 8 => 0x1301c8a060182580e040300c133760001d54060002540e046a0180609603c84080604849804070200c4a0d6038f926060182580e063080c121d60101c0800258258000702018360951301c66060484980e0404848760d6318100c03048218086a018241a0860101c0891018258000702018f4125
  | 6, 1, 9 => 0x5901806090e82180e0436818540969381c0806018698080601826760860101060030484980007020184009503ce808061482580407022680609603810073904835a7007020181212643011a406018258860702018123b683011a4060182580e850300c1208613011620601825800073b9a852095
  | 6, 1, 10 => 0x3811a4030483580e049e024240d60001d0a0604849400040300ce408502018fc09090218040702018f4036000080e041582540e040302424086038100c2a0483580e040312c341260101e74040182580e03048481a1d6430100c030d02180e77021840609603810da3d2582580003048343a085
  | 6, 1, 11 => 0x2b01c08060182580f400201806096038100c0304cfd80e04018681a086010440c030482180404030401208643010da063f02580e040192c124a602018073c0482180e6d0c00c120d603811aa060484980e049f01806096038116a060484980e040300ce41269e81c08060182584c020200c120d6
  | 6, 1, 12 => 0x106003049514080601825be0860001006620482140007110180609503844da060182580e043681820096832140c0304821800072681012125430100c7e0483580f2502024240d60201806780482195e070300c121d6030c006090e82180e931600c120d6038100d0a04849a0c070201812c26
  | 6, 1, 13 => 0x38100c0304a9580e04a18180609603811a80304835a4e0702018121260001c080604ae1528070200c120d603ac86603048358080601d08120860101d0a060182580004031e806085a081c08060182580e110300c120d6038100c100483580e048380c120d60001c081a0903540eb20201834126
  | 6, 1, 14 => 0x1011263001825a3c070200c120d60224c0c2b0482180e040306c060960381012120687580e040302424c4602018061a0425d80e040318406726908100c030482180407021f8960961301c060004835800070201812be50381162060186980e040300c2e546430100c0909021a0c040302424086
  | 6, 1, 15 => 0x3a4c06090687580e0401d18120d6038100c300d04980e04048481a086038440c030495180e0403040125460009866060484940e04a280c120d6a201c0806018258040726810060963181c08032582580f250201a1e036038183e0304875a70040300c120860101c08060484980ea102018aa096
  | 6, 2, 0 => 0x3b240c0304bc18040403464060960010c0806048ed400850300c12085a381c08060182584caf020180609602018064b0d02184c07020181232603818121216875804070200c340d60001c080604b094086e030242408601011a206018258080601825e0086430100d0f3f02580e040308006096
  | 6, 2, 1 => 0x1301c0806158258080601c2812086a481c08060182580e061e824241d6038100c61018698000716018560950001c08030491940e04368189c09603818067c0487580e0485024240d60381806090ea71a4e2619818060962b01c080304835804070200c56096025200c0304821804061800c121d6
  | 6, 2, 2 => 0x4301c0c7e0487584c0219818060960380c120d0eb8180e060182588e060201812120425d84c070201812ce6010100c300189580e04a5818060960013408030482140477020c006096038e808030483580e0403138120d69281006090682180e04035281212603811620604849800040302424085
  | 6, 2, 3 => 0x101c087f018258094f0300c1208603810060922035a9c0702018060960381806094387580f4d0300c121d60101c080601961808064c0001208600010061a06821564040300c34086039dc060906875a0c6b02018060968301c0c030495d804070880c960960101c08102582580f4c0201806096
  | 6, 2, 4 => 0x381806090ebbda4e070201806b96038600c03049298080625824240860101c08090903580e04030f43e03603d4c08030483580ea1020180609603812a4060182580e040300c12a96038100c0304d4580e0401868240d60381930030487580eb20300c12c56938100c030482180f500201806096
  | 6, 2, 5 => 0x1c0c2b04875404071a810060960101c0892018258ac0702019180961301c08061502580e0403000123b603c8564060002580e040300c34b764301c080614825804040300c120868301c08061482580e6b0200c120d603811263d018358860702018061a60200c120d0e821808060182588086
  | 6, 2, 6 => 0x38100c0304c61800070300c12575038100c0304b0980e04030f4067c68301c080634025808060182410fe68481c08061482580f5402018060960001c08b50182540e043681806096038100c610484980007210181212503ac978060182595e0702018061a60201860030d021800072681072095
  | 6, 2, 7 => 0x1301c08060802580e3d5180c120d60101c086e0182580404a68c006096030f406090e82184c040300c128760001c08060196540f5602018060960388808060182580004048481a085590100c090902180803850241a086a481c08030483580eb20300012086aa81c08060182584c8602018fc096
  | 6, 2, 8 => 0x38100c030495180e047a818121260001c08061482540e04ac8180609620810da060182580e93030f546036038100c0304d6180e03048350e1d60201806090455d800071a80c123450201806090902180007030a8121d53181c30060182580407088c0060960101c0830080258000702018125e5
  | 6, 2, 9 => 0x1301c082a04835a4e075901800096010100c300186980404018241a086039b40c030d07580f3a020187a03603d6808030483580f1d02018060965781c080604849808061802424086038100c1a090b580f0d0200c120d60001c08063202540e0403024882d6130cc0c610182580ea10200c120d6
  | 6, 2, 10 => 0x2018c20304821804041800c000960101d64060002580e06018243a4c69381c0c030002580e77020181212603c50e606018258000703040121d50001c08063802540e043680c120d603818061a0687580007021b4126c5038100c030d2718000702018d00950001c08061e8ad40086031f8121d5
  | 6, 2, 11 => 0x1c080608095578063500c120861301c08062702580e040300c3487613010060906a1d80e04a6818061a6038100c1f0484980e040356c1212602018fc000482180e770200c340d65101c08060182580e046881856096039080c030484990c0702018fc1a60101c080325825a0c0703138121d6
  | 6, 2, 12 => 0x3811d40601825804070300c12b662181c0809090358c68602018fc096038100c2b04b7d80e040300c4e0960101c080304b3d80803048481a086038100c9a0186980e04ae0180609603811260909035808b1018241a086000080803048dd40e047c81806096038100c980186990c071601806096
  | 6, 2, 13 => 0x38100c090927180f210c01806096218100c0304821800b20300012085038100c03049798000702018547250381236030483580e04018241ac560101c18060182580f213b9a80609603818fe030487580e04018241a546010100c3004849aba070201856096039b40c090907580007020a4120d5
  | 6, 2, 14 => 0x3818d40304a5980002088c0060950000808300802555e040300c1208603812be061502580e048780c120d60381a1e820182580e040300ebc0960381812120687580e6d0328c06096038100c0304a0180e040320c06096038100c7c0484980e040300cfc2563181c2206018258c6070201820096
  | 6, 2, 15 => 0x3c5058060182580ebc0200c120d6038100d610182580e06018246e1d6039dcd4030482180e04b0018060960381126068780d80e4502018061a6038100c4b049298000703138121d50381122060484980ed45d81806096038d40c030487580e064900c121d60381946030483580e040319006096
  | 6, 3, 0 => 0x3b8100c0304821808930182410756038100c2b0482180e040326012126038100c090921d80f620201806096038129a060484990c0728818060960201806097002180e180300c120864301c0c030487580e7702024240d6038100c301482580e42020181212603810da060f80d80e04030a412966
  | 6, 3, 1 => 0x4301c080601895800070c0181212503810061a06a1d800073b9a8121258d01c0c0304875882040300c12806b281c08060182584c071981854096020180609045918000702018541a5038100ca40182580f630201806096038100c033913184c07021b4960960381812120eb15804070200c12966
  | 6, 3, 2 => 0x201806091a02180c03048741075602019304b04821a70070201854096038100c303802590d2502018fc0960001cc00604849408060f80c1208603ce808060484980e045a824243b6038100c7e25869800071f01806095038101212068d180e033f0241a1d60101c22060802580e040300c13666
  | 6, 3, 3 => 0x38100c2a0482180f140300c121d63681806090e82180e77031a852096011dcd6040182580e04b380c120d6420100c030495180f2502018200960021808063f06940e063080c0009602018121216821804070201806ba6038100c039e3c180e040300c20256038100c033f1c980893018241a086
  | 6, 3, 4 => 0x38100c03151c980e04035a812126038100c4b048ed80e040300c133360001c08060806940407018243ac460201806090427190c0702018066760381007690483580e067080c121d6038100629048358ee04018241075603810da4b0492980002038103e035038100d680182580e040300c124a6
  | 6, 3, 5 => 0x8301c060906875804073b810520960101c08061582580e04b080c120d67b01c080601825808061e824240860101c30060182580e35018241a1d603c94080601bc180486020c0060965901806000482180506020c006096038100c030d131804073b9a8060960300c120d0e821800073692c121d5
  | 6, 3, 6 => 0x1c08069a80d50c070201806726025340c0304821800040300c128051301c0803048358ee04018241a08602018004b04821800070300c124851301c080640825800071600c120d502018060982821908070224c0609603810121206a1d804041800c20096022440c030482190c07018241a1d6
  | 6, 3, 7 => 0x3c1008060182580e04031fc061a60393408060484980e04368183412602019340304821a4e070201854096038100c09090c980c03048758a086038440c030482180e040304012086038100c038537d94407020183e0360381806090ec39804070207c064b60001c08912582540e04018241ad06
  | 6, 3, 8 => 0x38b00c300182580e040300c962569d0100c030482180e0403068240d63181c086d2582580e7702019060360200c120d1a021808061800c12546038100c0315069800180300c120853181c080601825a0c07428189c0960201806620482180806b580c120864201c0c0304875800773500c12085
  | 6, 3, 9 => 0x4301c08063d00d84c0703024241d64201cee040182580e4502024240d60381006090692997806018243a0860009866061502540e3502018061a693a1808063f02580e0403024244c600008083001825400070326800095038100c0304db18000708818121250101c08061502580004030ac12085
  | 6, 3, 10 => 0x121808063f02580404088c0060960101d262c0182584c070201918096228100c030482190c040300cfc1a60101c08060185d808033e0241a0860201812122202180e490300c120860381000090903580e04018241a9e60001c0609068754080601824116d6038100c030d0dd808330302424086
  | 6, 3, 11 => 0x1301c08060f80d80406018243ac5603810067e0d03580e04031fc1212603812be060182580004030a8120850101c2206018258040702018200960101c090701825800070200c4a0d503c9008030483580e040300c12a76038100c030806980f6e0201806096038100c1f0a80da7007020189c096
  | 6, 3, 12 => 0x130cc0c0304931808063f12c1208603aa80803048358080601868107560381860030487580898018241a08603888da060182580e06018243a966038100c200495180007428189c0950380c96090687580e040300c12a66038100c3d1482580e0437018061a6038100c4e0482180803048350e086
  | 6, 3, 13 => 0x38100c920484980f25021b4960963181c08030483580e040300c13706038100c9804a7180e3e02018060964201c06090687580e040300c2e096038100c03259c980e0483818e0096038100c039b025800070200cc40952b1ac08060182580e04018241b6f6038100c030491990c074281806096
  | 6, 3, 14 => 0x12c808300182590c0702018121260101d26030487580e0401824760d603810060906db180e04030c0062568d01d0a060182580e0403024243760001c0c0304a2540e03048359e1d68f01c080634025882070201812126ae81c08060182589a040300c12086021b40c030d02180e350201812126
  | 6, 3, 15 => 0x2018062b0482180eb2018241a1d64201c080304a1d8080601824104c603c84086d25825800110300c12085000100c10048214ac0702018520960110422060182580e350200c340d6038100c030d25d80f2102018060964301c9a040182580806018681a08603b200c030487580007021b4961a5
  | 6, 4, 0 => 0x3dc808060182580e04328180609613008086101825ae20702018060960001c08033903540e043f024240d60200c00090682190c0403464060961301c08063904980e0403184540961301806090e821a0c0403138120868d01c08060484980407024bc060960001c0c1f0187550c070200c340d6
  | 6, 4, 1 => 0x381812121d87580e040300c12486038116a0601825a3404034640609603812900601825804070880c120d60101c08100483580e74020181212603811a2030483580e043692c120860393408061c82580e0401cf0120d60101c08062702580e77030a4121d6020181212041d580f6e0200c120d6
  | 6, 4, 2 => 0x3811260615025a0c074280c120d602018fe030482184c8619818060960381228060484980e6d0300c1231603c449a04018258086d03024240860101c0c031287580e30018241a1d6039ac0c6a01825804073b80c121d60380c120d0ea59800490300c12085038123203048359080702018061a6
  | 6, 4, 3 => 0x3812e8060182580007021e8060d5218100c0304a7180e930300c12ac6038d408090903580806048481a086038100c30019c984c020224c06096039ac08061482580806018a8120860001c08060484940e770201856096038100c0304dcd892060182410976038100c030d33d95e0702018fc096
  | 6, 4, 4 => 0x1301c66030483590c0702024240d61a8100c0304821808064900c12086038100c9800025a0c0702024240d61301c08060d8258080601b64120860101cee0401895804070224c7a0361301c08060d049808180300c1208603a140c0304c39ae24102018060968f01cfa0601825978040300c34086
  | 6, 4, 5 => 0x8f01c580601825a70070201902096038100c530492984c020300c121d6430100c030482180e0403024762d603811262b0483580e04bb0180609603b480c030487590c0449818fc09603dd4080304835a4e07020180609603c84080304835800040313812085010100c0304931882040300c12086
  | 6, 4, 6 => 0x101c086d2582580e04bb80c120d60381006097803580e7702018540960201806100482180e046a24c0609600104080604849404070201806096038100d1c0484990c070201806b96038100c031393180e06018683a0860381126060802580e043680c961a6038100c0909439a70070200c120d6
  | 6, 4, 7 => 0x381806091687580e044981806f06021b80c0304821800074280c120d50200cfc090682184c0202018062560381006090682180e040300c3496613008ee040182584c040300ce408603810064b0d0359080702018121260381a32a30182580e0437024240d68d0100c030482180e04030c0f4036
  | 6, 4, 8 => 0x1c08090903540e04018681acf6431dc08063f025978040302424086038100c7e04a7180ed40300c121d60381806000493180e04035e0060964201c08030d035800840200c1287503c1c0c03048758000703068241d55781c0806080258ac070218406096038100c0304bf980e040307c06a76
  | 6, 4, 9 => 0x3810da061482580e040300c1289603ac808030d03580e77023500609603a140c3001825800043692c120850201807150482180e770201820096000100c030482163c070300c121d60110408060182580f25020183e036038122892018258040750810060969881c080601825809140300c12086
  | 6, 4, 10 => 0x101c0c030d07580e040300ef40964301006090682180806019641208603819460304bc1a0c04018241a086038100c0304de580803048dc1a086130100c030d021a4e070200c120d60381812120e82180e04a780c120d60001d920601825408060182410ca61a810060906821808060182410976
  | 6, 4, 11 => 0x3a4c58061e80d80e069780c121d6130080806019c980e04be0180609602018064e0482180e7702018521a6038100c300484980e0403024249660381096090903580e065180c120860381126060f8ad808110300c12086002bc08063f02540e04030a4120d603812f6062702580f3a0201856096
  | 6, 4, 12 => 0x98660304835404073b810061a603818a6030487580007031a8520954301d6406000258000235810060954201c08090903580e0403068243b6038880c030492980e04030247644603c9408061e84990c04031f8129c60001c080601b05408060192c120862b01c0c0304875804070200c120d6
  | 6, 4, 13 => 0x1c840601825404070224c1212603df408060182580e04838187a036039ccda0601825908040300c120860001c0ca30484940e350300c00096038100c1f0182180e04048481acf6020199a03048218000702018720950381060030d03580411030c006096010100c300802580404838c006096
  | 6, 4, 14 => 0x39dc08062702580e06048483ac460001c08060f84940e0601868241d60101126d10182580eb202024240d6000080e041482563c02020c006096038183e140182580006018683a08501010603d01825892040300c1208600218080604add60c070201812d362b01c08060189580806018259e086
  | 6, 4, 15 => 0x39b430060186980e0401824240d60200c120d0425d808032582410756130080806018699d0070201812126038116203048358040703024241d60201812120434180e0469018061a6039dc0c6a0484980004018241a085590100c030482180ebc031a806096038f406090687584c040302424086
  | 6, 5, 0 => 0x21b4064b04821808063502424086038100c0304e0580e040300c13806000100c7e04a7140e0436a4c9609603dfc080601825800070224d240350101c0ca301825804070201918096039ac0c030487580e04bf018060960001c08060189d40e93030f4061d603812f6060182580e0449818e2096
  | 6, 5, 1 => 0x394c06090687595e07021b4960960381162030495180407020183e0365781c08060182580806018252c086038100c030d0b580803258241a08603810060906e098000250810060950001c08064180d40407020184a12603810600909035804073b8101212631811a406018258ac02020c006096
  | 6, 5, 2 => 0x3e0c08060182580e044980c127560001946030482140e7702018e20960200c120d6782180e6d16018060969381c66060182590804018241a0860101c0803049b180e3501800120d62b01c0806019c980006048483a085928100c3d0182180e046a018061a60001c080604b4d40e6d0312c121d6
  | 6, 5, 3 => 0x3a840c030487580e040306824086131ac08060182580e06018243b51603810fc000483580e044881896096038100c03c206980e6d0c01812126039dc086d2582580e040320c520961300808060484980e0403024247b601011260304821800070601806095038b00c030483580e046901812126
  | 6, 5, 4 => 0x1301c0c2a04875800bc0300c12d050101806090e8218ee063500c12086038130a060182580e06018243a756038100c982582580e043687c96096000116203049d5404070200c520960300c121d6202180e04030a8124c603a4c580604849800040307c0608503a6408060484996404018241a086
  | 6, 5, 5 => 0x4a01c080604849800070c01896095039b40c0304875908070200c12cf64301cee6a0182580e0483818121268f01d0a060182580e04031fcfc0961301c0806148258ee04030a4120862181c0803048358000759000120d52b01c08060186980e0403024242d603b2408060182580e04c301806096
  | 6, 5, 6 => 0x1301c0c000484980e7702018420964301c080615825804770200c12086038e808060186980806019f8129c6038100c0304a7180e770200c127560201812121d82184c072281812126038100c0304e1d80e51368180609603811a8060484990c070c018060960381006095b83580e040314c061a6
  | 6, 5, 7 => 0x3ac80c300002580e85034bc060960001c086e048b540e04018241ae0603810da060189580e044980c1254603e28080601825b12070200c120d68f01c0806048498000708818200950381310030483580e06018241a1d6020183e0325821804040300c4a0865781c08030483580830018241a086
  | 6, 5, 8 => 0x3e3008060182580007030a4121d50201a780909021800070201812325038100d8b0484980e04a6818060960101c08060d049804a1020c0060960300c12120e82180e040300c4a0d6039dc08030483580e4202018060960001c080601ae963c04688180609603a4c0c090907596206018243a086
  | 6, 5, 9 => 0x3ce808063882580e040300c138e60101c08061002580e043681806676038100c03c682580e040f80c120d6000100cd60182550c0702018540962b01c08060484980f140c018060968301c0806150258da180300c12086038100d2f0484990c04031fcfc0960381806090e95180e6b02018061a6
  | 6, 5, 10 => 0x1c080604b39482070201880096038100c031295180e770200c1254603810121216835a4a0403024240860381126060f80d800040326012975038cc0c61018259262c0300c1208601010da30018258000736860960950381a1e030487580e4203024243b6038100c530484980e048a01856096
  | 6, 5, 11 => 0x3810067c04835928040300c12086590cc0c030482180e040300c136d603810060906a71809070300c12086038100c09092958000403068240854341808063f02580e7703024241d603af00c030487580806018245a08603810da062586980e042980c340d61301c0806151c980e6d018241a1d6
  | 6, 5, 12 => 0x4301c22060182590c07020182009613018060004821a0c070201820096c781c08060182580407550100609603d4c08060484980e041e824240d60101c064b0487580ebf030c006096039dc08064602580e7702018127b65781c08060f80d80eb201800120d603810da06019c9808d40300c12086
  | 6, 5, 13 => 0x1c080601a9d44c040300c12546038100c0304b7190c07021f8120d603e4408060182580e6b02018121260381126061e8498ac2619818060968f0100c030482180e044880c120d603813200601825a348602018fc0960201812120e82180e040300ce40d60001c08d42582540e770201906296
  | 6, 5, 14 => 0x3830080601825804070200c96256c981c08060182580e04018241a876039dc08060f80d8ac070201806586038129a030483580ec9030f4060960001c08061502540e040012c120d69381e36060182580404690180609603a84080601869804041800c12546038100c0304bdd80f920201806096
  | 6, 5, 15 => 0x3810060906e3980e040300c12326039b40c0304a2580e0436818f40360001c08060185d40e0401e34120d60001c0c0304ab144c0702018541a60380c120d0eb1580e06018258ac46010100c030d02180e040300c3475603ba80c0304875804070201812b860381130030483592606018243a086
  | 6, 6, 0 => 0x13008080325825804940201806096038187aa304849808062980c12086038100c7a0183580007020ac120d5038100c0909655b28070201806096038100c0325a9d80007020188009503ce80803048358008602018fc0952b0100c0304821808069780c1208603810a60909035800070c00c120d5
  | 6, 6, 1 => 0x39dc080604a6d90c07020189c096039dcd40304a598ee06018243a0860391408030483584c020300c0009603811260604a9580e0404848880d6038100d1708025808064c00c129760300c121d7002180e040300c124c60381066090903580007020183e0050001c080608025474040300c12086
  | 6, 6, 2 => 0xa98100c030482180e040302424756038100c3015825886070201834126020f4060906821a0c07020186c096038d40c0304a5980e040319012df60001c74060002540e85368180609602018061a0902180e18030c0060960201806092202180ea102018121260101c600304875808b10300c34086
  | 6, 6, 3 => 0x1c92060182540407020c00625603811263d4900d80893030f406086038132c060182580f2102018520960001c082a0483540e850300c120d68d01c080627025800072281812445038100c030d151800410201880095010100c09090218000702018521a50101c080304b7d800070214c12cf5
  | 6, 6, 4 => 0x218087e0483540ebc02018061a60393408030483580e043680c340d60381ad0030487580e0601824941d6038100c0909035800070300c12525038100609cb83580e040302424c260101c08931582580e4d021b40609603810fc4b0483580e040300cb20860001c08b50484940e043681812126
  | 6, 6, 5 => 0x39dc08060d04980e04030a4120860300cf8090e8218000702018aa095
  | 7, 0, 0 => 0x1c086e0300c12d06038100c0327025c00070200cfc0906b0004c070201806726004680e040300c12c02038100c0304835c000702018061004b01cee04030f4060970101c086d0300c12e00430100c033f02580086038100c0304b0000e040300c12376000000e040313812a002081c080601825800071a8100c0304b0000e040324806096
  | 7, 0, 1 => 0x8301d64040300c12e001301c08060186980e040300c121206b8000e350200c120d60001c0806018252ec00020180609068218000003810da4b04a81c086d0300c121270101c080601824a8e0003812280601825800043681806090431580e7702018060974301c08060192c12e00020180609041d5a0c0702018064b04bc180e040300c130e7
  | 7, 0, 2 => 0xe06018683aa00038100c0304b3d90c0702018600304b81c08060182410d078301c08061800c12e26038100c0304821c0084038100c0304b00000410201806095039dcd6040300c12e00038100c0325825800070201806098734e04c0702018060970001c08060193812c004301c08030483590c07590100c0304b8020c070200c120d6
  | 7, 0, 3 => 0x1e4a04030f406c260101c080601825c000702018600304b0000e040300c129660001c0803258241ac000381806090e82180007021b4064b04b0000e04031a812126938980e040300c12e070224c0c0304835c0e0436a4c0c0304b80000070200c120d50001d64040300c12c001301c08060484980e04031a8060904380178040300c12086
  | 7, 0, 4 => 0x80e06018243ac0002018060904341800073b818d40304b0004c040300c120860001c0c030487588c07023500c033f025c0000038100c1f01a8000eb20200c120d6039dc0806018241ae02038100c6a01825c000203811260304b00000070328c060950001c0803048359ec073b810da0601825c008403810060906b000000703024241d5
  | 7, 0, 5 => 0x318080e040300c12e000381806090907584c0702018c20304b81c08061ea4806097000000c030487410a00038100c1f0192d80002038100c0312b0000e041800c120d603ac808061800c12e000101cee0401825800070201812121db00008063500c120860001cee04030a412c07020187a033f025c0e040300c120d1a38980e040300c12127
  | 7, 0, 6 => 0x1c0806018245ad06038100d2f01825c0e040300c121d0438980e0449818060970001e4a040302424c0003a4c580601825a3407020187a0304b8000e040300c340860001cda180300c12c0013008080601825a3d06038100c0304b8000e0469018060964301c08061e80c12e0702018060906a1dc0f250201806090438000e04034f012126
  | 7, 0, 7 => 0x1c080601e1012c0203c94080601825d0c07020cc0c0304b8023c0702018060960001c0806048483ac07020180609090edc0e040300c000906b8004c070300c000960381228061e80c12e073b8100c0314825c0007023500c0304b01c086d0300c00097002500e040300c12c0003ac8660601825800070241c0c0304b00000070201834125
  | 7, 0, 8 => 0x8060186810a00039dc0c030487580f250201806090938080e040300c120870001c0c0304875c0c00038e8080601825801250201806090430000e040314c060960101c0806018243ae002b01c080601825800070201a5e0304b01c08061e80c96097000080e040300c34c0003a4c0c030487584c073b8100c0304b8000e040302424086
  | 7, 0, 9 => 0x1c0853018241ac070224da20601825c0e04030c07a0304b81c0806018242408703810da180300c12e070241c0c3001825c0007358100c0304b0000e04498187a036000100c030487410c0702018067e04835c0002038100c090930000f5302018060960001c083d018241ac07590100c3d01825c000702018061a09301c086d0300cfc097
  | 7, 0, 10 => 0x980e04030a812c00010100c0304821800070201806093ab0000f0d020180609603d4d64040300c12e0003a8408060182580007020cc060906b01c08930300c12df7038100d0f019f812e86038100c0304835c0007030f5460304b4180e040300c120d70000008060484810a8603810da0601825e0c07021b40c0304b8000e043681896096
  | 7, 0, 11 => 0x1c080601824a8c000001c08061482540043038100c09093000080601824240861301c08060182498e07021b40c0325825c00070224c0c0909300008b10300c1208603c84ee040300c12e00039dc0806018698000702018060906b01c08930300c120870001c086d0300c12c02038100c0304849c0e048a1b40c0304ba180e048d81806097
  | 7, 0, 12 => 0x1c0c033f0243ac00038100c03049b18000203810064b04b01d64040300c120d703a8408061800c12e26038100c0315025c00073b8100c090930000ebc02018060960001c086d018241ac0759010da0601825c04070224c0c0304b81c0806018241acf70001c08068780c12c26038100c033f025c0e770201806090438000e040300c12c56
  | 7, 0, 13 => 0x3d4c08061e80c12e073b8100c0304849c000203810600304b0004c070201806096001dc08060182410c000001c580601825400860381806090eb0020c070300c121d60001c0806018a412c86038100c6a01825c0e044981806090938080e7702018060970001126060182410c07021b40c3001825c4c86038100c0304b89a0c070201806097
  | 7, 0, 14 => 0x1c0c03258243ac00038100c033f0698002603810060906b0980eb202018060970001e48040300c12c07928100c033f025c0e0436b480c0304b8000806019f0120860001c08060002424c00038100c0304a79800000381806090ea8000e4502018121260001c08060182494c634301c080601825c4c0702018064b04b81c08060180012087
  | 7, 0, 15 => 0x100c030002410c004301c08060186980e04030f4060906b8000007018241a1d50001d6406018243ac8603c94080601825c0e04368187a0304b8000002020c0060951301c08061800c12e00038100c03048ed80063038100c0304b0000e043500c120d60101c08060180012e073b811260601825c0007550100c0304b00008064c00c12086
  | 7, 1, 0 => 0xe04031e806a02038100c033f025c0e04199b40c0304b8000e040300c12df6004180e850300c12c86038100c0304821e0c070201806090438000e061800c121d60001c08068c80c12c000101c22060182580002038100c1004b0000e0468818060964301c0806018243ae00038100c039e025a7106038100c0304b8000e04031f812126
  | 7, 1, 1 => 0xe850300c12a0002018067e04821800070201806090430000e040300c961a60001c086e0302424c00038100c0304bc1a4e86038100c0304b81e4a040300c96097004e00e040300c12c000381126061582580f3a0224c0c0304b8000f210201806096038106606018241ae001301c66060182580086038100c090930020c070201812126
  | 7, 1, 2 => 0x41808060182410c009381c08060182580f21590100c0304b8000e04a781806096000000e04018681aa0003ac808060186980e040300c9609043800000726810060950001e4a04018241ac000001c0806048494040702018061004b8000e040300e1409603ce8ee040300c12e024301c080601825c0e040300c12084bb80a0c070201806097
  | 7, 1, 3 => 0x101c08110300c12e07021b40c0304835c00070201860030d30000e04018241a08603ac808060182410e000009866060182540e0449818062b04b8000407020180609603c9408061800c12e0003810060906875800070201806096232180e040300c121271301c08061e80c12f06038100c0304849c00070201896090930010c040300c12086
  | 7, 1, 4 => 0x4301c08930300c12e073b8100c033f025c000702018600909349c0eb202018060970001c08060182424c000201806090425d80007022c40c0304b00000040300c120850001c0c3d018243ac02038100c0325825c000003810121206a8000eb202018121260001c0803850241ac0702018600304875cac26038100c0304b81c08930300cfc097
  | 7, 1, 5 => 0x38100c3d8c80c12e00038100c0304add80043038100c0304b000000759018000950001c0803048481ac0702451260601825d0c073b8100c0304bc180e7702018060970000008030483410a00590100c03048218000702018fc0004b0080e04030c0060970001c08063080c12c0002018064b048218000203810060906b0080eb20201806097
  | 7, 1, 6 => 0x1c0806048485ac000381126030483580eb20224c0c0304b81c08061e80c12f070001c08060f80c12c07021b40c6a01825d5e0702018064b04b8980e040300c120d70001cee040300c12c2603810da0601825c00070201806097032180e040300c129c70381126060192c12e0702018600304849c00af038100c0304b00008061800c12086
  | 7, 1, 7 => 0x39dd64040300c12e00038100c002582580086038100c7e04b0000e0448818060960381126061800c12e00038100c3d048498000759018060004b01c08060f80c960970001c0c03048343ac00038100c033e025800070201806094e30000404030c0060960001cda06018243ac07021b40c0304929c0e7702018064b04b81c08061e80c12087
  | 7, 1, 8 => 0x39dc0806018252ce000001c080615825400079d0100c0304b0000e04018241a3468f0080e040300c12e000001c30060182540407020187a0304b80000073b9a8060953181c086d0300c12e00038100c9a01825800070300c121d62b0000e0403260060960001c0806018250ec00038129a060182590c0702018060004b8000e770200c120d6
  | 7, 1, 9 => 0x3c940806018241ae86038100c033f025c0f25021b40c0304b8080e0419818060978301c0806019f812e00038100c7e25825800070200c120d43b00000070201854095038100c3d0182424e00020187a03048218ac02038100c0304b8000e4502018060960001c08060484888c07020180609090b5c0007020cc0c0909301cee04030c006097
  | 7, 1, 10 => 0x1066060182410c001301c0c030487580106038100c4e04b0000e040300c560960001c08060182498c07021b40c0304875c0e040300c12083ab80000070881806095000000e040304012a07025340c3001825c000702018061a06b01e420436818060974301c08063f80c12e000021808063f02540007268100c0304b0000e0436818061a6
  | 7, 1, 11 => 0x702018121206b01c08061800c000970001c0806018a812c00038100c7f0182580007021b40c090934690c0702018060978d4180e040300c12f1e03811260601825c0e040300c120d0438000e040300cfc096434180e040300c12e07021b40c0304821c00070200c000906b01c0806018241a1d7
  | 8, 0, 0 => 0x1c08060186940f2502018060960001c0c030487540e04031a8060961301c08060182580e040300c120d603810da060182580e041981806096038100c3d0182580e04030c0060960001c08030483540eb20201806096038100c03258258000702018060954301c080601825a0c070201806096
  | 8, 0, 1 => 0x38100c033f02580e040300c00096039dc08060182580e044981806096038100c0304849800040300c120850101c080601825800070201812125038100c030482180e040300c121d6
  | 9, 0, 0 => 0x70201806095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2a04b3c357edfffff04ff23fc00acebcce3fffffffac8b4002b22f000
  | 0, 1 => 0x30fffffff20abed30f2a04bf23fc00cf0000027065b2aa88b0b9000357ed
  | 0, 2 => 0xa88b0b92be6f0c7ac820002b22d000cc7d50494c50cc7fc8ff002b3af338
  | 0, 3 => 0xac8b4fb2b39a4d503700ffd4c65b2aacebcff55dd3d1b63e69357b23f400
  | 0, 4 => 0xa88b0fb7ffffc12a88b0b92be2f0c5ff9ffcabf27fc02acfbcceab3af338
  | 0, 5 => 0xacebcce40dc03ff43041317b23d400ac8b4ca2b3af010ac8bcca2b21a400
  | 0, 6 => 0x30fffffeb3bf739fcfff048c20a800fc82a0014c50c0213702fff3c00000
  | 0, 7 => 0x5374304ff3ffc12acebcff3ffdac125310200bf3bfc10ac8bcca001803fd
  | 0, 8 => 0x3600ff401c0012ff9ff31d4010c00fff6b35ffe7fc02fffff04ab3af010
  | 0, 9 => 0xfc8ff426b3ae230ff8fffb400003ed8c094ca04040802fc8ffca00dc03ff
  | 0, 10 => 0x3700bdbfffffffac8bc0000000000bcfbece801803fcfc8ff0015dd2c13
  | 0, 11 => 0x5314331d4c50cc7fffff04c82080c400000fb2b3af3fda88b4fb2a22c2e4
  | 0, 12 => 0xa88b0b92b22d3ecef8f5002f3efb3afffffffe30357edcf0d5003f21ac00
  | 0, 13 => 0xff8ff0037c75fefefefdff5cfdacd7ff82a0033035400fc9ff00ab3af338
  | 0, 14 => 0xff8fffb6b3ef33a000d5fb7fe3fcc5ec8fd002a22c000ac8bcca2b22c220
  | 0, 15 => 0xcf094ca2b38a010fc8ff002a23d7ed53043316b22f2e4ff9f7fbeb23f400
  | 1, 0 => 0x30f2a04bffefb3afc8ba003ffca812ac8bcfb2b22e000acebc8c000003ed
  | 1, 1 => 0xfc8be001cfca812ac8b4fb2b3af338a88b0b96a2080c403600ff54dd3d1b
  | 1, 2 => 0x94ca001c0012acfbccebffef812ef8f5fb630253ecef8fdfb6a22d2e4
  | 1, 3 => 0x20e280400c400c75314300800104c55374335f3035728ff92a00ab3bf7fd
  | 1, 4 => 0x5374b04c41c081243041316b3af3fcac8bc003ffefbfeff8ff0014c10cc5
  | 1, 5 => 0xfffbeceaa22c2e400600bd00c003ed5314331ff23ff28000413140de53ff
  | 1, 6 => 0x531d7fbc0dc03ffdf1d7fbeb22d2e4ff9fffbff3bff38cf0d5fb6a22d3ec
  | 1, 7 => 0xec8b00014dd2cd7fc8ff003f23ffedec8fd0015dd3d1ba88b08814c50cc7
  | 1, 8 => 0xa88b0fb40c000c5037000480c003edac8fd0014c408c65774f04ab22d328
  | 1, 9 => 0x20e280414c50fefacefdff6f3fff3bfcfffce80035728ff9ff00f3df57ff
  | 1, 10 => 0x700fff30357eddf0d7fb7bfbf7fd5314773fbf8a010ef8200000035400
  | 1, 11 => 0x1070a04bf27fc02acebcce04040802a88203114c10cc5ac8bcca2a22e2e4
  | 1, 12 => 0x5774f46ff3ffd1b5774f46ea22c2e4fc8ffca3f23fc01afebcff40180338
  | 1, 13 => 0x3000003fe3fc0053702ffc0dc03feac8bcfb73db57fdef8f5fb7ffdacd7
  | 1, 14 => 0x41fb7ffcabffdf1020080d803fdfcf2a04ab22f3ec530430014c50c03
  | 1, 15 => 0xacfbcffc00253ecfc8ff003fe7fd0b430003100c002e4ef8bc0015dd3d1a
  | 2, 0 => 0xef8b0b93ffeeaf6a88b4ca3fe3fc000370035d4c50cc603700ffeb3af338
  | 2, 1 => 0xaceb8bd00011509fcebece33c357ed00000002e3eeaf6fffbecebfe3fee4
  | 2, 2 => 0xacebcff2b3bf738a88f5fb7bfbf7fdfc8fffb33035400ffeffff7fffffff
  | 2, 3 => 0xb8fbabdbffffffffc8fffb7ae3c6e5fc8be003ffefbfeace2804000357ed
  | 2, 4 => 0xfffffce8838a010fc8ffb93f38a810cf0d5fb4838a010ffeffff6b3af2f4
  | 2, 5 => 0xcf090b92b3af0108c094003fffffff30f2a04ae26cae6cf0d5fb40025000
  | 2, 6 => 0x1010200bee6cae6ac8b0b900000000000d5fb7ffbfc10fff2ace80c40003
  | 2, 7 => 0x317be3d6e4fffffffbee7cee7880d5fb7fe3ffedacebc043ffffef6
  | 2, 8 => 0xfffffffee3ca812bc8be003ffefbfeefefd0423025328fff2a04bfe2eae4
  | 2, 9 => 0xecefdce3fffffffefebcce3f23ffecefefdff73c104c5fff2a04b3c357ed
  | 2, 10 => 0x94ca3fe3ff28fffffcebf3bfef4fceffff3bfbf7fd03700cebf23fcc5
  | 2, 11 => 0xefefdff6a23c6e5fffbeceb7c75feffb92200bf3bfc10cf0d5fb40000109
  | 2, 12 => 0xbcebece00000000fff2a0480035400ff8beca3ffafb38bcfbecebbe2d3ec
  | 2, 13 => 0x30e2a043f3ffc12000d5fb4c3ca812cc0d5fb72c346e5ace28042bfef33a
  | 2, 14 => 0xfc82a003bfae2f4fcf2a04bbfaf3fc0010000bfe3fee4fffffce94c51d0b
  | 2, 15 => 0xffeffff7bfaf338ff8bab93bfaf3fcefefdff6a3ec2f600041006b22f3ec
  | 3, 0 => 0x1014331fbfae2f4efefdce23000000ffeffff4820a0001074f46c01c0012
  | 3, 1 => 0xfff2a048c3ca812a8eb8bd3ffbfffdcf0d5317f3aeaf4fff2a04af3ca812
  | 3, 2 => 0xa8eb88c3be2d32843000003ffdac13fffffcebffbff38fceff043b23d7ec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00e033d303c00003f06fc03fc400ee3cce3fff03c0ffff0f00000f000
  | 0, 1 => 0x30bc0103c00003f30b3f0ffc03fc7fcf43fefcf940f07f9bf0b90003fc7f
  | 0, 2 => 0xf9bffbfc044f087fff00e03c03c040c0bc01ffc470cc7f00c01003b80300
  | 0, 3 => 0xffff0f903bb0f470ff00effc44f0b80ee3ccfc1903d1bc1afc3e3003f040
  | 0, 4 => 0xf9bf0bfffffffc0f9bc0b00040f080f11ff3e3c07fc470ef3ccfc3b8ff3f
  | 0, 5 => 0xee3ccec3fc03b8c10c0303c03c0400ee30c803b8f3000e43cc000030c40
  | 0, 6 => 0x30bff1fc3b8ff3bf0bff1fcc00fc00f0000003c470cc03ff03eff3d00380
  | 0, 7 => 0x306fc03fc5bffffcff3fff0fc0f1100203fbbff400e400c003b8033f
  | 0, 8 => 0xfe00e0002cfc3ff11ff31fc030c40fffc3f1fc47fcc0fffc0f003b80300
  | 0, 9 => 0xf00ff16c3b8c320ff4c0f00000003f0e400c00c040c07f00ff1e03fc0380
  | 0, 10 => 0xff00e93fffffc00e43cc00000fc3f3ef3fcfc3fc03bcf00fc1001900d03
  | 0, 11 => 0xf11c3303c4700c0f00ff16fc6fc0e40ff00e903b8ff3ff9bfcbf3e6fc2c0
  | 0, 12 => 0xf9bf0b83fff03c0ffff0f003b8ff3bffffcfe03930340cf4c0f03c030c40
  | 0, 13 => 0xff4c0f03fd70fc7cfefcfe3c6ffcffff400e030030040f00ff10c3b8c320
  | 0, 14 => 0xff4fff003b8f33b000c0103c43fcc0f00fc103e6fc2c00ee3cc803b8c320
  | 0, 15 => 0xcf400e003b80300f00f0103e6ffefff10c3303e6ff2e4fffc0f00003fc40
  | 1, 0 => 0x30b00003ffcf3b8f00f0103ffcffbfffffcf93c03c0400ee3cc80000fc3f
  | 1, 1 => 0xf00fc103c6cfcbfffffcff03b8f300f9bf0b9fe6f02c40fe00ee00003c1b
  | 1, 2 => 0x3c0e002c003f0ef3fcffffcf380ffff0f933d303c0cf4fcf03e6ff2e4
  | 1, 3 => 0xa3f0fc0440087f11c03000030c47f1bc33ff3930340f11002003bbff7f
  | 1, 4 => 0xf06cc2c0c3ff11c0313fff03c0f00fc103fffc3e4ff4fff03c470cc4
  | 1, 5 => 0xfff00e03e6fc2ff0ff00e903fc03a4f11c0313f93ff40000ff1fc3fcf3bf
  | 1, 6 => 0xf11ff3fc3fcffbfff5c0f03e6fc2e4ff5c0f03fbbff78cf4fffffe6fc2e4
  | 1, 7 => 0xf00f0103c473cdff00ff16fc03fc7fc00c01001900100f9bf0b83c47fcff
  | 1, 8 => 0xf9bffbfc04000800ff00e003d00380000fc103c4700c40640f403fffc3c0
  | 1, 9 => 0xa3c0e3c470cff0eefcde03b8ff3bfefffdfc003fc78f00ff10f3ff03c0
  | 1, 10 => 0xb000ff003fc7fff4c3f033fb03c0f11cf37f3f80380fff00e00003fc40
  | 1, 11 => 0xf06fc07fc7f0ee3fcecc04fc3ff9bc0b03c4300c00003c0e3e6ff2e4
  | 1, 12 => 0x640c463c03fc5b0640f403e6fcee7f00ff103c03fc430fe3cee03b80338
  | 1, 13 => 0xf400e03c43fcc0fff00efc3fc03bc0003c0ff3fb03f8fffc0f03fff03c0
  | 1, 14 => 0xc31ffffc0380ff500e003fc03bcf0b3f0ffe6ff2fcf10c33000000c03
  | 1, 15 => 0xef3ccfc003f07cf00ff11fc03fc5bf11c03103fc03a4cf43ce001903d18
  | 2, 0 => 0xffff0f93fffc3e408a3c8e3fffffc00ff00e1fc470cc40ff00e903b8f33f
  | 2, 1 => 0xffff0f900003c1bfee3cce33d33fdb0000f06fe6ffefffff3ce03fffffe4
  | 2, 2 => 0xffff0f903bbff78f9bf0b93ffff3fcffffff93003fc40ffefcfe3ffffff8
  | 2, 3 => 0xf9bf0b93fffc3e4f00ff103e6fc2e4f003c003ffff3fcfff00e00003fc40
  | 2, 4 => 0xffffffe0c2cf03cf9bffb93fb80300cf4fff000280000ffefffe3ffff3e4
  | 2, 5 => 0xcf4c0f03ffff3c000000003fffffe430b3f003e6fcee7cf4c3f1c000f000
  | 2, 6 => 0x300fe6fc2e4ffff0f90000003f000f0193ffbffc0fff00ee00000003
  | 2, 7 => 0x1ffffc3e4fffffff3e6fcee7c90c0b03fffffe400a3c0e3fffffe4
  | 2, 8 => 0xffffcf03e6c02803003f003fff03c0cfefcf00390f338fff03e1ffffc3e4
  | 2, 9 => 0xceefcde3ffff3fccfe3cee3fd3ffc0ffff0f933d303c0fff3cee33d3f3f8
  | 2, 10 => 0x3fd3ffc0ffffff03fffffe4fffffff3fff03c00ff00ee3c03fc47
  | 2, 11 => 0xcfefcf03e6fcee7fff30e833d30fc3f9b00a03c2bfc78cf4c0ffc000001b
  | 2, 12 => 0x3ee3fce00000c07fff0fe6c0030040ff43ce03ff8f3b83ef3cce3fffc3e4
  | 2, 13 => 0x30a3f0e3c2ffc40000fc1e0c2cc024c00c010324302c00ee3cce03fcf3b8
  | 2, 14 => 0xf003f003fffc3e4f0b000033fbf3f80010001ffd3ffc0ffffcfe00003c1b
  | 2, 15 => 0xffec0f03ffcf3b8ff4f0f03ffff3fccfef0f83e6fc2ff0000300ffd3f3c0
  | 3, 0 => 0x301c311f3fbc3e0cfefcfe03900300fffffff0000f0000000f06c000001b
  | 3, 1 => 0xfff00efcc2cf038f9bfcbf3ffbffc0c10c0303fffc3e4fff3fe00fbc0300
  | 3, 2 => 0x8a3c8e3ffcc3a0c1000203ffc0f83fffc0f03ffbfff8ffffff03fffc3e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 408 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 408 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 408 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 408 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 1049
  | 6 => 2181
  | 7 => 384
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe40ec84bb3422558ae19a638ad303cc3a26f5bb3a1a69c6398e7a43978fed709678760833b61d22134dec9752dd8b08a1ca706fc1baa387609e87663
  | 5, 0 => 0xdd305f90d9859fb0d8569d20d4f12330d1aafa00d1595b80d06154f0cf7793f0c99170a0c21532b0c09c6320be858ee0bd6997d0bd50fe10bcdeaf50b8291820b5c9b4a0b51e1340a78d3060a543b570a3c572e09d4586509ab8d6509a02f93098aa7590984dd8f0969be4108ca419508a7709b087c595308314a3f081b12e70810ece607d8e5c6077b5571076cdada06cbbdf00653af820642e9010562134204cfd6c504cd2b5804b801d204949d3b0484ab9c048196da040fdd0103f20d2603e8236a038ba2ac037d894603765bb20366028702794a43024968530244a3fc01cbdcec017d5f04017a588200ec874e0085318b004ab143003ad1df00265508
  | 5, 1 => 0x226651e722659863220f5e1421e332d22157ffff21172a27204ebb66200998e31e973b291e55a26f1d775c231d122fa51ce3e92c1cb7625f1c9be44b1bd5a4181b8842111b787b141b3ce0821b0fce2c1aff5cd21aec72b01a6432b51a3d9d911a2d7bf519d7526019d4c67b1969cc0c19424f1018bc3b0918993cf31820f01217e341ca17c4e41717b655ee1794e8aa1777333016af3c55159eb74f156162e215368cd914f4a77414ec5327146edd12143eac4b12c7f42012c4496711fcd5af11962543119244631130293310ebb2eb101eb843101c15a4100e05d80fc9393c0fb436bc0f2f8d720f066df00ee529780e910dd50e3f992e0e15fe800e09e3f9
  | 5, 2 => 0x323d3741322e63f4320d4ac031d7d2f831cca9f4313f6e82313868b9310d817b305bab1730585cd73012c62b2fb3b2b12f4127262e2d54662e2a57462e1856132d6e5eb12d23ae5f2d030ebc2c7fbc062b80e1b22b76ae7e2b4b67b32ac9357f2ac324ca2a685aec2a4afc1b2a1beedf2a0be72829c73b302946741128f5d8bd28df703c289078e828731470280f832927fea65527fa2e1c27cdfb5b27af2e2427a14e1726d50a9d26b5bac22647fd3825ad04ce25a8d6502591a7f0255adc75254bb1982495b66f244db49f2446d086243d2aa72437733e23d7ab1d239d2f852398b980238d3473233f3a98233295612323a03e231c85ea22ea719222d0ec0b
  | 5, 3 => 0x43b4ffee4380add242decb2542c8013542b36c864283c30e422968c241c7967641b1e7964189f4f6412b8d6f40c46dcb409b7134408d184d3f95ca4d3ec450043e5db3c53dc576fd3da9a4333d41182a3d13d74d3cb7556a3c93777c3c797f373c6617373c264d8e3bda1abf3b48b0243b318a033b123ab43b0dd7453a00af6f39fb9a2e39d43f0139a9b8e539723f35396141953949e77e380ce17337e4a5b937b34ad437728ba4375b9a1d371b99b53718f71636d2698836786f10363b1dd23634ff6f35dc274b35ae7c71359aac5d3552832035229a2b34f4b06b34ef840134eda69a341f7857341b9314341b128c3331ed5e3320ba933286a8b9324edf1b
  | 5, 4 => 0x51fd4ed451f0195a5199ef6d518d9d14514bd803512a9ef150c76de95098e7625067d02c5007a29d4ffcf6f94fa068874f9ed7af4efb8ecc4ec43b024e8bd2664e2f28d64e01af324da0c1bc4d49d6c44d195c034cd9ce094cc939b54c7b3fda4c7a4ff64c53e2934c2324d44b98d1784b67bca44b2850394ae6795c4ab365fd4a8e038f4a70dfc04a4c363c49b12f274969dc334963b7ea4956ac5e4934facf4931213048d1f7a848b25dcc482c733d47aab28947a1c3604769480447131e2b46c650d346c481d646bef5d346a5616f468a16b845eb157545cac72045ad9e5a458585bb45350be844c7c4c144b96c8e449aca3f4450af15444afcf4443c0282
  | 5, 5 => 0x634f62966325274062bb7900626d7f2562611678623765266224755862026a246160574f6143ac5a613e404060d227d960b04f7160908e9a602fcb7b602088295fe591c95fbaa3895f5c7a9f5f0fdc905dc8ac705d3a2cd05cd4db005c3a9bdb5bac4a1d5b85eedc5b6d83b35b54d8275ae795e05ac63c485a039b9659cf8b0c590f3d2258d9aa5b586360225845d578583500235815664757e34e5357847685572b3bd3569831395678c89b564f3d67560af3be55fa6aa755ed1f3355d0363455ce707255acdc70558c322a55446f7e547c25a153ec5a1b5392555f53851c5a536ab48b535db157535c9e3953202977530a76aa52ef50a552a31f8c525cd5fe
  | 5, 6 => 0x731b68ac73182e2673142dcc72d18ae8729cbe9572633f9972533a8b723474fc71d0ebde71ce493f7183a066714cb3797050012370466340703ad5f16f8038596ec9cf926eb500446ea4f68b6e61ff176df224436dd2a7216dca2aad6dbe99826db139a46d5f90896d015bd66cf79f036cef83c66cea77d36c4bfc576c3885df6bb477ab6b337edb6af729546aea31e96adeb3576ace96a36ac9c2566ac8e4b76a7961876a2bb355698805b8692a756368c4fa8668ac10ca687adde26865694567eddfbf67a27e4b6735fba76730473c671fb21766d532bb66be5cd466b144f36680067765bfd43864d195306479e29e63f3c3ee63da582c63a873c5638663e6
  | 5, 7 => 0x843452318414b85583ec2364839eaeb283706a15832d5d8582f145ee82c661bb8279f9188263423f81cdfec48131e0ad8124738280ecfa6280d575de808733f47fe987db7fe6e53c7fbaf07a7f329b0c7f0950ca7e961cc77e6759967e2e96737e2cd80d7dd9a54c7dd702ad7dd1d49b7db461727d4ac05c7d04b6997cc67f6f7c4ebb707c31a75b7b92aa927b8c3de37b72f22f7b0aa60c7a989f967a27641179c00e4e7976811f791194b578c372a0789c99717859f50d78483bcf782a2ee877bd20d9775de18b76be2bd3766f89c0762579e5761f8a0775f683a575cfbf8775a8616c75291f3d74c1ce8c73fdccab73fc5d8573c3dc13735a0cec732e3efe
  | 5, 8 => 0x913a23c990b9b47f908336429070b0a29033505a902ee17e9002672e8fdc223c8f8e28618f1df8f58eeca9888e6c59458e2fb5e08e0617108df4f89f8de423328dbefa158dafd2858da4b6938d79890e8d3001a48ccc78d58c834ba08bd921b98ba519758b94fa028b7d250f8b5f55b08b4443f38abec8e68a87c8938a5de9558a42ac838a35cd038a115d948a0ff1458a0a217389cd8ca488c064ce882fe7bd88267b1b87f71d2a876de1ea86f7db0a86f5fb1586f4891a86ca38b086c5f88186aee60b86a02f2f869142248689eef686510614863e8df1862816fa85d3f3cd855d5f91855c8f68852cbc848511764084fc90b084f9ee1184da013f8495e83b
  | 5, 9 => 0xa0d98fd2a0736ff6a01cbcfa9fb03e2e9f4bcfca9f3174549f0ba85d9ee7e1919e4acbd79e244c7e9db8fb9e9d81ad499d72cb139d6e51559d6216429d3b1cc79d2c1dd99cdd0f5d9cc62efe9ca68ae19c6be3b69bdb5dec9bc1c1499b81b03f9b73e16f9b3fa5929b1e0f959aea0d759ac25e2b9a9b744f9a89d2bc99f4cd6e99ead10e9988a8a09921ab9698c862df987e3e06985f49c098461d4e97f2f18c97718e629745dc6c971771a796f1fac5967a727b95e7cd6995bc8101955000199520201594ec28a594c668b594a60a9f9435c8ab93a94c3e930fa33e92588cf49255111d92128c2691e841c4919af64c9185f7f99183555a91810784915cd877
  | 5, 10 => 0xb0d10a65b0476fefb0085cffaf810941aed96d29ae6eb0d8ae2a60c4adbfbefead758890ad543a55ace1ede3ac727b3eac6d150cac4017d8ac3f998eac24dc4dac1fffb2ac1e87adabb7289caba7b4f9ab90b5d5ab89bbdeab781404ab12d7dcaae4b8baaae48940aadb121caac95b34aac37babaa2ab815aa22286ba9f7b89ea987dbdba967af3fa930fdd5a92b7524a84efcc6a7fc0446a7f2914ea78c5be0a76a905ea7684ac2a730c038a6bca0f6a64cdf6fa634d0e8a6210e6ca60346c8a5f6d742a540dc19a535385ca48c8ee2a4864476a465eb4fa3610788a2f83072a28150d4a2650bcca24a9126a23f4be8a1fd2eb5a1cf3f7da1cb55aba0edfbd7
  | 5, 11 => 0xc262d31bc2164036c20595c2c1fa448ec1383df7c0c9dfeec0c0bd6bc0b5e9cec045796fc0189382c00db739bfe4b081bfc4f37bbfb78d4cbfa4e023bf8283c6bf338a6fbf065a90bea9c8f6bdebf676bdca564fbd6efa8bbd2dc9d4bcf06058bc755c3abc17d106bc17a65dbbfe5100bb1d4b03bb0d353cbaecc459bae035c9baddf49fba6bab53ba268426ba2228a2b9e42015b98dc090b88e7d9fb7f7d70ab7e3b675b6d34cf3b6af54f2b6a0f0a4b67e8704b4a2ecf4b4759fe4b448b408b43381eeb3ef975db3c594f3b33f58d6b33b8c32b31f2bdbb2d9bee3b2973c13b2889832b27c8b8ab26930b2b1fb308fb18b695bb1856941b12ed379b1013b2c
  | 5, 12 => 0xcdd84168cd5c13d3cd18cd0accf6abb5ccde276bccce636bcc6ef8a8cc2d2483cc20a2e3cc208503cc1c0f08cb8c1b06cb23f464cb102031cacd2fcfcabcb560cab42f1cca86b4c6ca741a78ca4da2a4ca16ea2eca028f6cca011d10c9b377d2c9225113c8e4d72fc821c65ec81d834ac7a8803dc77f6f3fc77a9073c770cee5c76f3813c76be39ac75d228dc6fab906c6dd5a35c6d1e622c68d470cc6724769c631deadc5f5931bc548e61ac522d702c4fe8288c4aed525c46a98f2c4632cfcc41c9f17c4051919c3f9b65ec3c7d163c3af0c15c3abbc83c3982ee1c37c78a7c31472cbc30f7741c2f19c96c2ec0beac29e94adc26c9882c26bc800c264f404
  | 5, 13 => 0xdd5d5476dd0ab25add0527ffdce35088dc7db0c9dc2e985ddc0abc34dbbe6bdcdbb2f321dabf9da9da843b09da7f66bcda4b5680d9b4dce5d98f10eed94a8becd91c474fd885598ed8722671d86c78d9d81ef8c3d81ea9b2d80f083bd7d5e950d7cd350bd7baaacbd7a5a397d77c02a4d75a3bc2d70cca02d7048984d6eba00dd6e40ac8d6d9ae58d6ca62f4d6afec44d6750993d65dc181d64062b0d530cd1bd4da72efd4d168b1d4735d4ed454baa5d41336d0d3e0988fd3b59c54d3733ee5d36c5717d2a85fa5d2a78970d285b434d26e8565d16442e2d0ab64a8d08484cad05819b9cf27fbf6cf1025d7cf0a5703cef6396ece6101d5ce609290ce25f4e0
  | 5, 14 => 0xec529d18ec07e458ebe569dbeb276b2beace27a1eab218f7ea7ee384ea7e6daeea4b8723ea033ebfe9eaf06ee9d59b0de8ca314ee87ac6a9e8794a58e8782c1ce7cf8154e7033ddae6de9456e67d9180e67aeee1e63c3899e625d634e616acf8e5d4ffcde585acc9e57362a2e48dcfade475a004e4537499e44317c4e4309fc1e4168ba7e4097366e4049f19e3ea9340e3de8d89e36830c3e3588862e3289260e318a4cfe30cbf96e2e2546fe276f2b0e275ef38e251fda7e219fb64e20a91ebe1ea04bee1b47523e1585d38e0f0212de0ddf0ede07cb7a3e07a48d0e070d86adfb5457cdf86e643df8670dedf505a45df14c649de02236ddd8b4bdfdd839a19
  | 5, 15 => 0xfaf33022fa5d65a1fa24ac2cf9fe27b7f9f850e9f9cd2ca4f9cc8aeaf9c07c3bf9185dc8f8d96105f8b0b727f8184cf6f7f95812f7b30bedf7a23659f6e3da7af6cac03cf64dc438f6038a86f5e1f1dff5b63f0ef4dd518ef4cd159cf497ca5ef485c84af469884ff42a8cb6f4275665f424b3c6f406e216f3e4cc45f355beebf33d4e7ff318b669f2e19b81f2e02731f2abd00df2325634f1d6cd98f1cdf0ccf1bc4c91f18e07f4f13ff415f13f24fef0cd18e7f0b44068f059659ef001c120efece4b6efd7fa6defab0e91ef2d35dfef184df7ef0a9841eee33e2feeccf796eeab65a2ee3d7eebedf56a79ecb4a2dbec9e48e9ec922c06ec84f775ec5a3060
  | 5, 16 => 0xffddc0b6ffd5ef67ff8542faff61bcaeff1ff43efee3bdf7fee119d4fe6e548efe318c17fdabc640fda2d7d7fd907ab5fd50a343fd39d866fcb0f8c4fca1db15fc88513efbcceba6fbca4907fbad2fb0fb99f100fb8ae074fb6ef041fb6987c2fb609372
  | 6, 0 => 0x674adad064abe9e064671b6064369ff061d769605f8e0fc05b62a8605ae739b05acf62505aac3c10577b48a056241c805619231055a0647051605200513125304ef2b3004d582b50488738c046d7d0d04206e2403f1ca3703cd5ae3039e6ef5038ba2ac037d89460366c127034d6e2a030f59cd02e8ae760290efd40286c3fb027bf79602794a43026f5a90026b085b025a454402587f5e024652ac021f3eef01ffeb6701faf53b01e4754c01dd375501c7176f01c474d0019b2e28018fa1c001677f4f014cb06a0134fb1400ec874e00ca522c00c7310e0095fe58008a41d30082243e0061fba4005183e9004ab1430043396a002bcd74001d9a03000bfeef
  | 6, 1 => 0xe937c870e8c48580e5e830c0e4ce8b10e311d910e2e76500e28f44b0df8420a0df60a700de7bff10de22c090d9859fb0d63118a0d3050e80d232e080d1b819a0d18341f0c99170a0c8c108c0c8a09460c541e940c521c8f0c37a2bd0c3550330befcb440bb9703f0b8bb9320b6cddc10b5e997d0b1203990b0c04100a6291bc0a527e2b0a49ecec0a2c593c0a0caa530a05ebab0a049f0609f3cc5a09c9375609c3bbe209c218d909b254dc09a08a7c098a7345097bb7410974acb7094534ad0943d8320920e14308b5a1ed08858e9908391873081d30930807e47a07fa30c807ee870e0790f6b907715fa3074f154e070092c906e15f3806c5d20906993d06
  | 6, 2 => 0x15d3f90815caccce156f8ce6156a1c771539161d1518fdab1514191514f39bd514dabd0514c49aac14bded361492d12b145f2dbc14561a16144339ca143eac4b14352e03142a36fd1415655113e3a08713677a97133ab7ef1326348a12fc19d912ddc6bb12ba8ba712ad3b8312ad22851285a1eb1262a81712612c2312461eb0122eef7412243a6e11b6feb811ac0e56119de6b2114fa8f5111e3b32111d5ed810f1f4b110e6372210e3948310d8c4d51072c227106662df103d6232103012ac102fa63b102c3418101de023101cc54c1012106b0ff3a69b0fcff5290fcf02680f9f7bc20f73eee70f5363bb0f3428470f0569e00ef75dc40eeed6aa0e9b2342
  | 6, 3 => 0x1dec13431ddbf3bb1dd9dabb1dd9511c1dab680b1daa7ee81d47506a1d3e9a801d01d5ab1ce4d0a11ca110e71c9359631c62e90c1c3a9b481c1c768c1bd2fcd71bc1fa9d1b2a2b181afc5a0b1aeed33d1aedb1d31ae5c04d1ab63a071aa4217b1a81a9531a7efe611a59befb1a52b7c61a38d81419f794a019ec28ea19b22eb9199451cb1968f4261964def01964aab41943b97d18e9385c18c456a218ae70d2188be98d187edffb1868507f18301aba182aec6618172fd7180bf82018044fc91800ae5017dfa02517b655ee179f9fec172c8b4517190f9a16d91d1416d4ca3316d2784f16a92e1816a637331635cc121629f6f5161ab70116073bde15ed0612
  | 6, 4 => 0x262d4167260cd70625a1788a2591a8842583e21c2577a8ba256f1b31255616f82527c3a0250d9b6b24dc54e824bd72a32477219024393d422438514123e1958623d7b03223c4ced523b97cfb23963d75234c314a23329561232b0cdb22e7fc8a22e4026b22dd9ca422dc4a2222bd2937229dc06a22850031227b39ab226a57272267263c223379582218b77b22129e4b2208b2f521de6d5521c5b09221b36949216e0064214c2bb0213b58522115fc5e210519da20fa5f5820e09dd120cabb1120b8053b20645cae2051a90c200097081feaa5371fbc95c01f9f9ad51f08c54c1eb856bd1ea18bd81e7933131e6b194d1e5d76eb1e19899d1e1776901df74d45
  | 6, 5 => 0x2de4e8cc2dbc655d2d6900662d643f482d4f1bbe2d3e9dec2d3ce3032d2095b22d17d6712cddd38b2caf7e992c8ff2f92c851c6b2c46125f2be2d4772bdc9f842bcc83902bb691f42b8ea5a92b6a267e2ab3fe9b2aa9c1ea2aa41c0e2aa20e302a9f3de52a8caeaf2a845c9e2a7261732a617eef2a453a392a0df2f029e4ff8029e206dc29ab90f429a9911929a42bec2982614e29804a332957f7c729350dce290dabdd28fa8eab28eb93d828d6cd9d28cec733287a5d62286beceb28682d62285d9a7c2830aba4280ec5f227e3ecb627b6cc9c2742a8a02709eb80270189fa26be427e2693cda32679b96f266e50eb2668dd29264772c7263b5669263580ca
  | 6, 6 => 0x35980e713584a3573537c3d835202604351147f0350734af34d70fb434ad5b08348acc1b3484e23b3484217c347e0d9d347769023430462c34224e4433f5626833e7804633d1c7ee3378e9c7334ba6d9333381d43330c951331c857632e83a9232df134b32b221f232af39c5329c4a0132953c843280db6f324a10ac3235777932150cfc3214c06332121dc43203dddf32013b403149c12d312ce23130fd8d0830a2e4e0309aee273090d5f6306fb57630283156300612f13005780d2fbea1472f8dc5592f7b71f22f6a8f6e2f5d5ce72f2980022ef0b2372ea484632e91917f2e6c0b082e5c8bc22e3d808e2e31ce162e2a57462df637182dee50bd2debba18
  | 6, 7 => 0x3bf0e6f43be4ac673be2ac5f3bda1abf3bd653143bbfd1d63b90409f3b8f81e83b8c9aa93b879c113b4d48c63b0dd7453aec76c23a98edb63a8b0dc53a7cbc833a41df423a412b4e3a1109c73a10eb7b39fe304639e73caa39b4925139a7ca8e3981784c39710a1739673ad43933b751391c605e38cf6924389af75a38344a6e3832c1f238289a4e381c1c0337e0ff3437bcac003748b273373605a0373371d7372806df37233e3a37162ba83708dad4370564e936fc7e4e36faf50636d4baff36c831cd36b845dd3698132b369562dd36777c38364db460363039f2362b356436214af936152b5635fca39f35fa30d235f6d61e35dc274b35d29d3235b70089
  | 6, 8 => 0x4236b4084224afd7422211394207434d41e3c4f641e3ac7641d405da41c788de41c2ee9641add2ab4199e8ef4193c88b417e52fb4154972c4138b2f94136ab9c4112174c40e74bdf40e5cac440da0f1340d83ead40cf0e04409572384082b7d040349f5040069a413fffdc803fdf54813fd2bdf13fc6dd213f898e433f71a1db3f2ed2b23f2532a43f087e6b3eeef8253eed1e7c3ee1380b3ee011903ed9f14c3ed999b13ec90ec83ea55e613e7f5cad3e7539ef3e63ca063e4ef0c73e4a42cb3e04f8863df499fa3db5c4253d9de7a73cee3b223cc0757d3caf67193c9eac083c84a7053c839e733c8393803c7bb87f3c490aea3c39e95b3c1f24533c15df1d
  | 6, 9 => 0x49917edd49844f91497c75294968b5bc494a452548e9f6c248e480c74890fd494853ddc14843d4e84822e5874821430a482127c74812f74e47fdffd547cabc6747c77b774793ea6a4777ea7f475292b047395e604708af1f46cc560546c3f182468fb42f4685a6d14680a2c1467125d646678488465afb59461c8b61460f38dc45f541c145a9382c45a1aa1d454f59a5454a20fd451431a645093d4044e2aed744c30f8844832e7f447bce9e445e367d444b92d3444ae943444abef04407c48743f803f443f23ae743b422cb4348c0ba433cce284324f8384322e762431671744307aeab42f2d18b42e9532f42b8166f42a4d7b04299645642579e3a42447140
  | 6, 10 => 0x51b1c34951ae2e8a51965fdf5164e6a250fcc6e850790f265035273d4fdca9344fc7d2464f90f8164f6c0f654f56d4db4f05ab8b4eec96be4eddb08a4ed5956b4ecc2fc04ea037d74e883b1f4e7949704e5f96a14e273e574e0bb66e4e0866dc4dde4eb74db1f9424dacbfe74dab20c84d9caefc4d54a38a4d53f2ec4d0e0a294ceb065c4ce1e6e64cdf4d914cc361694cad04f24c89cfa04c8498174c7721234c4a8f804c26488a4bf002cb4bd84eaf4bc103c44baf18484b7f81dc4b4bde274b3c7c314b2b99ad4b22da514aeaa48c4acb26d94abed99b4ab5e9544a759e844a70dfc04a5d770a4a4c363c4a313bf149fd507449aeb0bd49a6837f499ef41e
  | 6, 11 => 0x58d650395893b8f958829f395879016a586bdc58584d026e583577ed582b078f5821cf97581a250b58132ffe580a61af57ef50be57e9307f57e6679d57da6d1057cba72357cadca257758ce35762f41c5757523757548e22571ddfb9570d3c43570b4f6456f97eb956dcb0f556da998356b37bf0564f3d67563335da55fe278e55f86448558e0723556c01fe55482c7855446f7e5527073554de60155485f4a0547c4b6f546878095435275e542d0d7e54174eda53be806a53b3f3d153b3bf6353b28315539ebd565363c827532718c95300e36552d2492152b85ad552adc3c752a7e716529db19d529c0b01528e1145522c1649521b33c55202bd0451dc1998
  | 6, 12 => 0x61191904611079bd6103ad1860b2c9cc608a9f4d605ce15c6053bbe56042d961603e89cb603297cc5fc606365f71322f5f49fbba5f35f0995f3247415ee431f95ece28ce5eb73ad95eb46f9c5e8bc7095e6b529b5e5d17965e1246ad5e0f38715dff36ad5d81d6985d4325cf5d3a2cd05d392c2e5cdfa3935cd4db005cae24925caa32125c7a19ae5c5d43fd5c4358d95c376c0e5bf2c7a35be37f315b8951055b85eedc5b5ef81c5afa38845ad6575b5aacbb905a9297925a83d4185a7ba6915a7161d65a6d9c675a5720385a46043e5a419a4d5a3862225a339ca55a285c935a1c09e559fb86ad59753407596cacad5956ca025952e3c7594e6dcc590e81e0
  | 6, 13 => 0x67ee39f267db1ef367ad30e967a60ca167a26a9a6714756366eea1d766eb3da666d6512366a7ed3c66a04211669cd73c66907cbe668b42b6667de2e6666d006266562446664ea61366383f80662ed3d9662b986d65d1977c65ca7ef765b394fe650deb7d6505540265007d2a64f188c464de864b64b1471a647a1d1763ee553463afe76963a539886393953e63891b3c6378b9b2636503de6352f643631877f66304fc6862e52c3a62d11a48629172016283206d6260b292625fffc2623588496220d1f662164f6d620f56246202459d61f9b5fe61f7d49261a48c3161917c20618859226176687c6175f897616ad6cd61459594612dc7736125490b611abaf7
  | 6, 14 => 0x6e813bdb6e68c6946e5836406e430f906e060cf06dfa3c5a6dcfc16e6dbd40be6d9f526a6d8e9db86d8421196d7d85bd6d754f286d738d916d54d1cb6d511bed6d4e52e86d4a07226d49eaa96d2321786cf5bf7d6cc861436cadf69b6cac0f1d6c8979666c4178196c21c9426c1c0fcb6c019e1d6ba0cec56b72dbd46b3a9b466ad93ef06a90c1b56a7cda786a5fce9d6a52ca776a3724176a2c69756a05fc9869f5a00d69e7df6069ca5f5669c0608769abc669696d68b36954d97b692c775569106c0e68e7f48468e551e568da9bce68d7403368cfb52868cf341768bc497668718a5b6866c2e26843249b682211e06819786c67f9de9067f6157267ef0ea0
  | 6, 15 => 0x76408f0975e0b18c75d049fd75bc92c175ad256d75608775755790827551b770750b4f62750af48174efdf0c74d5bcb174685c7d745954d1745818c17454483f7435034573fd51e373bd2c3573aa5780739d4821739192a473557bac730b78d672cc0b7b72981496725d2ce2725c78907258893f724c915a723d8133721cb9b171f8261271efc07571dfbc7671d9c03b71d0ebde71c3083d71b099a17196963171898c617183a06671489c5c70e54dda70ab74437096d61c708851867082808d7073ad4d704a4334702ead406fd725a26fb6c4606fa992ac6fa5e1dc6f89ae466f5b014e6f06f3766ee9d6696eca3d306e98f9146e971aa36e9323da6e90e61e
  | 6, 16 => 0x7dcbd3407db42a847d991ba47d8aff847d6455857d6238ab7d4264927d2307bf7d02fd497cf887457cb7da467ca02d3b7c7279ab7c4be56d7c1cbd3d7c0fcf9f7bf975ad7bf479ab7b9db1217b990e0d7b9439c07b935c217b7447f57b35d1fe7b1814187ab34b507ab272337a8e29727a6fd7d77a66b4067a5f269a7a5296a37a5095a47a401a357a30be807a0d45bb7a07b8ea79d0db1b79c09e62797a2a457913e77a78fc723b78ea5ebf78bd052b78a89a5578a42ebf78a27b9d788f0e507859f50d78397e1578228bab7814652d7800731177f0807477cf2b9a775df2947705731576f2b3ef76e1daad768a4ba276852b087673ba9e767031ce76523c35
  | 6, 17 => 0x8634cdb6862641828609b88685fd3e0485dafbee85d4c82285d3f3cd8573b221850401d184dfda7984c89d008484817e84669e32844ce05c84314a68842a263e8428426083f4dc6483a7a455839c115a8396d89b8389f3718374d084830753fb82ea71aa82c5500882bab26082a702f68275eeb38262c6eb8256026b823c6781823b139f82313e7f820fb05281fee0b281b498ed8195c532818518768163d1d08159b5298136192b8135905080ac3c6680989ef5800e7cbe800c0d2b8003298a7fa48ab47f9b48887f8b7b1d7f814e797f6299947f3b1cb87f2fb7357f2997437e50e1e37e4279557e2a07f37e043ce77df248597deca0477de55d3a7dd1d49b
  | 6, 18 => 0x8db093b28d99ad0a8d8df80f8d79890e8d69e1d48d67e1cc8d3e64278d3e50bc8d33f74d8d3148ec8cfc241f8cf2f8e88ce075dd8cc75e008c83f8ac8c7b4dc38c3d5b5d8c26b56e8c218fa68bf9314e8be7ff488b80fb738b7cdfbf8b51f7c98b32a04a8b1e5f328b1d0e0d8b0949aa8b03fdee8af1db7b8aba29fa8a55ff698a42ac838a2be4648a016f8989f6d61889ee7c7a89e7fe1589dac09689c143c489a13fa2899e9d0389378a1888ff4a6a88ff49d688f1c89288931a6c884d673a884046a3883e3436883c1c638830c7a087e4a0bc876de1ea8748c776873aa93887271ee1871d08cc8707f13186e09c9386c9817e869142248653632d863e8df1
  | 6, 19 => 0x956470fc9560467f95314192951fa72494e33b3994cf073694cba568949901879477902c945e59b79457a8a4943f86f4943ed2089409aec993c9a6ad93949bbe938d2eb99373b4d79362c7f59325af7d930e45b792d6768292cee96f92786079927395669235901f92259b8b91ff336591eaa53191c960dc91c93175919af64c91975262918b31699185f7f9915bf2a3914a00fb9146a887912a07439117a16890f8d48d90d5854690cb0ee89098614b908567e49070b0a2905c09849055f28790364a40902ee17e8fe113f68fd3c8348f299efd8efe3bb08ef6d66b8edb25ef8ed47d058eb5e6a08e8aa04d8e36d7658e19a0e68e0ff8588dcce9628dc2ace0
  | 6, 20 => 0x9b485d449b01774b9af24ba19ae0a5339adcaa209acc1ea69aa366279aa2ba4a9a97168d9a95a8c59a69a1a59a10e1159a08ca7699ffdb2c99e1ccf999cb3bf599c9c3c399be46d199ac438899577661994b06909941fe33990d9c2d98d726d198b6ebee9874d695986fb716985b48809815f8f998029d5f97fb85d997f199e797e26d8d97decf9797dc689b97a5f61097a41a79979de8129790d5bc978c849c978a601c9770e3f2975466609748164b9726f0069718b11397175df696f50b8296a3d0f1968e5c7996803d619666708b9643a50e963cb26e9639ec0d9637a0f396204db79615422195f5ecdc95bc810195b86a1695b655af95b3f9e795959ff7
  | 6, 21 => 0xa2b6c478a292d48aa27d9a6ba2562a15a248c500a2130047a2049b33a1b7e4b1a1842be9a181dde3a181894aa180fa22a173797ea17114b0a16944b8a1659b5ea11137b6a10d2983a0a2d23ba09d2757a099e5e9a067ae8ba02e17639fa65ac29fa3b9ec9f7b0c909f681e2a9f5996cf9f2eead69f2d7bef9f2d73bc9f02713e9ef1b5759eeadd789ed9e4d39ecdbe399ec082bf9e8d53559e7b792b9e6f956f9e50d18e9de8e3679da493489d8ef5799d7edd199d7c7a549d7782b29d6e51559d5117079d40fb9e9d1482589d0e241b9cef1a329ced3de09c9ec1fc9c5f716c9c5a6d279c0899409bf9fcf49be701279bb66b759ba202ff9b89bde99b7f68ac
  | 6, 22 => 0xaaab65bfaa93a0b9aa748a23aa5ec3c7a9f7b89ea9b89588a9adde7ea9ad1fc7a962e3a7a962d356a95d0e01a95a6b62a92e4470a90a14a1a8cdd632a89bfaaca872afa1a870f8a7a7df6126a7cb0ee3a7b66f08a7b2159da7a956c1a7a461b3a77c322ea7724322a753951ca6f3e463a6ef8d17a689f881a6324e71a6210e6ca5cbf150a5a0acdba5997ea0a59251bda560df36a535385ca52365a5a5170262a5128321a5076053a503cea2a4ffce2aa4ec9cd2a4e5cfaca4dd7e81a48f84a6a483a891a444738da403bdbda3f53d56a3cf6beba3ae2e81a39960d9a3925165a3825cd0a35c420ba3583023a31f8887a31ce39fa318b0aaa2c8fb70a2b6cfac
  | 6, 23 => 0xb175fb44b14f6cdcb11b6fb4b10b6bb5b0d681f9b09bb6b0b0588846b0476fefb04041acb0375b11b00bc419b004fd6ab0013543affcee64afe836ebafe08b73afdc7d46afd3cab4afce7564afb786ceaf9bf0daaf96aa89af889123af8579a0af7024d5af611934af3f809faed87ccaaed0d5b3ae95b5f6ae941d97ae495cd2ae1bb934ae18c8c3adf05bd0add29deaadc50473ad9cbd8fad850855ad793043ad6b22efad58f0e0ad442f2dad0c9604acfc5d5aacf8c0f9acf1f177acd1fa43ac99c47eac903968ac6df98dac693410ac401158ac3f998eac1fffb2ac1b3a35abd9d5d3ab54e794ab1b1122ab0e125faafa5a02aaf96517aaef82ffaaac791e
  | 6, 24 => 0xba6c38d5ba67209fba3c256eba2f32a0ba2e3c7eba21208fb9f5ec8eb9eecfd8b9dc2b11b9d9ae84b9ce17beb9bd9493b9b5e2e2b98a301bb9736f5fb972ba21b961ae38b90c4ba3b90b1695b900ff57b8d8eba2b8b0d9a2b89ae6efb8817721b87d3c2db81aee53b80fa56eb7e8663eb7bc53bab79d8941b79779a8b759fc01b7517d52b7076a2eb702a7eeb6dcc99bb6cb362eb6c6126bb6ae9b28b689a1d3b6781890b6408133b5d358d7b56af0bab556b4bcb51f892ab4c278d4b454cdd5b43381eeb4081a83b37bb681b365bf1bb349cd89b338954db2f3e644b2e86137b2e09d23b29a675cb26930b2b2688431b2260a6bb1d5d41db1c5b7d7b1a0b6d4
  | 6, 25 => 0xc1ffbcd6c1fca273c1cecea6c1c95f9dc1c449c0c19b81cfc1993723c18eba84c1881f28c15f988dc15dc24ac138dc98c128babec10fce8fc102e48fc077a717c06fcb97c059a091c008f1bcbffa5b40bfc30985bf9b4d1dbf66c5d5bf62fb41bf4b3f66bf317ddfbf09dc3abed38855becc9a02be96ad05be8c9532be3b8545be1fc57ebe16a6cfbe0a6225bd991340bd934d47bd62644dbd407761bd3870f7bd1dcc50bce2d5edbcd8682bbccf93f1bcc6662cbcbbf95bbc89a709bc7c23c6bc40f9adbc391e2dbc0e6d45bbc468fdbb9fd106bb9d562cbb8eaa15bb868e0dbb4a859fbb1175cdbb0e3e8dbb0265a1bae8b5b4bae035c9bab92fbebaabe7b7
  | 6, 26 => 0xcb100c80cb005ea7cafe2be1cac82c24caa6f66ccaa3dce8ca9a2926ca96f26dca7d597bca7a232bca7a0f9dca5e4f89ca32af63ca20aa4dca168c74ca0de3f7ca0afc6fca011d10c9f6afa1c9993a53c956c055c87ff6d3c872f5e8c85ee1aac81f33fdc8037b87c79089d5c7890ff7c74b6eb9c70803f8c6d92e1cc6c4ffbdc6b6995bc6881ee3c67d7229c66322aac65606aac623d2aac61cc3a9c61a2a54c612a84dc5ea55e1c5ceb85ec5c18794c58637c5c57232fac560da41c546793dc528ed43c4efe745c4b9bd37c40f57a6c40a4d50c3d96c69c3c15dcbc3b825d3c3654095c2f59bf1c2ee5a0ec2a3927fc28d1a22c287ed87c262cfabc22bb1d8
  | 6, 27 => 0xd1a9fd34d192f2b7d18b34d5d165e452d15501ced1396bdad1229a47d1165470d11134d3d0f93cc4d0f91f45d0f67ca6d0e3555ed0aac6a6d087c082d08204b6d07df535d065ed0ad05819b9d0481906d031a0a9d02c8312d024832fd0188b29d015288bd00b47e1cfdcd38dcfb54bdbcfb11723cfaf19ffcf982646cf8ba40acf8037bfcf4a4275cf395ff1cf28116fcf246f1aceff7773ceaa1104cea83d2cce8afe70ce714d71ce5fd0d4ce399999cdc70e88cdb8b535cda5da06cd5ae871cd5a1765cd2faae7cd0b2295cce21dc7ccad6bd0cc8cb90ecc4a8ae0cc2d6971cc0aa7d6cbf5fd9dcbc8ee08cba4bfffcb7175c0cb53a36dcb36e27dcb2c56d9
  | 6, 28 => 0xd90d7c38d8f87cb4d8c82f88d8b33135d8b1d922d89afad6d893c798d88a7091d88a11b3d868b12ed7d8d0e1d7d3d480d7c1ea25d79de9ded787d69fd751d2b2d72296afd71ff410d70475d3d6fcf024d6eb9f61d6d40be6d68b57a2d673d9fed631f18dd6177c6fd5ed4e6cd5dcb4bbd5cacec8d57d8bc2d56235b5d54d5e5cd52a7463d4e6dd77d4d168b1d4ba555fd49b80c5d499c545d48ed05cd489483ed47ef07fd446f011d4455e9cd4351547d4317395d425658ed4249139d41fe85cd3972f46d39034ccd38edc68d38d5320d372282fd344c788d327c0f7d2f62916d2e0127ad2c84910d276a1c6d2377178d222a7fcd2170171d204bc89d1f28bf3
  | 6, 29 => 0xe09f28bde08fea18e0798811e06f954de05d5bc7e02c2911dffa4d0edfeac8fddfe98311dfdb1ed4df8881bcdf878baadf87792adf1242e2dec91222dec44907deb473fbdea2b8d2de7ecfa9de66fa38de59e6f8ddf9394cdde55a01ddbe502edd933323dd789f2ddd672103dd616c1edd595d7ddd3c44cadd2f55bddd2e4048dd1515eadce15c35dc4cc3b3dc3fd92bdc3eb324dc311486dbfc4072dbf699c6dbcc4ec4dbc6f029dbc44d8adba38352db9adc85db726faadb4ad8cfdb449a95dae18d41dad01f44dacc58e3dacb947adaafa91cda9279a3da47410ada3f6721da176a0bd9efadded9e061f6d9df0c2ed9ae30efd934f4a8d930c24dd92da1b8
  | 6, 30 => 0xe78392b5e731399ce718df22e7183260e70fa72ae707fc9ee6bffdcde640298ae62e983ae60bb74ce5fb13d6e57c54dce56670ace556b6cae5486162e53ba0aae5262b93e5223ad3e5036718e4fcdf68e4f919cee4e63bdbe4e0943de4b543a1e4b02b38e48dcfade473af46e4707366e44317c4e43ae881e3fe4f6be3e9d641e3e7c798e3bc3822e3b5f879e36f554fe32e4617e3289260e31d6393e30b2012e2f1e4e3e2a11aabe28fb63ee28b63fee2800f71e276f2b0e2626dfce24a7d69e2431af5e22acb12e2203333e1bd9cb0e1750cf1e171decde1640949e13f21efe130f235e12916b5e10797a8e106bd8ae0f09497e0d2b2b9e0afdb28e0ad3889
  | 6, 31 => 0xef166554ef0b26c0eeccf796eeab4411eea04230ee767df2ee6b2fdeee4bdd5fee27cbe0ee23f769ee042c09edf56a79ede1d824edd9130bedbcef73ed9ed395ed750c11ed664820ed559ffbecf253bcecde45e5ecdc9aa5ecd8ac25ecca297eec7d6a8bec781e65ec4fd65fec3c521eec209264ebe932f5eb758bd0eb601c3ceafde500ead69ea0ead57825ead172f4eaa1db28ea74c342ea20db13ea1c87f1e9fc872ce9fa5f1be9de649ae9a03962e9893496e971ababe96adfeae93c9ddbe933b477e92639b5e91f39ace8bf1316e88c2112e88afe2be84d7c5fe8375f61e826b1d3e8243db3e7e5229ce7de3c41e7d44018e7b1eb40e797c824e797a286
  | 6, 32 => 0xf6e7b623f6c9e178f6a57dddf69f7737f695e0e1f6849a73f67be79df672afa5f66b0519f65de482f65c410cf64e657ff6211328f5ad566ef56ebfc7f55e1c51f5584717f53c4eabf4fec2a8f4eeabf7f4d7710ff4bd65a9f4b132ebf4a904f3f4969f18f4788735f4494456f441e5b2f438b0cef4275665f40975f4f3f60e4bf3e4b011f3a3ec26f39b32c9f34d38eef3402232f2c6c15af29902f0f2816cd1f24a8a18f22d90b7f1e2ab49f1c0ed56f196a6fdf163135af13b4fd4f124f1daf117edb4f115197ff110752bf10f598ff0f961d9f0c8536af0bd3a20f0569ab0f0539d12f04a527df03f79b7f016b3baeffaa383ef945754ef700a3bef206f5f
  | 6, 33 => 0xff381ac7ff35d36dff2dc8feff0fa4e5ff034aa2feef5225feb5ff2afea8ad87fe8377dafe6f1931fe23783bfe1ab73cfda3951ffd962119fd5a4d37fd4f6edffd38dddbfcbaf3b4fcafe4e4fca9a871fc9732f4fc8eda18fc7971e2fc7323d6fc481796fc44c8b7fc0dce55fbebdfecfbde460ffbd02630fbcceba6fb15fe8dfafa2682faef75b0fad3171ffacc9d38faabd5d9fa60b367fa3b61e0fa38bf41fa2aaf75fa24b87ff9fa44e7f9f0b11ff9d87793f9d796f6f9d09c13f96aa2d6f9638ec2f95d325ff94cb26df9219bcdf8d6254bf8d4b426f85e2aedf80dbf99f7f2c500f7f1ff9bf7a2136ff78c969ef77c5361f739ec95f7277d0af70f6671
  | 6, 34 => 0xfff4aff3ffe7731dffe67a7dff6dbd92ff679eda
  | 7, 0 => 0x2d70dece2d0b3c932bcc83902957f7c7275849e82747676426d2e27b26cc10b6267fab54264b2212262d416725744f9e2470867521db51da21cd3423204ce38f1f7c0f2b1f0af8121ee62d651eb9d5f81ea18bd81bb1da701b56082418c456a218b67547185a2a2b1804e7bc16d39e6615e07c8a15ae8ff11543760313ee11db1355d8d1133c174a129cf0fc12461eb0118c6b431168d0ce10c9375f10c692c6106662df0f1004450eff21c10d4089fe0c99170a0c9289f50b1203990b0d3e1c0ae7630608579eff06c15cd706605fe6064f7d620629c0a7059b0b8a0516052004e11b64040787cf03b3458503a4ab5b0381888d01faf53b01dd375501d871d8
  | 7, 1 => 0x582b078f5826421258155f8e57e2781e55ef0eb7552343ac54a1a6015467a6c8528e1145523f3cd55157cf37509a8c835089a9ff50071d664f6fd5cb4cdf4d914c93db9b4b4bde274ad47ae34a8681084a7d49104a759e84497959324968b5bc490a70914853ddc146d251224696c34b45e338664515da1744fabd9644661717445e367d422df7a842275fbe41ec718f41c788de40d4c2e94014b6a63fe85f393fd77cb53f087e6b3ee011903d76e5f83d3394073b4a048c38eb2da8370f05cb36fe234736fc7e4e36f7b8d1364db46034ab6a4a3441efc133f5626833922515321538483182827d30d8c6ee2fb477982f6c03422f0179542eb68aad2deafb61
  | 7, 2 => 0x876dc0a487271ee186b9d3308630653b850e409183a83304818518768159b5297f03d98a7ee4c9277e29b78a7deca0477ccd7b8e7cbc990a7cb5547f7bf1981b7bc706d77b4d420b7a9c24107a401a3578da62207881bafb7878e1b377aaa1ac776ab97b76bb935a76a859d575d049fd7589c4fe75569c77736dd1a1731bbd6f728c1fc3722e1b31709df2ce6df76dc76de239ec6d738d916a0ad5e068f94eed68e5567068cf341767f61572677ee24867347f4166acff76669c83846529033c64c2a1836454f57362a5bcad60921c7d601e48095ea56f395e948cb55e5d17965e56e1565e2b7e095decdf255dce554d5b9ef24d5b478ae55a55580959f4d09f
  | 7, 3 => 0xa67e7151a6407c03a544bec8a2f73029a292d48aa2130047a1bc92ada196db97a1958652a02e17639f5840cb9f2d73bc9ef53df79ec973069e7b792b9e1895e69d54de909d20215c9cf12cd89cef1a329c0899409bfd17b49baadcc79b95b1459b89bde999ffdb2c99e1e87c98d6bffe988dc7ea98620f5397cba56e9774de7896f7d6d196c7b56e95bc810195ba35b495aa51e39578a35a94509d9a93dd575c93bdb5d99374892c92e7664f928f593e91ff3365916e546f916a777190cb0ee8906a98bf8ef976338e9b850a8cdcff488c8569708c26b56e8b32a04a8a42ac838a016f8989b29a0b88ff4a6a8895658688630882881676f087e10ff6879923f1
  | 7, 4 => 0xd7c1ea25d6b4cd4bd62b74ecd5f364add5cacec8d54d5e5cd459facdd4204ce7d4191629d10a79aed0c273b1cea83d2cce4f93c6cd81564ccc662034c872f5e8c795ad98c74eaf64c5ea55e1c5cda1a8c492eaf1c4699104c4193c32c3c15dcbc3b07b47c301a74bc2a3927fc1f7004fc1a4b069c17fe893c009f809bf471f27bf363ca3bed1e104be003978bdd4d419bcda4e93bc7c23c6bb1071bdbaff8f39ba4a680db9475bf0b904bdddb8c779fdb8c2340bb7989143b6e1c6c4b4ce3527b41dda91b3e008abb3a0afafb2517993b0128facafb2c151af93ea70ae3e3fdfadf46327ab6e3632aaca5296aa8edb3ca9a85a4aa962e3a7a904a889a8270bc2
  | 7, 5 => 0xff679edaff35a748feb5ff2afddbd464fd6d7d12fd68232ffd38dddbfd34185efafa2682fab9f06efa9491ecfa4cbc49f8a8b3abf89ee378f7e3568cf7d27408f70aa0f4f67be79df645b695f5a862cff525abbbf438b0cef2fbb2b0f2cf5b43f1e3a5deeff19a92ef945754ef7eeb65ef119fd7eeafdf8deea04230ede17b04ed559ffbed42591aea4e3e79e9f601d5e9c6e66ce99a8effe96adfeae7d44018e797c824e718df22e640298ae531d6a5e5228cf2e5223ad3e4f63585e2d339aae2c25726e106bd8ae0d1f76be0c13591e0006a45dfef87c1dee29ef9deccbe1bdc5800a5dc51691cdc1cdc17db31660ada7712e5da3f45f2d9f6033ed9e520ba
  | 8, 0 => 0xfd6d7d12f438b0ceef9457544a8681082957f7c7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200649018000602880c000801440751320063030018a62101800c421080c004001c40600304c02030000407101800002104000042080406000008010200000070800009101880c0000004206003140a2030008220101800000284000000000004000000000600180071018000010040c004200c40695048403030000001081000000284080000000008000000000500000000000000001840800000000020000040102
  | 1 => 0xa001101800c901880c000000c20600310022030019201101800c830080c006280440600000061000012020101800000104080062990406001000e20300100011018010031480c000018820000000481000000c0710180000210410006218a406000440620300014071018004121080c006201440600300802030000403101800c001880c0048180406001000a20300024601018000000000c00600144060040085203
  | 2 => 0x4a9a0011818004000880c0064980406003200e20300000600830001210080c002801440600314c02030010807101800c800880c0060990406000000c1060021062901800c410080c00629084060032440203001a020101a4490008c0c004000c406000080a20300000070818009103880c0020900406540440e303001a0011018009100880c008090840000320062030008003101800c510080c006281c406000440e203
  | 3 => 0x12020901800001044000040814406000008510300000420818000002840c0000190206000004110300102401018000032440c00001822060034484203000a201101800c932080c006490040600000801030000060081800c102880c008018840600420c12030018240101800c903880c000801c4060030040203001a201101d4484038c0c004288040600210022030018a03101800c520080c00680144060034006203
  | 4 => 0x8205101800c902880c00809084060024440203001a040901800c101880c0009102406003100e2030020a641018001001880c008099040600240062030010a03101800c000880c004800440600000c010000122601018004101880c004081c40600204c820300102011018008101880c006081c406001400e20300120071018000020440c000000420000304022030010a421018000031440c004008040600000c4103
  | 5 => 0x2140e2030008207101800c401880c0082102406001440e2030010a01101800d101880c0020804406002140a203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80701030406060103050403020100
  | 5, 0 => 0x1a0619041318041716060101151413120d1110010d030f060e0d0c0b0a030409
  | 5, 1 => 0x23030404172216032201210120010301010c011f0d0d1e1d011c0d131b041301
  | 5, 2 => 0x10f2b032005020301050103032a0412292827070104041e0d0d1b0426250124
  | 5, 3 => 0x1343005041606222213000104060209331402323130012f2e011f2d162c010d
  | 5, 4 => 0xf041d040113040d0d390706041e381e01190e0401143703051b1b0307363501
  | 5, 5 => 0x40314010e01390512050d31013803010d04271f133a04070422221338130404
  | 5, 6 => 0x16403f0e013f3e0d040c2e03043d1f1405030330010113053c32050d0527063b
  | 5, 7 => 0x210e4001072f4307064203344101010b0116011316010d222f0c0d0c0e041704
  | 5, 8 => 0x12b030416061b04020727450d0c0c0101300104010303160e0f44161841011b
  | 5, 9 => 0x702000b040602013847030e04380126010d130f45384646202e010013042204
  | 5, 10 => 0x1042f01062f2e044601010d4a010c4601420c030d0749400448030f33050001
  | 5, 11 => 0x60319194c42010d0601010d0d04010d01230c01244b031404280c1316130d1f
  | 5, 12 => 0x140131042f320a010e4e024d17040e430604042404180d4a0131040d02010401
  | 5, 13 => 0x1310554311300055332030152010101272f510c2245013250014f0103010d04
  | 5, 14 => 0x573204000d1b0521010d015601030d100d01310b0d2c13041f2e05030655140c
  | 5, 15 => 0x43221418040301580456035a59380353323800385814012f030403220d014c
  | 5, 16 => 0x22010d5d181431045c0222475a011104380722011b035b2b0401140003040504
  | 5, 17 => 0x1638343d3122471d1d130c1301040303124b1f030e0104070104043814015e00
  | 5, 18 => 0x3414051f010101044f1445600405222204004022025f143131040d0303014205
  | 5, 19 => 0xa26130c590f3801350420011b030d0145381f0101020d3905140e0513011b01
  | 5, 20 => 0x1804041716034a040348201401050d04015c030731323e1f0103636261180101
  | 5, 21 => 0x1030c1740130e2431050b136513030e2f321f010107010241030e3264074503
  | 5, 22 => 0x100572102062b13010c66160105014c22060206380102390c14030346220401
  | 5, 23 => 0x31014a41010e044704030e183816140c42220d0e040314130e200406015d0622
  | 5, 24 => 0x3801163b670246380d040f0402014d014d032b5a022b180401020501130c0103
  | 5, 25 => 0x42e16040e0405040401013f010405380101270401010368640a010103071303
  | 5, 26 => 0x420114012b6a690c0d03381b0137561e421b4c633804033a03130c04005f0100
  | 5, 27 => 0x45a01010d0d3201010e01012b0e3a31015716070726040e250f0e01160c2000
  | 5, 28 => 0x16010145010101035c011b030e160c2b47000331070434160701630307321614
  | 5, 29 => 0x2c040438030c030404053f4403010c32061701533201152e04020134010c030d
  | 5, 30 => 0x46b074404430116040404510e0400002001240d060d14030f01220c1b040438
  | 5, 31 => 0x42c010d515e174700054233025a142227530d5c03010545042e0103046c6104
  | 5, 32 => 0x10e04016d0105380d173203043201230301054301225a04
  | 6, 0 => 0x3d030522710422030122573d03010405700a226f03010322036e05030a04010c
  | 6, 1 => 0x14b763d050301750c0511044c0c6f740473014c2f030572110d0122010d2804
  | 6, 2 => 0x130d01054c4b05055c0d050d2238054b1f0c04010e3104037770040504030404
  | 6, 3 => 0x10101187b220403050504032211694b7a22220401790a70043f0a04783d0304
  | 6, 4 => 0x34a6f3d0c04017c1253320103037a0a040403220505030d3d787605760d0113
  | 6, 5 => 0x4b030d70050407054b2b0d040d1104030531050c0d4c050f0426050402112222
  | 6, 6 => 0x52b0a3d0c7e030402400303034b037a01077a017804050a380304387d0e0c22
  | 6, 7 => 0x385304326f3103010d05044b8205812c80050c017f0d0d0d0301030503700322
  | 6, 8 => 0x103530401034b1f05220c7f030902050583050c430d224b030a031e22040401
  | 6, 9 => 0x860e04380304820d07030d0d060303850c80840c11032202700506832b0c0a00
  | 6, 10 => 0x13010c030c112205013d04037a0103050503010d0d060103014c870d0e036f13
  | 6, 11 => 0xe040c76136f013d0103447b7943226f227a6f0d05010d010476221f31050f80
  | 6, 12 => 0x2533203010386740d040111050122017a180c0a033d043882050a880304013d
  | 6, 13 => 0xc11010704012201060a0c0d4d11017a048a22766f018903030e4b2222020a03
  | 6, 14 => 0xc7b17030c05160a17794b22043d04014b0c1422042201030c7a79032b031121
  | 6, 15 => 0xe03030d03383d3d0d3880113d0a0305740d0d040507030f8b2f03066f821103
  | 6, 16 => 0x824c7a0d030c226f1114380301311104221303040c170575820c613d05220304
  | 6, 17 => 0x221175040c4a0322037a020c0d700402036f220a030101041105030d4b0a3803
  | 6, 18 => 0x17750c0a010f800403060c220d0103160c63010101030d0104820522823d040c
  | 6, 19 => 0x4b3f3d0306038d3d0380010503034b8c030103860d860c053d0d053f01132205
  | 6, 20 => 0x186220c0e223d4f3d1103110c0313030f011313044b0c034b0303207a030301
  | 6, 21 => 0x6f0d220c2b4b0361030e3e0403130c200d032b0203050e13014b030503047a04
  | 6, 22 => 0xe220205034b1d85050522228f040d05030c220303222c050a014b0374038e38
  | 6, 23 => 0x8605163d22040c3d3d0e912016030503900d03030401020e14047013030d3131
  | 6, 24 => 0xe04030501040d4b70040303013393040322770d293d86050322461103160092
  | 6, 25 => 0x384b8280852c4c38220e01227b380d6f0104030c0c0307220477044b0d4b0322
  | 6, 26 => 0x8004097a22727c047c18702270943847050422222203040d0122700531221179
  | 6, 27 => 0x34c0d01040d9522010404031e030a0122010522040d1b1401110c040d03037b
  | 6, 28 => 0x46f05030d11110d1905030c0404037a05030111014b7a820b1622030d3d0303
  | 6, 29 => 0x36f0c0d0d6f2231030c130c067a11030c04057b0d0d0d0522044b180e034438
  | 6, 30 => 0x7011177a0d137b042203030c11004b00050e03042b0713160d0c010313110105
  | 6, 31 => 0x47c220c14030302030d0a014b0d1b171e0a7b220422030d0e0301010c04804b
  | 6, 32 => 0x503220c0003070d031b070d03030322037c8504040305040c0380016f1e0a75
  | 6, 33 => 0x40c3c5a11057a03040a4b0c0305050c801442040401967a1e31030d610c050d
  | 6, 34 => 0x41b05313807037c033d38010d4b050d220d030d04053282213d010103030c03
  | 6, 35 => 0x4b020d380d0103058004030d381e593805200303030d3d0d031d0d0d0d010e22
  | 6, 36 => 0x220c7a0403270c0503010403030205060d0d796f0e22160a2201011103220503
  | 6, 37 => 0x52204030303030301019897794b11010c110c0301240c6f112204036f010403
  | 6, 38 => 0x970503030d7904130c0c1185013d6f0347220101050e6f030305030d010d7003
  | 6, 39 => 0x72131103030a9a03033d757c167513031303010d17056f0d0a130a0304019903
  | 6, 40 => 0xd75241e2211752759050122387804030e3d0c144b0d05059b7904227804040c
  | 6, 41 => 0x38117603049722790d1701037211042707286f222f017b277a039c2240800422
  | 6, 42 => 0xc040122031122270d9704780c04040305780104224703040522014b03014b0d
  | 6, 43 => 0x57a03050d030104013d046f0418763d0d800004110a4b0c0e077d0d0c78030d
  | 6, 44 => 0x46f0a228303200c162b2203600c0a0a4b1d040303036f11040d04011382016f
  | 6, 45 => 0x138a040103033d3d4b6f03042f3d04050138010d04030c272001041f2f13020d
  | 6, 46 => 0x1b014b2f03220c30014c05037701220e0e0a3d860c033d860c0122032202040d
  | 6, 47 => 0x50c6f0b060e2203011e01040d4b6405220c070e03111022043d045e037b3104
  | 6, 48 => 0x822f6f0601703d04700514033803383822037e0581040580038003757a076877
  | 6, 49 => 0x4047b04827504030d380d018046032205050c9d0503224b017a0411051d030d
  | 6, 50 => 0x30c019f0c03053d764682116f2b2222030c11067856040d221b0c9e05220d04
  | 6, 51 => 0x790c034b05010c030c04010603040703030403030403040d57060d13044b8c34
  | 6, 52 => 0x970c050c057f0da011117a0107830505310c137a040d7a7a33220a03057b0c04
  | 6, 53 => 0x45c4b7f0a0c2234116f8692052683047b030504310d22170d22700a4b220d03
  | 6, 54 => 0x1f1b0c7202010303030c04220d0d0c03038005040c04000a010c034d4b040422
  | 6, 55 => 0x379041e0e030304828003044b0c07012206030e0503070d0467050d01030d0c
  | 6, 56 => 0xc1203030a050c180c04040375031f05807a27040e0446043919033d8d112201
  | 6, 57 => 0x4030303807b7f0d05010d0c4b3d79055332230c80040403033d043d03110a4b
  | 6, 58 => 0x4160e0d0d790a165953321d3811036f0c040d030511034b220a4b2204030d18
  | 6, 59 => 0x40a0c700c0c3d06030122060c8611861604383d3b040c04050307011f04030d
  | 6, 60 => 0x6f0c820e790379032f0503120503180541057a3d0405760c03031322a10c0104
  | 6, 61 => 0xa222110111387703050738012f030d790303030532384b010d0a040d03777c5e
  | 6, 62 => 0x130c4b010a13040302a405040da30301831103706f05047b05039738030d0372
  | 6, 63 => 0x57a03a6223d047e04036822134a6a3d6fa5226f010d0306010c030c40048b3d
  | 6, 64 => 0xe223d3d030e04641301226f0d7801030d78037b03038272a70f850304228238
  | 6, 65 => 0x114b000405014b4b1303226f010306130a0e0c0f222701010305134622030a02
  | 6, 66 => 0x3d380c0d0456010404017c110d040d20044b03040da803033d0104010d74030e
  | 6, 67 => 0x388301010d22030413220f01063d0c043d0416047622226f0d27050374050304
  | 6, 68 => 0x7a7f040303
  | 7, 0 => 0x220d0322807c0322037c030c220d3d860d8001220d700c6f0d2280700a223d86
  | 7, 1 => 0x7904222270032205220386030d220301227975220a0d2203030a0d036f050d03
  | 7, 2 => 0x22783d03220375220d0322800d79226f0c3d862201220d0d79030d220a030122
  | 7, 3 => 0x3d8603227b05050d033d0c0a017801222203222222030d033d0378040303043d
  | 7, 4 => 0xc7b2276017a057b227a030579050303767b030d76800c0303030d2222032203
  | 7, 5 => 0x52222037a22030322033d03220d7578030d0303030d0c04040d7a2205030d0d
  | 7, 6 => 0x7804224b04050d2282017a01030c2211030301224b1111227a7a030d797b4b04
  | 7, 7 => 0x47a0d037a032282114b3d030322227b0d781122221179054b1176030382010d
  | 7, 8 => 0x37a70222222760303220c227c040d047c0d0d7622032203032211860d4b6f01
  | 7, 9 => 0x4b110504034b0d0422702203228270220103110322034b7a030d037c4b03047b
  | 7, 10 => 0x2203226f75220303031103227503224b0c22226f7a03030d0d0d6f0382702203
  | 7, 11 => 0x304030522033d863d22030a01221101034b030a80227522032222040182227c
  | 8, 0 => 0x2222222222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 2 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 856 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 848 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 856 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)))) (range_split (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736))) (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848))))))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1620 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1616 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1620 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)))))) (range_split (range_split (range_split (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split z6_1056 (range_split z6_1072 z6_1088))) (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200))))) (range_split (range_split (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split z6_1264 (range_split z6_1280 z6_1296))) (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 z6_1408)))) (range_split (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split z6_1472 (range_split z6_1488 z6_1504))) (range_split (range_split z6_1520 (range_split z6_1536 z6_1552)) (range_split (range_split z6_1568 z6_1584) (range_split z6_1600 z6_1616)))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 446 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 446 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 10, 11)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (12433590627269060863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128616__k11_aux

theorem PEqualNP.Outside.V_meta_128616__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12433590627269060863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12433590627269060863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128616__k11_aux.upper, PEqualNP.Outside.V_meta_128616__k11_aux.lower⟩
