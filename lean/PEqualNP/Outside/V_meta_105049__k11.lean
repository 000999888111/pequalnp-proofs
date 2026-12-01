import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105049__k11_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffff8080c0c00000ffff8080c0c00000ffff8080c0c00000ffff8080c0c00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xffc0ffc0ffc0ffc0a000a000a000a000ffc0ffc0ffc0ffc0a000a000a000a000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xccccccccc0c0c0c08080808000000000ccccccccc0c0c0c08080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffa080e0c0a000ffffa080e0c0a000ffffa080e0c0a000ffffa080e0c0a000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffc0ffc0ffc0ffc0e0c0a000e0c0a000ffc0ffc0ffc0ffc0e0c0a000e0c0a000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffccffccffc0ffc0a080a080a000a000ffccffccffc0ffc0a080a080a000a000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffccccc0c0c0c0ffff8080c0c00000ffffccccc0c0c0c0ffff8080c0c00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffc0ffc0ffff0000c0c00000ffffffccffc0ffc0ffff0000c0c00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccffc0ffc0ffffa080e0c0a000ffffffccffc0ffc0ffffa080e0c0a000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 39), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (32, 48), (33, 49), (34, 50), (35, 39), (35, 51), (36, 52), (37, 39), (37, 53), (38, 39), (38, 54)]
def r1sG : List Nat := [6, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 32, 33, 34, 35, 35, 36, 37, 37, 38, 38]
def r2sG : List Nat := [22, 23, 39, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 48, 49, 50, 39, 51, 52, 39, 53, 39, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38564631352880, 20921375469590]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9bc4b34e
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0cc00cc00cc00ccff00ff00000000ff000000ff0000c000c000c000c0aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7ffc000007fe3000039b5996
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7ffeab95bffef48553bb5996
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_79
def pairsG : List (Nat × Nat) := [(5, 13), (6, 70), (7, 15), (7, 71), (8, 72), (9, 13), (9, 73), (10, 74), (11, 15), (11, 75), (12, 13), (12, 76), (14, 15), (14, 78), (64, 72), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (68, 70), (68, 76), (69, 71), (69, 77)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12, 14, 14, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69]
def r2sG : List Nat := [13, 70, 15, 71, 72, 13, 73, 74, 15, 75, 13, 76, 15, 78, 72, 73, 70, 74, 71, 75, 70, 76, 71, 77]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73714645732680, 12125821356045, 73697529251910]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00f0f0000000000000f0f0cccc000000000000ccccaaaa000000000000aaaaffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0f0f338ecc836dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafff5f53d2f5f338ecc976dffeada
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(6, 70), (7, 39), (7, 71), (34, 98), (35, 39), (35, 99), (37, 39), (38, 39), (38, 102), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (69, 71), (96, 98), (97, 99), (100, 102), (101, 103)]
def r1sG : List Nat := [6, 7, 7, 34, 35, 35, 37, 38, 38, 66, 66, 67, 67, 68, 69, 96, 97, 100, 101]
def r2sG : List Nat := [70, 39, 71, 98, 39, 99, 39, 39, 102, 70, 98, 71, 99, 70, 71, 98, 99, 102, 103]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [73697933615686, 73817722930786]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f8cc38e07efeac3b7fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x795facd7afffffeac7b7ff2d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 13), (6, 22), (7, 15), (7, 23), (7, 39), (9, 13), (11, 15), (12, 13), (14, 15), (14, 30), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (32, 48), (33, 49), (34, 50), (35, 39), (35, 51), (36, 52), (37, 39), (37, 45), (37, 53), (38, 39), (38, 54), (40, 56), (41, 45), (41, 57), (42, 58), (43, 47), (43, 59), (44, 45), (44, 60), (46, 47), (46, 62)]
def r1sG : List Nat := [5, 6, 7, 7, 7, 9, 11, 12, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 32, 33, 34, 35, 35, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46]
def r2sG : List Nat := [13, 22, 15, 23, 39, 13, 15, 13, 15, 30, 48, 49, 22, 50, 23, 51, 22, 52, 23, 29, 53, 56, 29, 57, 30, 58, 31, 59, 29, 30, 60, 48, 49, 50, 39, 51, 52, 39, 45, 53, 39, 54, 56, 45, 57, 58, 47, 59, 45, 60, 47, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [40772244543024, 50694221279254, 40879969930535, 7881718837287]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8052bc10
  | 6, 0 => 0xee12c54dd43a869fb91fed18b749d50ab03b1c5f9990e4093e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0cccccccccccccccc5555555555555555ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0
  | 0, 1 => 0xffffffff0f0f0f0f0f0f0f0f33333333333333330000ffff0000ffffaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x32768c643268b6432760643278a6427689643271864327656
  | 7, 0, 0 => 0x4327686
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf03f0701f039fce30e0f00f35ef2712f3233782fffff80000000000007ffffc00ffc007fe003e0c03000000031e000e0001c001d
  | 0, 1 => 0x7fffffff0fc0f8fe0fc6031cf1f0ff0ca1fffff800003ff0d8ed0cdcc87d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4bf4755f53ffce32e2f05f35ea2612e3233602fffffcab2ac10ab69bfffffe0affc407fe803e5c43242505535e549e4145c41fd
  | 0, 1 => 0x354d53ef0b40b8aa0ac0031cd1d0fa0ca154964000001f55d9ed1cdcc9fd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd27b3b9a
  | 6, 0 => 0xf61649e1c7c050a869904ec90b486ca2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_79

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 5, 13)] (by decide +kernel) (by decide +kernel) low_103

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 22), (6, 70), (7, 23), (7, 39), (7, 71), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (32, 48), (33, 49), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 52), (37, 39), (37, 53), (38, 39), (38, 54), (38, 102), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (69, 71), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 117)]
def r1sG : List Nat := [6, 6, 7, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 32, 33, 34, 34, 35, 35, 35, 36, 37, 37, 38, 38, 38, 66, 66, 67, 67, 68, 69, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [22, 70, 23, 39, 71, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 48, 49, 50, 98, 39, 51, 99, 52, 39, 53, 39, 54, 102, 70, 98, 71, 99, 70, 71, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117, 98, 112, 99, 113, 102, 116, 103, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [8053653463622, 111415866627632, 111408584208482, 90323282237232]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5eda32f29e1bfe3c064bfc8914c026c32467828751b195de414650098
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a0aa00aa0000000000aa00aa00000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00cc880088008800880088008800880088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff550055005500550055005500550055c000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5429d064329c065432b06542a9065439806543270654326065432106
  | 7, 0, 0 => 0x5432906
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0c020180601ccc00001b90000ff0000fff800000ffc00007fe0f0f030fc0781f000f0fe3e079f000c0c038061cffffff0000000
  | 0, 1 => 0xf0fcf03f87e000ffff0007fff333353e4699a3000000e00001fccccac1b9665cfff0f01c1f860
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0c424388621ccc88883b94448ffaacafffd568aaffc0553ffe5f0f535fc87a9f555f3febe2f9f444c2c2b8261cffffff8240012
  | 0, 1 => 0xf0aca03785600055350002a97333353c4699a3505535e882a9fccccac3b9665caaa0c0141d060
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xda3287cc
  | 6, 0 => 0xffe0a4e0ff3818ebd3ddc9708074a8a066c2c4d164980b295b711ee3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x2a55
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 22), (6, 70), (8, 72), (10, 74), (12, 76), (14, 30), (14, 78), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (34, 50), (34, 98), (36, 52), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (64, 72), (66, 70), (66, 74), (66, 98), (68, 70), (68, 76), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 6, 8, 10, 12, 14, 14, 16, 18, 18, 20, 20, 24, 24, 26, 26, 26, 28, 28, 28, 32, 34, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 64, 66, 66, 66, 68, 68, 80, 80, 82, 82, 82, 84, 84, 84, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [22, 70, 72, 74, 76, 30, 78, 48, 22, 50, 22, 52, 56, 88, 30, 58, 90, 30, 60, 92, 48, 50, 98, 52, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 72, 70, 74, 98, 70, 76, 88, 112, 86, 90, 114, 86, 92, 116, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [30985576394774, 90357959641158]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc000fffc000000ff00000fff8000000ff03fc1f38e0c3c38e0c730070eccd870dafffffc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe488fffd26a024ff0155bfffa149265ff03fc1f38e4cbc38e4d7324f1eccd8f1dafffffeaa49205e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 13), (6, 22), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 72), (9, 13), (9, 73), (10, 74), (11, 15), (11, 75), (12, 13), (12, 76), (14, 15), (14, 30), (14, 78), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 30), (28, 60), (28, 92), (32, 48), (33, 49), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 52), (37, 39), (37, 45), (37, 53), (38, 39), (38, 54), (38, 102), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (64, 72), (65, 73), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (69, 71), (69, 77), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12, 14, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 32, 33, 34, 34, 35, 35, 35, 36, 37, 37, 37, 38, 38, 38, 40, 40, 41, 41, 41, 42, 42, 43, 43, 43, 44, 44, 44, 46, 46, 46, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [13, 22, 70, 15, 23, 39, 71, 72, 13, 73, 74, 15, 75, 13, 76, 15, 30, 78, 48, 49, 22, 50, 23, 51, 22, 52, 23, 29, 53, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 29, 30, 60, 92, 48, 49, 50, 98, 39, 51, 99, 52, 39, 45, 53, 39, 54, 102, 56, 104, 45, 57, 105, 58, 106, 47, 59, 107, 45, 60, 108, 47, 62, 110, 72, 73, 70, 74, 98, 71, 75, 99, 70, 76, 71, 77, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x3ffffffffffffffffffffffffffff
def pool6G : List Nat := [91375551253832, 111248714108199, 90323282237232, 50694221410838, 111408584208482, 7894620516391, 93657755955222, 93575849658637, 91457488046150, 111236756280845, 91444606414946, 91457488031046, 111235480030536, 91457155632456, 8053788773654, 91457487456326]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 43
  | 7 => 545
  | 8 => 590
  | 9 => 46
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x16b4a98c
  | 6, 0 => 0xfed3f6a6e9fe5fe9d4ce59d2d0d793afc7870dcfc405e489c001035daf2bfcb8adf4fb33aa766772a7cae9f7a45e44a2a1abe264964cad37907e80cf8cf978fa87a639c682fa8e6d82a98d307b467f58789afcba78139d2268a2d51c63bcad995f80e3455e0cd01e5911aa1d58b976ee4a219f0045b1fc5144a28a86400c50743e2adf183c0e5eb42c0753bf286543fe23f11ceb155a76d20e3c5db90e0882450aa5042409418e9d00e4b97b
  | 7, 0 => 0x1b61e0a31aa030a61a1ea21819a3723619352012191b9f8b1911519b18fbb2ae1874ded01813dd1217c4581e177ee560173fb09716d9da46166030cc1403919013e7346713a9910b138e48961360813613563346135606d1134c178f133bc21e12373fbc122445001105c6a51101aadf0e9ae28d0e150fb00d7c32a80d3721ed0ccb350e0c6403fc0c51f0e90bdd0f760bda75390b54e87e0b4507a70b2abbb60a8a9ccb0a35e04f09380fd40926aba608ec05ad08c5f60d089a90f1080ed280077c03980778739c06cc0a2206ad35a00693111506795472065e0f1504cf7e760453a7160346024902af43b601db1826014f167100f0ae5d00ef0bbb006590fa
  | 7, 1 => 0x347febe2341521d832d58a5b328181fc32607e9c321b92e73204fa4d31ddb2e431d426d331b8a78d3164e7e830ea050630e893b3301b0d462fa77c282f704c042f3b37e52ea2529b2e2af0ab2e17c79a2df7d7e62dcef4e22d3c4e342d2d646f2d0d35552cc663a72c8ec7e42c76e7bc2c0bc31d2be875e42bc41b672b4459db2b2ee6b12a9d14172a7f57d22a7509e229689b07293bf0c228e73446287b3a1627db75e526bde4b62650a4c825efbf83254d36b0252081eb2457c97323daaaca2304fb0d22ee679722bed4602290d0282210902221fdaa3a217b987020eef905205b4efb1fa05fb21f48da541cfaceec1cd9d5571c5e9a9f1c1b4f211bf30c73
  | 7, 2 => 0x556012295473a4ae54357bce53da855c530eabba52fbda2752ab4345522f72ed51bceae650163bdf501371764f9b58fd4f56601e4f3dc68f4e9035b54e50438c4daf738d4dabed604d9065bf4cafc42b4c9f72924c4d22944c24f2014c1affd44ba9c4c84b4903c74b453a6c4abd17144991c11b4982a83a495d7fa148471d1647d3edab446036eb43c02be1428bfec1424d1e514211d0224201beb64131d7c840c821be4062af31405f465d3f0ca2f23e4b1ee13e06d4c33d6763583c74cccf3c1464d73bcbb1963bb55a9d3bac22e33b56b80b39cae2fd37ccf38237c2a5923798d139379404a13760f952367e9fd23675ac15364a85543610934135e429ae
  | 7, 3 => 0x7b4e4f277b34023b7a38b05679f6d08479bc33b479a21aeb7907e91678c3b67878804a3378273e62768856e27675243f763e52c0759330d27570c6d27550630f750cc31e74262cd673b1a87a7318b350727926fc722e46e571d4fb0670abd6ca708c04e0708b20646f09a3396e295eb96def1a866a8fa54c69fa57be6998238367f50e076782860066ae447a657a267a6566451d64e7d4c5647e4f74644ac553640b0b2163e67dd562d1bbfe62a1485e61c4ca0961a561285ef28c9d5e0501665ded0e415d448e255c09abb45bff5dc45ae63bb05a7d058d5a25d20558fc3f3e57efe95c57896fd057070c4f569c25a2564a25305627727b55d15a34556ef3b3
  | 7, 4 => 0xa3120dc9a2d4b0bba27a91eba13bc272a1237dda9f365de99ef5815a9e9ddfd89d45d37e9d1992669cc42ee09c54ffba9c542b6c9a552cae99ffa31e993a63059830fdd897bb0c7997047a5c96c5f82596bb734196416d52957fab219539aad993dbdd189113a2ba90faa97290864efd9079741d8ff38e718ff1716e8fd751e68df3f5888deb1aab8c29a43b8bfecba98abe55c8896d434e88f3d1a288d88a2d884a06e7881f9cfd875bae16874670d2868e90528530b54b84b54a5f83d55b4e834dc4028338b34d82f8a7a782af60f180b06233808509f280761e00806bd0107f7740317e1641fe7e09bf007d814a4c7d16a8c67cf010357c674eb07bf5e21c
  | 7, 5 => 0xbd816734bd67066dbd5007a4bd3adb21bd2f0dafbcaeb2babc041709bae5d9d9ba9cd7cbba7e2584b9b0e6b0b94fde4eb9012b50b8d0c4b4b89a4bd5b7ae08a2b7abe818b7a1f54db6a0808bb69bac16b57cd63cb57b861fb55bb435b398956eb2df2d80b2de4f3db2a1d77eb28eac9cb11e3baaaff5525cafdf39f1afc067caafa095e0af7c2f46af2ac814af24759caec2a81dad861ba3acf8b329acc4bd5cac523555ac1622fbac0bd50bac013418abf99103abe451f8ab15b541aafa63baa9beef19a9be5ca7a84c7657a7df69cca7a52599a748a444a70ff54ba6c8dad4a6971700a5ecd2b1a5ea3998a5df2d46a5b70c88a49e2640a454e127a445b05f
  | 7, 6 => 0xd72631afd6cf9d79d67b275fd65b3f0fd654ba97d5d00441d53a5323d4ce59d2d4a68fd9d42cda16d41b73c1d40d082cd2f4a8c9d2f06e18d25b7666d258d557d2270463d1817556d17678aed12290dfd0563805d02833bacfc1de9bcf8fac33cf007eb0ce30afc8ce143b7dcdb5eb8acd97494dcd679067cc9c318dcb761153cb214f4fcb03894ccae51e18ca0578e5c9f06b21c9a99984c97b1a82c952a32ec945605bc8677298c85c2247c81a5adfc7b683f0c639282cc637b3b9c56630fac47e3942c3a53f24c32d2581c2dfd697c1e6d52bc19019f2c18604b2c16ce0f6c1609695c11c134cc07bc497bfee87bcbf83f7c1be86551cbdaa96bcbda6d551
  | 7, 7 => 0xf11ab34ef0c94cbff0befecfee3e41afedb1d2a7ed3c9defecfd6279ecd489f7ec953893eb8d1f50ead446bdeab87239ea86bbdde9d2a346e84f7ceae7e1bd1ee73c13c8e6750898e5cf861ae5abbc3ae4cb9d88e4b5c37de4b06ecde4ae07dde42b15fce3fe676ce3e02e5be3d9d697e3aa4360e2e25028e24d3f82e2269ec9e21090ece16b748fe1366727e123dac1e0cbc117e07ee5e7e05786c3e02ea024df2502f8df0df2f6dd749ccbdd6ea5dadd5737c6dd4ce9d6dd4a099fdd0386cadc8abbcedc8733d7dc3e8f5edc185a64db8b9fa6daf1cd85da4d867dda208f12d969bdaed92f797bd9245769d8c02ba6d8ab8c6dd84fb49bd81694bbd74b9fcc
  | 7, 8 => 0xffef333fffd52eb8ff0e5f39fed01455fe9edf05fe9888c1fe52d258fe2600bafd5d2f32fd1ec5d8fccf5712fb480962fb3c0fc5fb33ed66f9b23920f9a492cff9573119f95093e6f8b68fc1f8b26794f7aedcd5f75ce064f6f0e634f6c7e8b2f6819ca5f6650233f55daa45f4f61812f4e3d6c4f264f621f25056e8f1cc1a80f16413b5
  | 8, 0 => 0x19056fde18d249fc1795e89715ecdf7b1526407d14e4c63813b9b29913a62290137f559c13741cbf13172ba712afea60127e0843120d0f3e12034bf411f56dd811aa665d10cf47f7105fae6e100673930fd78a7a0fccaf800fc3b1df0f3ad1d20f0eb80d0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60c96cc030c773f860c5d09e50c51f0e90c0d30c80ab35a530a7b81a90a6e173a0a39349c0a332f5109d68ccf08f35af2089092cb0833f081074f616d074f5184072f7f9a069910f8068a02260650719205dedabf04e2615e04d9263804c063540449746d03b7b653039fa6b502c61e3b02aad2c5029f3d03012c952500ddf2a30028e6e600274461
  | 8, 1 => 0x32f7a62632ebe777321af598320ae77e31a90883316461b030f8a76830be63352ee480802ecb0af82e5e87332e5ad0f42e4d59812d9c2f0a2d85324f2d5eedfb2cfa0dc62c54b4db2b7606152b1fd4852adb030f2a7f57d22a709c152a4383fa29ea602029cf964b29bd37e22946da27292cd5a027b71d74277001772629e4ba2617efd525eb3ab6254a64ef25050bbd24582c842406283b23771c992337f35b22a83ace224ab5592240676921fceae3216a7a5e20fe59dd20d44a15209f677720413c611f598dcd1f3737ef1dedaf2f1d29cf891cf51ab41c92f1f71c4f9d401c429a3b1b7a5e6c1b5837d81b23c1681afe2ed51ac0a6871a69146e19adf713
  | 8, 2 => 0x4c976bcf4c3413564c197ce34beff0934b8bd0864b7de2204b68370a4a3e12424982a83a4979bcf2493fdda947aa8650479eb2bf4729fcca4719203d46710d20460f732745c7f056454ab35b44fac76444a1f9124424224d43ef3faf431145a442a96605425359964210a9cf416b83fa4129e34b4127055140fbaa5140bb7374404f1c0b404bf1993ee651823e95daab3dd5d1c13d5b38783d4653de3d4090303cecc7523ceb48163c5a87423c5548163b20111c3ac240543a93fdb63a5d6d8d39def1f939b5888338e13390379bce5137839df33758d8c136b8da2f3665029135d682b2351f28e7351a71ab3517af4534fa3e953415ef49333debc03320e7c3
  | 8, 3 => 0x6b6945db6aef6af06ae51d006aad1ab56a49ed7c69982383689a8b93686b79bd67fd978d67c383356684927765a3f96a650d0185640b0b2163edca6b63e72fb762e4a8246256236e61c4ca0961aab76f616e6cfb61437d3a611f4c9560de9ed7606bdc575fe8db155faa0f485f42f66a5f0aed525f0070025efc72495ec4e5225e76f40d5e46c38d5e10b92b5df314645cf92bd15c99a7b05c5e68305c4f4d0e5c2d31435c09abb45b642e405b104e755abc8ed05a718fc25a3189ca58afec95582c6ced57071c385627727b55ca6f1f54b439e852f4ce4052c743405288adbf4fd860234f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984d8b8bdc4d1f0d0a
  | 8, 4 => 0x80f8674380bf2f2980761e008059a252800a23d07fd0a08c7fb76cb07f07cb617eb1fcf27e439ce07e29734e7ddf8e827dbe67387d7af2fe7cc55b347c6652a27c64df8a7be06ce07b6994847b4f81ea7b34b1e67b0689127b0410d47a7d51517a4f05177a4dbe1a7a4a86af79eed83c79eac4a4796de2c777e7dc9d77a9b5ef7761408c7703944875ae762f75a33844757c98e975799391756a51b37433b9e773f5bfea73f2d57473ed845973c806ee739aba4d72f0848b72973ea3723112c2722f1a6070c409cc709f29e0706ee5426ece9a516ecdba586e99fac66def1a866ddf9bf86dc9ac696ccba2d86ca5b7746c6fb5386c3fb0cc6c2af9786bd100ab
  | 8, 5 => 0x9d7dd3be9d5b548d9d4346a79d1ccf2c9c2db8489af4a6149a24df759a1ae87b99f3538199e605dd99a889eb9980045f99601a5b98a02c33988a940b971b78fa971576b39579d74f95244d0694f64d1293ef512a93ed392e92e0a5cc925f47ca924c0e44916cbbed90bdf752903fd50c9016997d8f7e85b78e158a828d9f7cfb8d8d8c8c8bf9ac1f8bf8ef468bd5dd3d8b46ae338af104c38abc432d89b41fc0896c9c9e891d8b73890870db88f3d1a288d9bf08878f7c0086b3f4e8869920c38679d8ee863e8dca85e9baae85a5fba6848e733984833e2e845f52cd84554d6183eba4b28379858d834f78638338b34d8319792382bdd06b82912c5381609163
  | 8, 6 => 0xba0fad65b9344ae2b917cd8fb8a6039ab87c35b6b7f3667ab7304f88b6e81122b6ad522db63c66bbb5f3d32ab4bc9425b398956eb30751c1b2eae545b2840b19b0def860b0ba412eafe6373aafb0ccd5af3dcd76af18598aaedf1bd4ae13f666ada8e087ac905a35ac857047ac6a2aeaac4113c9ac0707d9ac040c56ac03c689ab623f55aaab0016a9dcb0daa90a9eb1a850758ba8249728a7d6ccb2a7a52599a787170ba7325707a5e1048ba5b90342a53e5d47a4219285a390573ea2dc573ea22ad984a1f93924a1893cd7a1798e48a1227608a11191f4a0580e3aa01ea3699fe86e8d9fdffdca9f7083209f665d639ed6f20d9ea809f79e6b37349d88b8ae
  | 8, 7 => 0xdac79d07da3e4308d9d02d79d980a4dad92f797bd76b586dd7575791d744e4e4d70629ebd6d9413cd5a17579d57b2f68d56e1b5dd46d5c29d4029aa7d3803890d3360f72d303e22ad2cc32a8d258d557d0a04b2ccf7e006acf2bfc21ce91bfbfcd221a8ccd087d4bcbf8a2e1cbc2a3a1cb9ed109cb4cccc0cb10881bcaea6e3dcaa8a944c963e4c0c95ae30ec949d226c88e04d1c85c2247c7b2b977c78ef939c5abd254c56e85b2c4c3a943c4724e40c3cac511c3c94e1ec3a8c66bc35c2706c31a71ffc23db30dc1c961a3c188a4c0c01f313fbffa6377bf043721be9151c1be447e4cbe33af47be137c31bceb6dddba7e2584ba6412eaba5dd02cba193071
  | 8, 8 => 0xfbb07c3ffb7f6cb6fb443382fad91c3efa7fc083fa3b72c5f9cf5244f886cad6f7705476f5fca222f5d284e5f52ca743f4d26aa8f4a87c20f3f7ad9df3481209f2d80fa1f2d2750bf2cdd8a2f2721ab8f1b3c92ff1551f9cf11ca230f0fd7c3cf0fa02bdf0c94cbfefced22eef8f5aa1ef463ff4ee936416ee5c5056ee4e9137ee18f3a5ed407379ec02065ceb9a0147e9c11186e98519f3e955a311e815afe5e81538b7e7b46f4be7484ecae682d354e646e807e60659a2e5b9d19ce5439b84e4f1973be4ee52bee24d3f82e231d891e1e9a166e1daa23be19a597ce18cd7c5e145aa89dfdbee33df333469deea97d0ded08536ddcd7784dd2676c2db9cc1d4
  | 8, 9 => 0xff1600c5feb4916afe9888c1fe2600bafe1aa226fdcbb131fd6648a9fcfd74c7fcd07d12fc53be82fc519ce6fc481500fbd7cab9fbb7c077
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e77085e9baae7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c136c21e2330be63352efa42272a92cbe4227957f71b37b025120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cccccccccccccccc8888888888888888ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ffff0000ffccffccff00ff00ffccffccff00ff00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00aa00aa00aa00aa00e0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0ccccccccccccccccccccccccccccccccccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffff00000000ffffffff00000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000fffffffffffffffffcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a500ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffa0a0a0a0a0a0a0a0ffffcccc00000000ffffcccc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 3 => 0xffff0000f0f00000ffff0000f0f00000aaaaaaaa55555555aaaaaaaa555555555f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffffffff00000000fffffffffffffffff0f00000f0f00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 4 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0f0000ffff0000ffff0000ffff0000ffffccccccccc8c8c8c8ccccccccc8c8c8c8cccccccc00000000cccccccc00000000cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0e0e0a0a0e0e0a0a0
  | 0, 5 => 0x99999999999999999999999999999999cccccccccccccccccccc8888cccc8888c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffccffccffccffcc0000000000000000333333333f3f3f3f333333333f3f3f3f00000000ffffffff00000000ffffffffcccccccccccccccccccc0000cccc0000
  | 0, 6 => 0xff00ff00ff00ff00f000f000f000f00088888888888888888888888888888888ff00ff00ff00ff00a000a000a000a000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaa5555aaaa5555aaaa5555aaaa5555ffccffccff00ff00aa88aa88aa00aa00ccccccccccccccccc8c8c8c8c8c8c8c8cccccccc33333333cccccccc33333333
  | 0, 7 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aa88aa88aa88aa88aa88aa88aa88aa88000000000000000055555555555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fafafafafafafafafafafafafafafafaf33333333333333333333333333333333aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 0, 8 => 0xffffffffffffffffffff000000000000fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaff00ff00ff00ff00ff55ff55ff55ff55ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 9 => 0xffffffffffffffffffff0000ffff0000aa88aa88aa00aa00aa88aa88aa00aa00555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc1111555511115555111155551111555500000000000000005f5f5f5f5f5f5f5feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffffaaaaaaaaaaaa
  | 0, 10 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb2222222222222222222222222222222200ff00ff00ff00ff00aa00aa00aa00aafff0fff0fff0fff0aaa0aaa0aaa0aaa0ececececececececececececececececfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 11 => 0xffff0000cccc0000ffff0000cccc0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa000055555555555555555555555555555555aaaaaaaa00000000aaaaaaaa00000000
  | 0, 12 => 0xffffffffaaaaaaaaffffffffaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a805050505050505050505050505050505afafaaaaafafaaaaafafaaaaafafaaaaffffffffccccccccffffffffcccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa0000000000000000ffccffccffccffccffffffffffffffffaa88aa88aa88aa88
  | 0, 13 => 0xccccccccccccccccccc0ccc0ccc0ccc0ffffffffffffffffaaa0aaa0aaa0aaa0fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
  | 0, 14 => 0x50505050505050505050505050505050ffffffffffffffff555555555555555533333333333333333030303030303030ffccffccffccffccffccffccffccffccffff333333333333ffff3333333333330f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f1111111111111111111111111111111155555555505050505555555550505050
  | 0, 15 => 0x30303030303030303030303030303035555555555005500555555555500550000005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffccccffffccccffffccccffffccccccccccccccccccccccccccccc0c0c0c01f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 1, 0 => 0xcccccccccc00cc00cccccccccc00cc00f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccccc0c0ccccccccccccc0c0ffff0000ffff0f0fffff0000ffff0f0fffffffffffffffffeeeeaaaaeeeeaaaaffffffffffffffff0033003300330033f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
  | 1, 1 => 0xffffcccc00000000ffffccccf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0ffffffffffafafafafffffffffafafafaffffccccccccccccffffcccccccccccccccc0000cccc0000cccc0000cccc000000003333000033330000333300003333ffffffff0f0f0f0fffffffff0f0f0f0f
  | 1, 2 => 0xffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffaaaaa0a0aaaaa0a0afafafafaaaaaaaaafafafafaaaaaaaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000cfcfcccccfcfcccccfcfcccccfcfccccaaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 3 => 0x33333333333300003333333333333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffff00000000aaaaaaaa0000000000000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0505050505050505000000f0f00000f0f00000f0f00000f0fffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000
  | 1, 4 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffffffffffffffffffaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0fafafafafafafafafafafafafafafafaffff0000ffff3333ffff0000ffff3333ffffffff33333333ffffffff33333333333333330000000033333333000000000000ffff0000f0f00000ffff0000f0f0
  | 1, 5 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cfffffffff0f0f0f0aaaaaaaaa0a0a0a0000000000f0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaafaaafaaafaaafaaafaaafaaafaaaf00000000000000000000ffffffffffff
  | 1, 6 => 0xffffffffffffffffaaaaaaaaa0a0a0a0ccccccccccc0ccc0ccccccccccc0ccc0ffffffffffffffffafafafafafafafafcccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeffffffffffffffff5050505050505050
  | 1, 7 => 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0cccccccccccccccccfcfcfcfcfcfcfcff0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0000000005555555500000000555555555544554455445544554455445544554455555555555555555050505050505050ececa0a0ececa0a0ececa0a0ececa0a0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 1, 8 => 0xffffffffffffffffa8a8a8a8a8a8a8a800005555555555550000555555555555ffffffffffffffffffffaaaaffffaaaa0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffffffffffffeeeeeeeeeeeeeeeeccccccccccccccccccccc0c0ccccc0c0fffffffffffffffff0f0f0f00000000000000000000000005050505050505050
  | 1, 9 => 0xffccffccffccffccaa88aa88aa88aa8833333333333333333f3f3f3f3f3f3f3fffffffffffffffffaaaaaaaaaa00aa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aabbaabbaabbaabbaabbaabbaabbaabbfffffffffffffffffafafafafafafafaff00ff00ff00ff00ff0fff0fff0fff0f0f0f0f0f000000000f0f0f0f00000000
  | 1, 10 => 0xffffffff00003333ffffffff00003333a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2000000003333333300000000333333330033003300ff00ff0033003300ff00ff5555505055555050555550505555505054545454545454545454545454545454ffffffffffffffffff00ff00ff00ff00a080a080a080a080a080a080a080a080
  | 1, 11 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fcccccccccccccccccccccccccccc0000aaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff0000aaaa0000aaaa0000
  | 1, 12 => 0xff00ff00ff00ff00f000f000f000f0cccc8888cccc8888cccc8888cccc8888ffffffffff00ff00ffffffffff00ff00ffff0f0f0f0f0f0fffff0f0f0f0f0f0faaaaaaaaaaffaaffaaaaaaaaaaffaafff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033333333303030303333333330303030f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 1, 13 => 0xeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa00000000cccccccc00000000ccccccccff33ff33ff33ff33ff33ff33ff33ff33ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 14 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccffffffffffffffff333333333333333300000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000
  | 1, 15 => 0xffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffc0c0c0c0c0c0c0c0ffffa0a0ffffa0a0ffffa0a0ffffa0a0000f000f000f000f000f000f000f000ffff0fff0fff0fff0fff0fff0fff0fff0f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 0 => 0xfffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffeeffeeffeeffeeffeeffeeffeeffee00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f044444444444444444444444444444444ffffffffffffffffffaaffaaffaaffaa
  | 2, 1 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cc88cc88cc88cc88cc88cc88cc88cc88ffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff
  | 2, 2 => 0xffffff00ffffff00ffffff00ffffff00ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fcfcfcfcccccccccfcfcfcfcccccccccffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333
  | 2, 3 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffcccc0000cccc000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccffffffffffffffffccccccccccccccccfffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 2, 4 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c00000000000ff00ff0000000000ff00fffffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfc
  | 2, 5 => 0xffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 6 => 0xcccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeef0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc
  | 2, 7 => 0x55555555000000005555555500000000fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fafaaaaafafaaaaafafaaaaafafaaaaafffafffafffafffafffafffafffafffacccccccc88888888cccccccc88888888fffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0
  | 2, 8 => 0xffffffffffffffffffffffffccccccccffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x2006070e01400c000181c360b0b8018081a0181c1601003800100303864161860001006020705c00c000b020060705005800080181c201500300010030382c2800600020060a0084c00c000400c0e0a09001808080181c1612003800220303840020060003c060e0583400c000400c0e0c05801800080181c14090030001003038180a006
  | 6, 0, 1 => 0x200607008a800c000181c1401148018001103838501700300010030385c4e006000200e260585c00c000400c0e0a0c00180008038280225003000100303890020060001006071180400c000401c1c220b801800080f81c1618003000100303884161260002006071002c00c000407c0e0a008018000303838161e0030001003038283a006
  | 6, 0, 2 => 0x401c1c0b19801800080180820010030001003038280200600020060e058c800c000400c0e310c001800030383860170030001003038385e00600020060e1703400c000400c0e2d0b80180008018b0160d003000100303840022b6
  | 7, 0, 0 => 0x2006070587476007000200607071081600700020060705840120070002006410702c800070000c0e0e058fc52007000581003038f8161770002006071f02c7a007000200607058f076007000200e0e058e84a00700020060e0b8347200700020060e058e0260070000c1c370585c520070002006070302c6c00700020060e058046a007000200e0e0585c4a2b70002006071a02c02007
  | 7, 0, 1 => 0x44060e0585c260070002006020702c9c0070002006070585c760070002006020702c020070002006070702c9a007000200e0e0585c980070002006070702c960070002006070702c94007000200e0e058f04a007000200e171c8ec4a0070000c0e0e248d8520070002090032381c1c0b70004406070705c72007000200607230282e0070002006070702c8a007001100607218282e007
  | 7, 0, 2 => 0x20060e059601a0070002006070715cac00700020060e0585caa007000200607200e47600700020060b2003476007000200602070402e0070002006070702ca80070002006072984002007000200e520805c4a0070002006071602c2e00700020060705944020070005806070702c022970005810500181c1c0b70002016171d84c4a007000209e030383816127000200e0e058744a007
  | 7, 0, 3 => 0x2006072904080007000200607059787600700020b60303818160070002006072e85cb800700020b6070596876007000200e0e200e44a007000201c0b200344a0070d0200607058400200800058100303838163870011010030380472007000200e060585c4a0070011010030382c2400700020060b200ec26007000200607070b82e0070000c0e0b2c8ec520070002006071f02c02007
  | 7, 0, 4 => 0xc0e0e058e8520070018c06071185c760070002006073102c7600700058220303838161770002006070800472007000200661038381617700020060705840240070002006070302c80007000200e0e059784a0070000c0e0e0585c522b70002006070702cc0007000201c0b2004c4a007000200607070f47200700020be070585c760070001c1c0b2c894520070011010030580426007
  | 7, 0, 5 => 0x2006073505c760070019c060e0596026007000200607070047200700020060e05834020070002006073482c2e0070000c0e0e058f0520070000c0e171c8ec520070002006470382c2e3b700020d00303838160070019c06070716072007000200607059987600700020060b080042600700020060705804ca0070011006072182c8000700020060705990760070005810070585c76257
  | 7, 0, 6 => 0x20e603038382e0070001c1c171c894520070002006070585ce4007000200607071a812007000200607070d8e20070002006070702ce0007000200607071bc2e0070002006070702cdc0070003c06070702c800070000c16171d84c52007000200637058402e00700020da073602cd6007000200e0e059984a0070000c0e0e0587452007000203e070702cb200700020be070702c80007
  | 7, 0, 7 => 0x200e0e05968fa0070002006073e05cf600700020f40303840020070003816170989452007000200607071e42e0070002006070585cf0007000200607071dc72007000200607059d8760070018c06070708c800070005888080181c16017000200e0b008ec4a007000200e0e3505c4a0070000c0e520805c520070004406070702c020070002006070705cea007000200674038182e007
  | 7, 0, 8 => 0x2006070805cfe007000200e0e058604a0070005810030382c200170000c1c0b2004c5200700020060707028b2007000203e070702c700070000c0e0e200e4520070000c1c0b2003452007000200e0e059d84a007000440607070402e007000200647038381640700058100303838163d70000c0e060585c520070002006070702cfc007000200607058607600700020060e059dc26007
  | 7, 0, 9 => 0x2006410702c7800700020060e2c8e426007000200607072142e0070005806070585c762970002108070702c2e007000200607248186c0070002006070720c160070002006070702c2e8270002006074082c2e00700058ce03038381658700020da073602c800070000c0e0e0597852007000203e070705c72007000200607070c42e0070002006020585c760070002006070720016007
  | 7, 0, 10 => 0x20a0030382c760070023010030382c0200700021160303838b2007000200e0e4505d120070011010030382c3a0070002006020702c800070022010030382c020070002006740721c2e0070005810030383816777000200e3e0585c4a00700020060e058346c0070000c0e0e05998520070002006074302c2e00700020060705964760070002006070702870007000580e0e0585c4a297
  | 7, 0, 11 => 0x200607071240a0070002006071f02c800070000c0e0e0585d1e00700020060e1b9a82e00700110101f0382c020070002006074702cb20070002006070585d1a00700020060b1d0ec2600700020060e0505c260070000c0e0b008ec5200700020060e058486a0070000c0e0e3505c520070002006410702c2e007000200e0e059644a00700020060711840020070002006071d0e476007
  | 7, 0, 12 => 0x2006070702c2a007000200e0e058e04a0070002006070b8e47600700020060b0b8347600700020060e059ac260070000c0e0e058605200700058100303838b23970002006074885c7600700058101f0383816177000200607058e076007000200607071ac72007000200607058403a0070000c0e0e059d8520070002006070702c740070001c1c0b00894520070002006070702d20007
  | 7, 0, 13 => 0x5810030382c743b700058100303838141770002006070702d2c007000203e070702c0200700020060705a547600700020f40707228b20070002006074a02c2e00700020060e058340a007000200607290402e0070002126070705d2400700020060e05824260070011010030382802007000200e0e0b8e44a0070004406070585c7600700020060707024720070005810030702cb2137
  | 7, 0, 14 => 0x20060707028020070000c0e0b008a5380070002006070702d36007000200e6c0585d34007000200607070641640700020060e1b82cb2007000200e0b200ec4a00700058100303838166b70005810030705c721370004406070702c800070206806070702c2e0080026530070702cb20070000c0e0e0596452007000212e030702cb20070000c0e3e0585c520070002006070302c2e007
  | 7, 0, 15 => 0x200e0e058f44a0070011010030382c300070002006073e02c020070028806070705d4200700058108b0181c1c1770002006070704872007000200e0e0585d400070002006070e02c800070002006070705d3e0070002006072905d3c007001101007058044a00700020060e05a741a0070002006070702cec3c7000200607058f47600700020060705840cc00700020060705804b8007
  | 7, 1, 0 => 0x29806070702d3a0070002006070580476007000214a030382cb200700020060752004720070026530070705c72007000200e0b080044a0070000c0e0e0b8e4520070000c1c0b0b834520070019c0607059607600700020060e008e42600700020060729040cc00700020060e0584826007000212e030705c72007000449e070702c2e0070002146070702c2e0070000c0e0e058e052007
  | 7, 1, 1 => 0x2006075582c2e0070002006075502c2e0070002006070505c020070002006071f02c2e2b7000200607059dc76007000200607070fc72007000200e0e058044a007000203e07070282e0070002006070702d520070002006070702c2ea870001c16171d8945200700021160303838020070002006a40580426007000200607058403000700020060e1b85c72007000200607058e94e007
  | 7, 1, 2 => 0x20067403840020070005810030702c02137000203e070585c760070002006070702d5c00700058109701838161770001c1c0b2009452007000214a030385c720070011006070580452007000581003038380239700058107a03839141770000c0e430585d5a0070000c0e0b200ec52007000200e0e059dc4a0070002006070702cb22b700020060e248d8260070002006070702d58007
  | 7, 1, 3 => 0x58100303838163f7000201c0b2c84c4a0070002006070705c722b700020060729040b200700020060705ac4760070000c0e0b0800452007000200e0e2c8e44a00700020f40707228020070002006070702d6000700020060b2c8ec260070002006070585d5e007000200607298402e00700058100303a901601700059329803838161770000c0e0e058f4520070002006072c8e476007
  | 7, 1, 4 => 0x2006070702d6e00700020060e058e826007000200607072d82e0070026530070702c020070000c0e0e0580452007000200607058053800700020060705ad4760070002006070302cb20070002006070505c76007000200607072d02e007000203e070702c80007000200607070e87200700058100303838923670001006070708c2e0070002166070585d64007000212e030702c02007
  | 7, 1, 5 => 0x2006171c8ec260070002006070702d740070000c0e0e059dc520070005810a50181c1617700020060707074720070006810030383816127000200607072e416007000200e0b1d0ec4a007000200e0e0505c4a007000200607070f07200700020060e0583478007000200607070902e0070002006073602c3000700020060e1b82c020070002006075c02c020070011006072182cb2007
  | 7, 1, 6 => 0x20060705824760070002006520805c26007000200607072f82e007000200607072f4160070002006070702880007000200e0e059ac4a007000201c171c84c4a0070002006070705c720070005810030382cb23b70000c0e0e059617800700020060e05874260070002006075c0402e00700020be070702cb200700020060e058f0260070002006070702d76007000200607059ac76007
  | 7, 1, 7 => 0x11006072185c72007000200e0e058244a0070002006070702d8000700020064703838165970002006060585c26007000214a030382c020070002006070702c7a2b700020f407070a02e00700020060e2003472007000200e0b0b8ec4a007000214a030382d7e0070002006070305c720070011006072182c700070002116030385c760070005810070702cb22570018c06070708cb2007
  | 7, 1, 8 => 0x2006070702d8c00700020be070705c72007000218a030702c1a0070002006070585d8800700020060707178720070002006070730c0a0070000c1c0b2c84c520070002006070e02c2e0070011006430585c26007000200607073082e00700020b6070716872007000200607071a8b200700058100303838163a700020060e200e42600700020060707304164070000c0e0e2c8e452007
  | 7, 1, 9 => 0x5810070705c722570000c0e0e0505c5200700020060e05900aa00700020060707188720070002006073e004720070002006070702c022b70002006071602c800070022006070585d900070005810030585c7613700058100303838161d70011010030382c020070002006070702d8e007000211603038388000700020da073602cb20070001010030382c020070005810030385c723b7
  | 7, 1, 10 => 0x2006020702cb200700020060705b300200700020060e0599826007000200607070402e2b70002006070702d9600700020f4074505c76007000200647038382e3970002006076502c3000700058100e0585c26257000200607070b8800070018c060e1185c260070002006070705c54007000200607071987200700058100303948201770002006c90702c2e0070000c0e0b1d0ec52007
  | 7, 1, 11 => 0x5888030390c1617700020060b008ec260070002006071f02da00070002006070702d9e00700020060e3505c26007000212e030585c760070002006070705d9c00700000100303828020060002006070702d9a0070000c0e0e059ac5200700021164f038382e0070000c1c171c84c520070005810030381816177000200607008e47600700020060705848760070002006070584002007
  | 7, 1, 12 => 0x201c0b0084c4a0070002006071082c020070002006070702da40070000c0e0e058245200700058100303838165e700020060729040020070002006071f02cb200700058105b03838165a70026530070585c760070000c0e0b0b8ec52007000200607071d87200700020da073605c72007000200e0e008e44a0070002006d10383816127000200e0e058484a0070005806070702cb2297
  | 7, 1, 13 => 0x218a070702db00070035c06070702c2e00700020060e0586026007000200ea4058044a00700020060707358720070002006070302c0200700020060e1b82c120070000c0e0e1185daa00700020060e0585da800700020f40707228800070002006070702da60070002006370585c76007000200607070607200700020060e058343000700058105f038381617700020060e059d826007
  | 7, 1, 14 => 0x5810030383816667000200607058053c0070002006075202c300070002006070702db8007000200607248d876007000212e030702c800070011006072182c020070002006020705c72007000200607058e8020070002006070702db60070002006070702db400700058c603038384617700058100303838c40b70002006076c82c2e0070002006070702cee007000200607058fc76007
  | 7, 1, 15 => 0x212e4f0702c2e007000200607071647200700020060e05834b2007000200607058280200700058060e0585c262970002006070702dbc00700020900303838160070002006071f05c720070005810030382c023b7000200607058055a00700020be070702c02007000200607073742e007000200e0e248d84a0070005806070705c722970026530070702c80007000200e0e058fc4a007
  | 7, 2, 0 => 0x2006077102c020070002006070705dc20070002006070702d62007000200e0b2c8ec4a0070000c0e0e008e45200700020064703838160170000c0e0e05848520070002006077002c2e0070004406070702cb2007000200607070c48000700020a00303838720070011010030382cd600700058106d039b0161770005810070702c022570002006076f82c020070018c06070708c02007
  | 7, 2, 1 => 0xc0ea4058045200700020060e0585dce007000200607070e0720070002006070702d6a007000200607058e8760070005810030103816177000200607070282e00700020060707125cc007000214a030382c800070011010030382c120077281006070702c2e0080000c1c0b0084c520070002006070585c762b700021c8030382c2e007000200607071a8020070002006070702dc6007
  | 7, 2, 2 => 0x20da073602c02007
  | 8, 0, 0 => 0x20060e0585c6c1300400010030391816100b802000080181c1c210585c01000041b406070702c800080002006070702dd417004000100303a9016171d802000080181ca40e0805c010000400c0e0e7482c2e0080039406070702c2e29004000100303838161744802000080181c1c171b0e4010003182006070702cb200800020060774038161700400010030382c2e591d8020000801a600e0e05964010000400c1c0b0b8ec26008
  | 8, 0, 1 => 0x2006ee03838161700400000080181c16171d801c00080181c1c0b4385c010003380c0e0e0585c52008000200ea40702c2e2500400000160400c0e0e05965c00080181c1c0b2c8e4010000400c0e0e7682c2e008000200607070181617004000105b0181c1c0b2c802000080181c1c0b0bbb0010000400dd6070705c720080002006070702cae1700400000080181c1c0b35801c00000400c1c171c84c00e000401c1c0b0b9644a008
  | 8, 0, 2 => 0x20060e2482c2e13004000100303838161779802000000422c06070705c00e00019d00e0e0585c52008003c8100303838161700400010030383816174f002000080181c1c0b20164010000002006070702c12007000200e0e0585c4af1004000880303838860b0b802000080181c1c490b8e4010000400c0e0e05bc02e0080002006070702c7417004000100303839de0b0b802000e50400c0e0e058fc010000b02006070702c2e5a8
  | 8, 0, 3 => 0x18c10030702c2e1300400010f603838161712802000080181c1c0b0505c010000b02006070702c2e3b80018c1003038382e39004000100303838161756802000080181c1c0b0b8f0010000400c0ea40702c800080002006077b83816170040002c080181c1c0b4505e0000801bd80e0b0b8ec010000400d30070705c720080002006d1038381659004000000803838161712801c00087a80c0e0e0585c010000400c0e0e0bbd072008
  | 8, 0, 4 => 0x2006fa03838165e004000105b01838161709802000087e00c0e0e05804010004402006070585c760080002006070702c2efb00400000160400c0e0e0b8e5c000801be80e460585c010000b02006070702c2e3680002006077c8381617004000105b0181c1c171c8020000801be00e0e0585c010000400c0e0e6f82c2e00800020f40303838165900400010030101c1c0b0b8020006d0181c1c0b0b8a4010000400c0e0e0585d78008
  | 8, 0, 5 => 0x2006070702dfa17004000c6083d00c0e0e0b802000030383816172c8a4010000400da2070705c720080026410030382c2e3b00400010030382c2e581d802000080181c1c0b008ec010000424c06070705c7200800020060707388161700400010030383880171c802000080183816400b834010000400dec070702c80008000681003038381601004000100303838168a00802000000b020060e0585c26e000400c1c0b0b8e426008
  | 8, 0, 6 => 0x2007000383816400040002c0801a600e0e0585e000087f80c0e0e0585c010000400c0e0e0585daa008000218a0303838161700400000080181c1c011c801c000303838161714bf8010000400c0e0e6182c2e008000001003038381612003800108b0181c1c0b0b802000080181c1c340585c01000041b40e0e3602c2e0080000c0ea40702c2e2900400000083d01c1c8a0b801c00160400c0e0e2482c2f0000400c1c0b2005c26008
  | 8, 0, 7 => 0x100303a90160100380010030383816402c002000080181c1c0b2c894010000400ce8070702c2e2b8000200607071881617004000107a01838161709802000004ca600e0e0585c00e000000c0e0e0585c520070011010030383816590040002c630400c0e0e0585e000000400c1c0b0084c00e000400c0e520585c760080002006070702cb3010040001003039181c6a0b802000083d00c0e0e0b8e401000000212e030702c2e007
  | 8, 0, 8 => 0x20069803838160100400000080181c1c0b1f801c00080181c1c0b08164010000400c0e0e0585d340080000dec070702c2e29004000100303838161781802000080181c1c0b11964010000b02006070702c2e3980002006078103816170040002c082d80c0e0e0585e000080181c1c5305804010000400c0e0e0596452008000200607071241601004000100729038161712802000990400c0e0e05900010003d04406070702c2e008
  | 8, 0, 9 => 0x200e0e0585c02250040001003038382e3949002000a60400c0e0e05900010000400c0e0e8302c2e0080019c10030383816170040001003038387c0b0b802000080181c1c0b1405c010000400c0e520702c800080002006070702e0a1700400088080181c1c0b1c002000000400c0e0e248d800e003182006070702c0200800110106d0181c161700400010038201c1c0b0b802000080181c1617008ec010000400c0e0e059442e008
  | 8, 0, 10 => 0x20060765038161700400000085280c0e0b0b801c00440400c1c0b0b84c010000400c0e0e0585c300080002006070705c722500400000160400c0e0e05805c00080181c1c0b008e4010000400c8e070702c2e00800020b60303838160100406810030383816100b802401090400c0e0e0585c010002202006070705c720080002006070702c2f08004000107a03838168a0b802000080181cba0b0b8ec010008382006070702c2e008
  | 8, 0, 11 => 0x200e0e0585c4b0d00400010036881c1c0b00802000080181e180e0585c010000400c0e460702cb20080002006070585cb43b00400010030702c2e1314802000080181c1c100b8e4010000400e16070702c2e0080000010030382cb23b003800100303838164000802000080181c1c230b8e4010000413c06070702cb20080002006070705c72290040002c083d00c0e0e0585e000080181c16171d970010000400c0e0e05c282e008
  | 8, 0, 12 => 0x2006070702c2401004000100303838ae171c802000000400c0e0e058e800e000400c0e0e2482c6c00800020f40303838160100400034080181c16171d80200003039481c0b0b8a4010000400c0e0b4505c760080043c100303838161700400010030702c201709802000000401c1c0b2c89400e000400df4070702cb2008004381003038381617004000100303838161732802000083680c0e0e0585c010000400c1c0b1185c26008
  | 8, 0, 13 => 0x200607230382e390040002c080181c1c0b0b896000082780c1c0b0b84c010000400c0e0e0585cfe0080002006070702c2f1000400010500181c1c0b0b802000000400c0e0e058f000e000400c0ea40702c2e00800020f40303838201700400000080181c2e391d801c00080181c16171b0ec010000b11010030383816178000200e0e0585c762500400010030383816402d002000082780c0e0e0b8e4010000d0200e0e0585c4a008
  | 8, 0, 14 => 0x5810030383816230bc000100323038161709802000000401c1c171c89400e000400df4070705c720080002006070702d14400040002c080181c1c0b0b8a6000080383816171b094010008a82006070702c2e00800020071403838160100400000080182c2e3b09801c00080181c1c6c05964010000400c0f130702c2e00800000100303838161d00380006070702c2e0114802001120400c0e0e05804010008882006070702c2e008
  | 8, 0, 15 => 0x2006980382c2e3b00400000080181c1c401c801c00000400c1c0b2003400e000446406070702c2e0080002006070702c803600400000080181c0c0b0b801c00440400c0e0e0580401000042cc06070585c7600800020060707460161700400011170181c1c0b2c802000080181c920b0b8ec01000000201c0b0b84c4a0070005810030383816100bc00000080181ca4100b801c000801c580e0e0585c010000400c0e0e0590076008
  | 8, 1, 0 => 0x100303838165e00380000082d81c1c0b2d001c00080181c1c171ca84010000400c0e0e0588c020080000010030702c8013003800100303838160114802000082d80c0e0e2482c010000000c0e0e05964520070018c10030382c2e3b00400000440181c860b0b801c00080181c1c0b0bc70010000400c0e0e05901b00080002006078d8381617004000100707124161712802000080181c1d1a05964010000400c0e0e058044a008
  | 8, 1, 1 => 0x6806070702c2e2900400118080181c1c0b0b802000000b02006070585c76e000400e00070702c2e00800220100303838161700400010030382c2e391d802000080181c1c4905900010000416c06070585c760080002006070702dcc17004001ca080181c1c0b2c802000000417c0e0e0585c00e000400c0e0b0b8ed640080018c10070702c2e25004000100303838171d0b802000080181c1c0b08004010000400c0e0e3605c72008
  | 8, 1, 2 => 0x200674038f8161700400010030383816178f802000000b0200e0e0585c4ae000b02006fa0383816178000200e0e0585c7225004000ce080181c1c0b2c802000080181c16400b8ec010000018c06070708c2e00700020069803838164000400000080181c1c6205801c00088b80c0e0e0b8e4010000416c0e0e0585c4a00800478100303838161700400006070702c2e3b14802000080181c1c230805c01000728222e030702c2e008
  | 8, 1, 3 => 0x200e0e0585c4b2200400010070702c801712802000000181c1c171c8a400e000400ce8070702cb20080000010032381c1c0b0bb80006070702c2e3614802000440400c0e0b0b804010009082006070702c2e008000200607074682e39004000100303c801c0b0b802000080181c1c190585c010000002006070702ccc0070002006d10382c2e3b00400010030394816100b802000630400c0e0e0590001000220203e070702c2e008
  | 8, 1, 4 => 0x3941003038382e39004000107a0181c16171d802000080181ca40e0585c010000400c0e460702c020080002006070710c1659004000100303c8c1c0b0b802000080181c1c0b200e4010000000c1c0b0b84c5200700020067403838921700400010d103838161712802000080181c1c0b2001401000000200607058047600700020b60303838164000400000080181c1c6a0b801c00080183a340b0b84c010000413c06070702c02008
  | 8, 1, 5 => 0x19c1003038382e39004000107a03838161712802000440400c0e0e0505c010000b0200607071b0161780018c10033a01c1c17004000060707124161714802000083680c0e0e05964010000400c0e0b0805c0200800000100303838167600380011250181c1c0b0b80200000041b40e6c0585c00e00000200e0e058044a0070002006fa0383816010040014c080181c1c0b0b8020000827a600e0e0585c010000449006070702c2e008
  | 8, 1, 6 => 0x2006070710c2e3900400010030383816404e802000083d00c0e0e05900010000002006020702c2e0070005811170181c1c0b0bc000c6030383816230b80200008019d00e0e0b8e4010000449c06070702c2e0080018c06070702c2e29004000ce0801838161709802000080181c1c171c958010007282006740702c2e0080002006070702c2f2600400010030383816173e8020001a0413c06070702c2f0000002006070702c30007
  | 8, 1, 7 => 0xc0e0e0585c529c00400010030382c2e3b12802000083680c0e0e0b8e4010000002006071f02c2e0070002006070702cd41700400010030710c161709802000440400c0e0b0b8ec010000005806070702c2e29700020072903838161700400006070702c2e3914802000080181c1c0b0b9dc010000400c0ea40702cb2008000200607071b01601004000b60303838161714802000080181c1c5d0585c010009402006070702c2e008
  | 8, 1, 8 => 0xda2070702c2e2900400010030382c46171d802000083d13c0e0e0585c010000445c06070702c0200800020da030702c2e1300400000080181c1c0b2c801c00080181c16171d8a4010000b39410030383816178000200607290381666004000880803838161712802000030383816400b8a4010000400c0e0e9502c2e0080002006070702c743b00400010030383816172e002000080181c1c0b0bc34010005102006070702c2e008
  | 8, 1, 9 => 0x2006070702c2f2e004000f40303838161714802000080383816100b894010002202006070702c8000800021f8030383816170040001003038382e591c8020000801bd80e0e05964010000000c0e0e05804520070002006070585e5a3b0040002c670400c0e0e0585e000080181c1d1a05804010000400c0e0e0585e580080000010500181c1c0b00380010030382c20171d802000080181cf80e0585c01000044ac06070702c2e008
  | 8, 1, 10 => 0x2006070702c46400040002c080181c1c430585e0000801a901c0b0b84c010000400c0e0e0585ce20080002006070702c802900400000080181c1c0b1c001c00080181c1d300585c010000400c0e0e0585cf600800394100303838160100400010030383816171d802000160400ce8070702c2f0000400ce8070702c7a0080002006070702c8025004000100303a901c171c802000089780c0e0e0585c010000400c1c0b0b96426008
  | 8, 1, 11 => 0x20067403838160100400000110181c1c0b0b801c00990400c0e0e05964010000413c0e0e0585c4a0080002006eb03838161700400011330181c1c0b0b802000080181c8c0b0b8ec010000b020da030383816178000200732038381617004001ca1a0181c1c0b0b802000080181c163a0b8ec010003382006070702c02008000001003038382e39003800100303838161020002000082780c0e0b0b8ec010000400e62070702c2e008
  | 8, 1, 12 => 0x20060729038165900400010030383816177a002000160400c0e0e0585cb30000400ce807070402e00800021f4070702c2e2500400010b30181c1c0b0b802000080181c1d340585c010002200c0e0e0585c520080002006070710c1601004000100303838a60b0b802000080181c1c490585c010000401c8c0e0585c4a0080000010070585c762500380010037d01c16171d8020000801bd80e0e0b8e4010000400c0e460702c12008
  | 8, 1, 13 => 0x200738038381617004000000803838164012801c00080181c1cc10585c010000400df4070702c800080000c0e0e058402e2900400000440400c0e0b00801c00080181c1c0b9b85c010000400c0e0b0b8ed9000800058100303a901c0b0bc000c6080181c1c0b0b802001360400c0e0e0585c01000041b406070702c0200800020060724818161700400010037c01c16171d802000000400c0e0b200ec00e00044d406070702c2e008
  | 8, 1, 14 => 0x20060752038160100400011170181c16171d802000080181c1c0b0bc880100000020060705840020070002006070702c2e9c004001320801838161709802000080183816172c04c010e50400c0e0e058402e00900000100303838163d00380010030383816171c802000080181c1c0b0b814010000416c06070702c2e008002641003038382e390040001003038382e581c802000080181c1c0b200f0010000400c0e6c0585c76008
  | 8, 1, 15 => 0x100303838160100380010030382c2e3b53802000080181c1c6c05900010000400ca40e0585c260080000006070585c7629003800100303c6816171d8020004f0181c1c0b0b8a4010009c82006070702c2e00800000ce0303838165800380010030383816593b802000080181ca40e0b8e40100031820be070702c2e0080000c0e0e0585c52ec004000100303ae01c0b0b802000160400dec070702c2f0000424c06070702c2e008
  | 8, 2, 0 => 0x5810030383816172c4001ca0803838161712802000000400c0e0e059dc00e000431406070702c80008000222e030383816400040001003038382e011c802000080181c1cc305900010000400dec070702c020080002006070702c2e120040001003230386e0b0b802000e50400c0e0b0b8ec010000001c1c0b0b894520070000df4070702c2e29004000107a0181c1c0b0b802000080383a340b0b894010000181c8c0e0585c52008
  | 8, 2, 1 => 0x394100303838164000400144080181c1c171c802000670401c1c0b0b894010000400ce8070585c760080002006070702cb23b00400010038a01c1c0b0b8020000801cec0e0e0585c010008902006070702c2e0080000006070702c802900380034080181c1c0b2c802000080181c1c0b45164010000400c0e0e05ce82e0080019c10030382c2e3b00400010a50181c1c0b0b802000080183816170084c010000b26410030383816178
  | 8, 2, 2 => 0x4f810030383816170040001003038382e5a1c802000990400c0e0e05804010000400c0e0e059667a008001101003038381617004000107403838161712802000080181c1c0b0bc04010000400c0f3c0702c2e00800020da0303838166b00400000080181c1c591c801c00080181c860b0b8ec010000202006070702c2e008000581003039481c0b0bc00000080f81c1c0b0b801c00670416c06070702c010000445c9e070702c2e008
  | 8, 2, 3 => 0x2006070702c20170040002c080181c1c0b0b806000080181c1c4905964010000400c0e0e05b302e00800020067403838164000400034080181c1c171c802000080181c1c8a0b8e4010000400c0e0e0585e820080045c06070702c2e29004000106d0181c16171d80200008a000c0e0e0585c010003382006070702c800080002006740383a3417004000000801838165909801c00080181c1c0b2ccfc010000400c0e7c0705c72008
  | 8, 2, 4 => 0x80181c1c0b0bcb4010000400c0e0e2182c800080000010030382c743b00380000080181c1c0a0b801c001a0400c1c0b0b84c010000400c0e0e0b8e4f600800020060765038164000400284080181c1c0b0b802000080181ca40e05804010002202006072302c2e0080002006070702c80180040001003038382e391d802000030383a340b0b8a401000041b40e0e0585c4a008
  | 9, 0, 0 => 0x400c0e0e0585cb2008041b406070702c2e0080400c0e0e2182c2e0080400ce8070702c2e0083382006070702c2e0087282006070702c2e0080000c0e0e0585c520070400c0e0e8d02c2e0080445c06070702c2e0080400c0e0e3602c2e0080002006070702c80007000200e0e0585c4a0070400df4070702c2e0080400c0e460702c2e0080002006070585c760070413c06070702c2e008
  | 9, 0, 1 => 0x400c0e0e2482c2e00800020060e0585c260070002006070705c720070400c0e0e0585c6c0080400c0e0e0585c760080d02006070702c2e0080400c0e0e05a282e0080400c0e0e0585cb40080002006070702cb20070400c0e0e0585c020080400c0e520702c2e0084c82006070702c2e0080400c0e0e0585cb00080400dec070702c2e0080002006070702c2e0070400c0ea40702c2e008
  | 9, 0, 2 => 0x400c0e0e058402e0080400c0e0e0588c2e0080400c0e0e0585c520080400c0e0e0585c4a0082202006070702c2e008041e806070702c2e0080002006070702c020070400da2070702c2e0080400c0e0e059002e00800058100303838161770400c0e0e0585c720080416c06070702c2e0083182006070702c2e0080400d30070702c2e008
  | 10, 0, 0 => 0x2006070702c2e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff0003fff800ffe0380380030038003f000001c03807f00003f00fc038001c0380030061e3ffc0000003fffffff0000003807e000ffff00000000003ffffff000000000000003ffff87cfffe003ff80e00e000c0000001c00000700001e7fffffffffc000000000000000000
  | 0, 1 => 0xfff0000000039c1dc800000000003f03f003c03f003f80f001f03e07f0000000000039c000038e00006c03803800300000007000001c00007900003f00fce3e0e1f03f003ce71f800000000038f8387c0000003807ee38e38cce200001c00000700001e7ffc0000003fffffff00000000000
  | 0, 2 => 0xe38e38cce2039c1dc838e73206de40000000003fffffffffffffffffffc0fff0ffc03801dc0380730061e781f81cf074018c70d01c7c3404f9ffffffffff0000fffc0007ff001fffffffffffc00007000001c0000790000000000e3e0e1f000000000000000000000380038000000003807e
  | 0, 3 => 0xfc0000000000003c007c0000038e071ccc740e70772f1c6337e4861ff1fff3ffffffe3fffff8ffffe1bf03f003c038003f000001c03807ffc003ff0fffc00fe003ff83f07e03fffffffffffffffff00000000000ffffffffff00000003c007c000003f03f003c0000007000001c000079
  | 0, 4 => 0xfc0fff0ffc1fe01ff3ff07fc1f0040fff0003fc0ffc07ff001f001f80fff0000ffffffffffc000000ffffc0000e003838f8387c0e000c3987e0000000000e3e0e1f000000000003ffc0fc3c0c707c7830fc00f06381fc0fc00f0000000003c007c000003f03f003c0000007000001c000079
  | 0, 5 => 0x1c71f833e11f8303c7f818f11e3e00000fc03f00e000700fc00f0187803f000f003e01fe00c00f803e0ffbf03f003c000000700f001f00007900003f00fc0000000000000000003fffffffffc707c783ffffffc7f81000fffffff00000003ffffffffffc0000fc03f000000000fc00f00000
  | 0, 6 => 0xfc000003c00000f80000000e003800e000700e000c01878000000000000000000000000000038e38e3338b8e73f720e39ccb9b7f1c7e38c31dfc63e23438e732f921800000000000e700700e380001b0000003f00fce380e1c0380030e61f8003f03fc0f8f8387cf03ff0c6381
  | 0, 7 => 0xe380000000039c1dc838e00006c000000000003f003800f000003e07e00003800e0039c01c038e03006de00000000003f18f88df1c6337e48603f03ff0ff03ff01fc3ff83f07e038ff8fff3fc0ffc77f0fffcfc1ff9ffffc0ff031c1f1e0fc0ffc318e078e380030000e707720001c000079
  | 0, 8 => 0xffffffffff0000000000000000003fffffffffff003f80f001f03e07fe38e3ffcff039c1dc83fff3f07fe7ffff003c03ffffffff001f03e07ffc00000000fc00fe00000000000038e38ff33f80e707720ff9cf81b790000000000ffffe237fff8cdffe1bfffffffffc0e707720e39cc81b79
  | 0, 9 => 0xffffffffff00000003ffffff0000000000000000e700700e380001b001c01c00300fc63e203c718c0f921bffc00003f3fffffff00000039c7e1c71c0331dfc63e237c018c1f92180000000003ffff8fffffe3ffff86e38e3fccfee3fcfdf83fe73ee7dfffffffffffc0e707720e39cc81b79
  | 0, 10 => 0xfffff8ffe31f9f1fcff8fff31efe78e3803300800707020039c080301ffffffffff00001dc8000732001e7f03f003c000e707000e39c001b79e00e3f0cfce3e0fdf03f073ce71fff03ffc3ff3ff83ffcffc1ff3fc7ffc0fc00f00e000e000000000e01fb8e38e333880e707720e39cc81b79
  | 0, 11 => 0x3f0000000000003f003c0000380380030000e707000e39c001b7903f03ff0ffe3ffe1fc3ff83fe7ff80000fc03f00f8007c0fc00f01c00e38ffffce2039c1dcbffffff06de40038e3000000000000e39cc800001c71c7331dfc63e237c718cdf921b8e000000000e7077200000000000
  | 0, 12 => 0xfffe38cce2fffffffc38e73206de78038e033800e007700e01cc01879007007301d0063003407180d012038e38fff3880e707720fffcfc1b79fff03f00fcfffffffc3f003ce71fb8e38ff33880e707720ff9cf81b790000000000ffffe1f3fff83cffffbfffffffffc0e700700e380c01b78
  | 0, 13 => 0x3f00fce3e0e0003f0000e71fbfffffffffc0e707000e39c001b79fc0fffff00fc00fe03fffffff81fc003f0000000000000f001f000000e00e38cc0000001c0038e732001e40000fc03f380038000000003807efc0e000c00fc00fe00000700e01ff803800300000007000001c000079
  | 0, 14 => 0x1c01c00300fc00e203c000c0f801bfffffffffff18f88df1c6337e486ffffc0ff031c001e03c007c0180040000fc03f3ffff87cfffe0f3fffeffffc0ff031c1f1e0fc0ffc318e07fffffffffc0ffc7ff0fffffc1f811c71c033011c030207c018c11820071c7000c03f18f88df000303e006
  | 0, 15 => 0x3f000f003001f000c00f80300e0071c0000003f18f88df1c6003e4801c7000031dfc63e234000000f921bffff03fc0ff07ff83f03ff0fe3fffc0fc00f001c001e03c007c018004003fffc3f38f8387cfffffff9c7e00003f00fce3e0e1f0000000e01f87fc7ffcffc7ffc0fffffe3fc7f80
  | 1, 0 => 0xe3e0e1f03f0000e7003ffff03fc0ff003f83f001f0fe07f00003f0000e3e0e1f03f003ce01f8003fffc3fc0000000ffffffc1f80ffffffffff039c1dc83fe73e06de7fffffffffc00007830001f0c0001fc7fc03f01fc03fe07c01fc1f83ff803800300000007000001c000079
  | 1, 1 => 0xffff0fc00000003ffffffe71fbf1ff003c03f18ff8df001f03e07f03f03ff0ff03ff01fc3ff83f07e03ffffe33f8bffffffffe39fcbfb7f00003f00fce3e0e1f03f003ce71f80000fc000000000000fc00f00000fff0000f031c1f1e0c00000018e07ffc0ffc3fffffffff0ffe0fc1f80
  | 1, 2 => 0xffff0003fff800ffe03fffffffffc00007000e39cc80079e3fe38cce203ff1dfc38e73206de78038003003f003f00f001c03e07fffffffff031c1f1e0fffffff18e04003f03c0000000000f03ff0c000000003ff0fce3e0e1f03ff83fe71fb8ff8e333fc0ffc77f0e39cc81ff9
  | 1, 3 => 0xffffc0ff031c1f1e0fc0ffc318e07fffffffffc7ffc7ffffffffc7f81fff0000000039c1dc800000000000003f003c000000000f001f03e07ffc0fc00f00fc00e203c000c0f80180fc00003fc0ffc07f00000001f80fffffff000ffffffffffffff000000000000000000000000000000000
  | 1, 4 => 0x38038c0e2039c01c838e03206c03fffffffffffffffff0e39cc81b79fc0fc00f00fc00fe03c007c0f81fffe3fe33f8bfe73ff2fe39fcbfb7f000fffff0300000003ffffff18e07ffff03fc0fffffffff03ff0c6381fff00000001c1f1e0c00000000003ffc0003c03fffffff0000003e07f
  | 1, 5 => 0x3f00fc03ff01f03ff83c07e03ffff003c000e707720001c00007900003ff0ff000000003ff83f07e03ffc00000000e707720e380001b00e00fc00c00e000fc03c007c0e01fc003f000003f003800f001f03e07ee3fe3ffcff039c1dfc38e73f06de40000000003ffffffffffffffffff
  | 1, 6 => 0xffffffffff039c1dc8000700001e400000000038f8387c0fc00039c7effffffffff03ff1dfc3fff3f07fe40000ffc3ff8f8387c0ffe0ff9ffe03fffff0ff03ff01ffffffff07e000000ffc00000000000ffe0fc0000e38e3fccfe03fc1df83fe73e07de7fffffffffff003880f000303e006
  | 1, 7 => 0xe00e000c0000001c00000700001e40000fc03f38fff87f0ffe0ff9ffee00e000c0000001c00000700001e400071ccc740000000f1c6337e486000007001cfc63e033c7180cf921871c71ccc77f003880f000303e006e00e3f0c0000001c003f073c001e7f03f003c03ff83ffcf001f03e07f
  | 1, 8 => 0xffffffffff03801dc0380730061e471c71ccc77f18f88df1c6337e486ffffffffff039c1dcbffffff06de40e00ff03f80ff007e0ff80f81f00ffffffffffe3fcfdf83fe73ee7dfc0000fc03f380038000fc00f3807efffffffffffc00fe00000000000000000000003f003880f000303e006
  | 1, 9 => 0x3f00fc039c01c038e03006de3ffff03fc0c7ffc7ffffffffc7f81ffffffffff039c1dc838e00006c000000e003838e038700e000c3987efffff8ffe3039c1fcc38e7f306de7fffffffffffe73ff2fe39fcbfb7f0000000000ffff01fffff83fffe000fc00000000ffc07f00000000000
  | 1, 10 => 0xfff0000f03fffffffc00000018e078e3803300800707020039c080379000fc0ff0300000003c0ffc318e07fffffffffc00007830001ffc007f1c01c73300fc00e203c718cdf801870071c0c73f18388cf1c0333e406ffffffffffffff0003fff800ffe000000000000000000000000000078
  | 1, 11 => 0xfc00000000fc00fe00000000e01f80fc0ffc3ffffff8fffffe3ffff8600003f00fce3e0e1f03f003c000038e38e333880ffc77f0fffcfc1ff9e3fe38fce3039f1dcc38ff3306fe7f03ffffc0000007000e39cc80079fc00000000fc00fe03c00000f81f8003fffc00000000000e39cc80000
  | 1, 12 => 0xffffffffff0000fe000007c0001fc0000fc03800e000700fc00f01878fff0000000fffffffffff800ffe000fc0ffc3fc0ffc07f0ffe0fc1f80e38fffffff039c1dc838e7ff06dfc003f0000038003800f001f03807effffc00f001c1f1e0fc007c018007f03f003c03f003800f000003e07e
  | 1, 13 => 0xe3fc0fce3e0e1f03fe73ee71fbf03ffc3ff3ffffffcffffff3ffffe38e38cce2e3fcfdf838e73206de40000fc03f000000000fc00f39c7effffc0ff03ffff1e0fffffc3ffe040000fc000380038000fc00f3807efc0e000c00fc00fe00000700001e7fe38e3338bfe73ff20e39cc81b79
  | 1, 14 => 0xff8fc00f00ff9cffcbc007c0f81ff8e38e3338bfffc772ffffccbfff9000ffff0fcffffe1f3ffffffffffbfffffffffc707c783f03ff0c63810000000000fffffffc000000ffffffff8ff33fbfffffff0ff9cfb9f7fe380000ce2039c1dc800000006de7ffffffffff8f8387c00000000000
  | 1, 15 => 0xe38ffffce2ffff1dcbfffffffffe40038e3338800000000e39cc81b79ffffffffffe000e000000000e01fb803ffff0000000700ffffffc007903f03ff0ff000001fc00003f00003f03f003c03fffff80fffff03fffffc0ff80fe0ff80ffc3f807f0fe1fc0fc0ffc3fffffc07ffffe0ffff80
  | 2, 0 => 0xffffc00f00ffffffffffffc0ffffff03f003c03f003f80000000000000000000000e3e0e0003f0000e71fb8e38ff33fbfffff7effffcfbffff000000000003ff01fc3ff83f07e03f03ffc3c03f003f80ffc1ff3e07f000007001ce060e03007000ce101bfffffffffffffc772ffffccbfff9
  | 2, 1 => 0xffffffffffffffffffc007c0f81ffffffffffffffffffffffe003ff80fc00000f00fc00fe00000000f81fffe3fff3ffbfff3ffefff9ffbff7f0000000000ffffe003fff800ffff80000e003838f800700fc00c39c78fff03f00fcfffffffffff83cffff800000000000000000fffffffffff
  | 2, 2 => 0xffff000ffff0003ffffffffe000000e00383fffc070fffe0c3fff8fffffff0fcffffffffffffffe71fb8038003003fffc700ffffc03fff9fc003f00fcffe0fff03f003ce71fbfff8003003fffffff0001c000079fffffffce2ffffffffffffff06de40000000000707c783f03ff0c6381
  | 2, 3 => 0x1c71c7331d0000e2340000cd0001bfff8e3338bfffffffffffccbfff9ffffffffff000000003f003c00003ffff03fc0c00007830001f0c0001000fff00fce3e0e1f3ff07fce71fbffffffffff8f8387c0fc00f39c7efc0ffffffcffe0fff3ffffffff1ff803f0030000000700f001f000079
  | 2, 4 => 0xffff000e000e003ffffffe01f8003ffffffc00000000001ffc007fff8fffffe2ff9cffcbfffffffedffffffffffff8f8387cfffffff9c7efc0ff8cf00fc00fe03f8e7f2f81fc00000003f38f8387c00000039c7efff03800e0fffffffc380030061e3ffffffffffff83ffcffc1ff3fc7f
  | 2, 5 => 0xffff0e0038001c3ffffff061e3fffffffffc0e000700e000c01878ffffffffff03ff01fc3ff83f07e03fffffffffc0e7077200000000000fc0fffff00fffffe03ffffffffffff000000003f003f80f000003e000ffffffffffffffe1f3fff83cffffbffffffc003ffffffffffffffff80
  | 2, 6 => 0x3f00fce3e0e1f000000000003fffffffffffffffffffffffc0000e38ffffcfee3fcfdfbffffffe7dff8038003003f000700f001c03e079fffffffffffc00fe03fffffff81fff000000003fffff80fffe003ff80e380000000ffff1dcbfff800ffe038e00fc03f38ff3f7e0fc00f39c7e
  | 2, 7 => 0x1c70000000fc63e23400000000003fffffffc03ffffffffffffffe07f0001c7300000000003c718cd000038e3fe333880e70772fe39fc81b79ff8ff8cfe2ffffffcbfffff2ffffc0000e003838f8387c0e000c01878ffffff0ffcffffffffff07fcff1fffffffffffffffff80fffff03ffff
  | 2, 8 => 0x3fffffffffffffffff0fc00f39c7effffffffff0000000038e73200003fffffffffffffc000fffffffff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4924925a4bffff0803fffa00ffe2790392434939213f103249d53a97f24927f05fca3c0a5e03c0130a71f3ffedb696d3fffffff66d37ff887e924ffff0004929529fffffff40049b6d2d96b6fffffb7cfffe8a3ffa9e00e080c2024843c404827102a5e7fffffffffe494a048892400256c4
  | 0, 1 => 0xfff924a090fffffffd124cab00083f03f243c93f213f90f249f53e97f4924925a4bb7de08027cf200bfe2790392434939213f103249d53a97f24927f05fce3e0e5f0bf017ce71f89249b416d38f8397c26c05f3887ee38e38cce226943d4068a7102ede7ffe4928243fffffff44932ac0020
  | 0, 2 => 0xe38e38cce2279c3dc878e7322ede40000000001b6b5fb776dbffda93bfc9fff0ffcb7c4bde27c2730bf5f781f838f0e4939cf1d138fc64adf9b6db6da5b40000f7fc0005ff001dbfffffffffedb5af589b2dc42fffdb6d924a090ebe9f7fd124cab00080900924149382039102240553887e
  | 0, 3 => 0x924feda0004929529fdb6fff4004b8e238e4e349e70f72a55519b44a61ff1f7f3dfdb7bc3bfb7d8efd5a1bf03f243c93d213f10b249d53e97ffc0912504bfc84fe4124948005a83fffffffffffffffffcdb72ae56e4ffffffffffda52d323edb7d4d5b5bf03f243c92d212f109209c42e97d
  | 0, 4 => 0xd89db60ad81f641bb37626a81d40646ff24036d29494c8f249f5116926db0000fffb6d6ad60000000bffb49249f417d38f8397c2ec05f3987e2490240090e3e0e5f0120028000812489fc280d54d92242fc05f16393fc0fc90f24d800d203c927d4d015bf03f243c93d213f10b249d53e97f
  | 0, 5 => 0x38e3b836e13b8327c73819b1363e09249fc17f38f8397c2fc05f39c7e276249f527e09be44c89d957e2bfbf03f243c93f213f90f249f53e97f6db6ff5fff9252812224900095b136db64be92c707c683d93fa0c77810006db5f6f00000002edb354fff7c9249fc17f30d8306c2fc05f31456
  | 0, 6 => 0x4924925a4bfed60803edb200ffe248208e013808e009700e004c098784924925a4bb6d608026cb200bfe279e39e7379b9e73f723e79ddbbb7f8e3e38c31d914a90a878e73291251b6d2d96b6edf7ab789f3c882ffa924927f05fce3c0e5e0bd0174e71f89252916a4f8f8397c94ac8a063a1
  | 0, 7 => 0xe38c30c8c2279c3dc878e6222eca5b01b243c93f213b10f248d53e97f6186384ce2279c2dc078e3302ede40000000001208508560c2335000203f036f0db037b01bc36d82b05a038ff8fbf3ec9ffcf7f1fbfcecbff9db6d80fa031c1f1a0f40fe8318e078e38a232809e70f721619cc8a979
  | 0, 8 => 0xffffffffffdb7bd3bf36dcab95b13fffffffffffb5bfd8fb6df53ffffe38e3adceb279c3dc87cf7322ffe7ffffb6bed3ffffffff6dbfffe97ffc09000000fc84fe41000480000839e79ff37fb9ff3f7e3ff9dfbbf7f4924925a4bffff4a17fffacdffe2ffffffffffedf7af7a9f3dccafffd
  | 0, 9 => 0xffffffffffdb7bd3bfffffffd5b598610c123089e70b701e38880bb291c21c3130dd863c2038718c4d1219b6c00017f2db5ab5800000029c6c1c7180331d9843822700188191210000000000124a50a764d23bd0002e79e7fcdfee7fcfdf8ffe77eefdfffffffffffffffffffdfbfeeefffd
  | 0, 10 => 0xfbefb8fee33f9f3fcf78ffb33efe70c30032008107060210398082301b6db6da5b40000b5e8000532001d3f4bf6d7dbedf7af109f3dc42fffde49e7f0dfce7e4fdf0ff277cef5fff27ffc3ff3ff93ffcffc9ff3fd7ffc0fc90f24f080e442890154f21fbcf3cf3b389bef5ff75ebbeecbb79
  | 0, 11 => 0x924b7fa0004929529dbf4dff4004b84386131889e70f101e39c40bb7927f27ff5ffe3fbe5fcbfd97fe7bf80240d803600d8006c0d800a01400f3cffffce26fbd7fdfffffff6edee0838e3000004204221e39cc800101c71c7331dd863c2378718cdd121b8e208202009e70f7204110880020
  | 0, 12 => 0xffff3cecf2fffffffd7aefbb2ede78238e033809e10f701e09cc0b979007006301900630034061809012038f38fbf3889ef4f771fbfcecbb79fffb7fa5fcfffffffdbf4dffe71fb8e39ff33899ef1f763ff9df9bb7b00000000006dad6cd1db6b7c6a4effffffffffedf7ab789f3ccc2fffd
  | 0, 13 => 0x24927f05fce3e0e560bf0154e71fbfffffffffedf7af589f3dc42fffdfe4fffff24fdadfedffffffffa5fe403f2400012001480f249f510012e20e38cc20258c3cc878e7322a5e49249fc17f38b039582b405539c7efc0f490d24fc84fe41c927d4ea5ffc93cb2b081b6b5fb7569beeca979
  | 0, 14 => 0x1c01c10304d800c2038100c4d001bffffffffff69cf0cde9e633756c6db6d80fa031c161a0340b68018e05b6dbfd7fffffffb7cfffedf3ffffdb6da4fa035d3f5a9f52feab18e064fe4dbc36c0dec4ef0db72ac16801861803201180302070018811020071c7148c53618f08de0c23374006
  | 0, 15 => 0x36000f003001b000c00d80300a0071c618c867618f08de1c622744800c3000031d9042802000000091213fdbf27fc9ff27ff93f27ff5febffd80d800a001c041a0340268018406db7fffd7f3afa7dfffffffff9c7e24927f05fce3e0e5f0bf017ce71f86fc6dbcb6c6dec0efcdb62ac5680
  | 1, 0 => 0x24903600d8e3e0e5f0bf0028e70a3f93f26bc93f213f93f249f5fe97f24927f05b4e3e0e5f0bf017ce21fa493fffc12d24a54a7ffffffd1692fffffffffff7fefdfafff77effffffffffffffe494a4cb892520e56c4fc6fc93f25fc87fe47c93fd5fa7ff80392430819211f103249d51a97b
  | 1, 1 => 0x6db556c00000002edb354e717bf1ff34bcd3f39ff9df2cbf77e97f01b01250db0252012024900005a03fffff7bfdbffffffffefbffffb7fb6db7fa5fcebe9f7fdbf4dffe71f80009fc000104810242fc05f100124920000a031416080000000018e07ffe4dbc36ffffffff4db72ac16a0
  | 1, 2 => 0xdb6db6fa4bffff5a9ffffeabffe27fffffffffedf7af7a9f3dccafffde3fe3cecf227ff3dfc7aef3b2ede7b03b243c93f213f10f249d53e97fdb6ffffa035d3f5a9fffffff58e4e493603c0002024483d03fa0c000026d27ff5fce3e9e5fcbfd97fe71fb8ef8e333ec9f78f7a1e39cc8bff9
  | 1, 3 => 0x4924805a031416080240b20018e076ff6dbeb6c7dfc6efddbfaac7781fff924a090b7debde810442200080001b243c900000000b248d53e95ffc0fc90f24d800c2038100c4d011806c000036c094804800000001680fffffff090ffffffffffffff400ca492492800124a54a744932ac0000
  | 1, 4 => 0x38030c0c20318018830c02204803fffffffffffffffffdfbfeeefffdfe4fedaf24fdadfedfdb6ffffa5fffe3fe73f9bfe73ff2fe79fdbfb7f924ffffa034929529fffffff58e4ffff693ea4ffffffffd4bfaac63a1db6900a0001c1f1a0d004c8300001b6c0003ed2db5ab580000002e96d
  | 1, 5 => 0x1b03650db037b01b036d82805a03ffffb6bed2df7af7a9619ccae97d000012504b0000000024900005a03fff6dbeb6edf7af7a9f3d88affa9f40fc90d24ec84fe43c927d4ea5fff03f243c93f213f90f249f53e97fe3de3cecf2279c3dfc78e73b2ede400000000009210b103248d51a93b
  | 1, 6 => 0xffffffffffb7debdea7cf732bfff49249fc17f38f8397c2fc05f39c7effffffffffb7ffbdfe7eff3bbfff49249fd57ff8f8397c2fe45f39efe93fffff0db4b7b53bfffffff45a480900dbc00004a40270db60ac0000e39e3eccfa27fc3df87ee73a2fde7ffffffffff694b0c8e96431356c6
  | 1, 7 => 0xe20e288c20258c3cc85867322a5e49249fc17f38fa797f2fd25ff9c7ef00f080c206c847e414827902a5e400030c4c340000000a14411344860c30c7131dd863c03387184cd121871c71ccc77610b088e1443134486e00e7f0c2065a47cd0ff277c6a5eff27fb43ed3ff93ffcf6c9ff3e97f
  | 1, 8 => 0xffffffffffb7d6bde27cb730bfff430c30c4c76410a008a1441134486ffffffffffffffffffffffffffffc0e40db03680de006e0db00a81600fffffffffff7fefdfafff77effffc9249fc17f38f8397c2fc05f39c7efffffffffffed6ff6324948095b900000000001200108060403110002
  | 1, 9 => 0x6db6ff5fffb7deade27cf330bfff76db603e80c74fc6a7d4bfaac6381ffffffffffb7debdea7cf622bffb49209e417938e039702e405d3987ef3cf38ece2279c3fcc78e7b32ede7ffffffffffff7bffaff7dfdbffff4924925a4bffff089ffffa2bffe240fc09282400dec06f04920ac0000
  | 1, 10 => 0xfff924aa93fffffffd124cab18e878c382330889270f121239c48ab790004805a030000000240b20018e06492d2694900000483000175c00561c41c73304d821c2178718cdd001870471c0c73618308ce1c03334406ffffffffffffff8923fffa00fff3580182030809210b101208c40a979
  | 1, 11 => 0xfc0b490524fc84fe418905d4e21f80fc0dbc36d2ded0ef6df63bd168224927f05fce3e0e5f0bf017cc51db8e38e333889ef4f771ebbcecbb79e3ee38fce3279f3dcc78ff332efe7f93ffffc92d632f329f3dccae97dfc0fc90f24fc84fe43c927d4fa5fe493fffc00004204229f3dcc80010
  | 1, 12 => 0xb6db6da5b40000f7600005d4001d88209fc13818e819742fc05f1987afffdb6fadbfffffffffffeabffea64fe4dbc36d2ded4ef4db72ac1680e38e79cde6279c3dc878e7762edfed03f241493a203d90f249f53887edb6d80aa001c1f1a0f406e8318407f03f243c93f213b10f248d53e97f
  | 1, 13 => 0xa69e7fc5fce3e8f5f8ffe77ee71fbf6fffd7fffffffffcffffff3ffffe79e3cccf2e7fcfdf87ae73a2ede400096c15b000000002b405539c5edb6d92fa4bffff1a0ffffe83ffe249009fc149386839342fc05f3887efc0f080c20fc84fe414827902a5e7fe3ce3338bfe73ff25e39ec8bb79
  | 1, 14 => 0xff8fe98fa4ff9cffcbd967f6fa5ffaebaeb7baffffcf72ffffccbfff9ffffffffffffffffffffffffffffffffffffffe797e6cbd93fa0e77c5000000000024842c400000002a4a7fffdffb7fbfffffff7ffbfffbf7f6180000ce226942d400000002eda7ffffffffffcfcb97c8da40a256e4
  | 1, 15 => 0xfbeffffeebffff7fdffffffffffec001861318800000001a28c40bb59fffffffffff2d2e562ad9154f7bfbc93ffff081b6b5fb7ffffffda97b02d024a090000001bc00002b00003f4bf6d7dbffffff90fffff53fffffc8ff90fe4ff84ffc3f927f4fe5fd2fd2dbeb6ffffc26ffffe8afff89
  | 2, 0 => 0xffffffffffffffffffffffffffffff03f243c93f213f90c001202406424025b056ce3e0e440bf0154e71fbbefbff7ffffffff7effffdfbffff00000000000129009c12482b00003f03ffc3c93f693fb4ffc9ff3e97f041047011cc060c03087004cc101bfffffffffffffef7affffccbfffd
  | 2, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffaafffed6c00000f24b484ac40000000ba5b7fe7fff3ffbfff3ffefff9ffbff7f6d26db5f6fffffec43fffb54ffffc8208e813a38f809702fc04c39c78ffffffffffffffffffffffffffffc000000000000000003248d51a91b
  | 2, 2 => 0xdb6ffffa4bffff5a9fffffffffe6da69ae97baffffcb70fffecc3fff9fffffff5fcffffffffffffffe71fba4ba6979affffcf10ffffc43fff9fc9b7f05fcffe4fff1bf05fce71fbfffcb2b2c3fffffff569beeca979fffffffcf2ffffffffffffff6edec00000000003034683501ba0c2101
  | 2, 3 => 0x14514521140000c2340000cd0001bfffefbfbeffffffffffffeeffff9ffffffffffd372c1b2bf917cd5b5a49240280000000483000120c0000b49fff05fcebe0f7f3ff27fce71fbffffffffffcfcb97cafe45f3defefedffffffcffedffffffffffff5ffc03f243081b211f90f249f51a97b
  | 2, 4 => 0xb64ffff524e9a9f6dfffffffe21f80009241490000000000005500056ffcfffffe6ffbdffdffffffffedffffffffffffefefdfffffffffdefefe0ff9cf24fd8cfecbf9e7f6fa5fc92400017f28b0295800000029c6cfffb3ca4f0fffffffd3a4dbb261e3ffffffffffffdbffcffedff3ffff
  | 2, 5 => 0xb2cffff4e06ba977dfffffff661ebfffffffffecf4a9788f244c2defcffffffffff937b81be36d82b95b13fffffffffedf7af7a8d3508a56e4ff6fffff6ffffffedfffffffffffff036002803f213f90f249a03e929ffffffffffffffedf3fffb7cfffffffffffeb6fffffffffffffffffbb
  | 2, 6 => 0x24927f05fce3e0e5f036002885193ffffffffffffffffffffffff56f6f7dffffdfeeffdffffffffffefdffa03a203883f210f10f249c43e979ffffffffffffffffffffffffffffff4b649692ffffff90ffffa03ffa9ebacb2dacbffff3dcbfffe22ffea79e69fe17f39ff3f7e2fd15fb9c7e
  | 2, 7 => 0x1c71042010d863c23502088900003fffffffed3ffffffffffffffe97f1041c73000482142178718cd4000bce3fe73389be71ff2fe79fd9bb7bffaffbdfefffffffcbfffff6ffffc9248f013c38f8397c0e804e09878ffffffaffcffffffffff6fffff5fffffffffffffffffd8fffff53ffff
  | 2, 8 => 0x3fffffffffffffffffeff77ffdefeffffffffff935a91aa7cf73295b53ffffffffffffff6effffffffffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 114 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 114 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 323 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 323 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 323 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 323 then wireAt i else 0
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
  | 6 => 3
  | 7 => 401
  | 8 => 493
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf646d690bd21106e2044360d
  | 7, 0 => 0x27e6dd3527b71d7427531fb9274327e32604191424e08d72249f76b32449b05c23eb44e023981680231151c22277646121833ea120e5525020b904b8206c58242014f6c61ebb6f221cf51ab41cbc460c1caf01861c8dd8af1c70dd7c1bf5e1041bcad3701b37b02519011df917e67a601677a176165ad6cc13feeb2a13b0aa69137d159a132f3bae12dfbd1b12a578e812344f22120d0f3e1164664f10d0e741105fae6e101631ce0f3ad1d20f352e630eda3acc0df55ab60de4d43d0dac57240a6e173a0a19aca20891d3ec074f5184072f7f9a06702c4b060a6a3f04c274a2046c56c70469870f02f837d302d6b5970218019b01e3fbdb01520e1400e34541
  | 7, 1 => 0x4a4638e349fd1e3349632c644935f30748eba98648d1af47483e998a472b46ac46a7880d45c7f056449cab7f449028304424224d432281ad42d14849428814b9426c37d5422a4e424222e59a4128b85840cb0ceb40b0f8cf4088dc534025e69b3e2400eb3dab0aa53da1925e3d6d90453c7aba583c5a87423b7ba0d23b6da7023a14a5ed39c5acda39b58883399419c33976f41c395d73d238b4604b37ffac0336fff84636e9b4de35179ab533a2557d3315346132f7a62632c06a0630be63352fe2ccf22f3605002f2ce4cc2e5e87332e36586b2d9f33e42d5eedfb2d054bb12ce50d452bb7946e2ba2054829ea602029e3487528a985ec2879f2b528124cda
  | 7, 2 => 0x75ae762f758fe13d73ed845973b93c3b72562a0c722f1a60721be5d971e3825270ff8aad70c409cc7050e3036e0f47026df680d76dc9ac696cf2dada6cf2899a6c951aa06af397156aef6af06810395f67607f7d65b31ead65a3f96a64e4a61b6414c61363f6989a63e0daa3639ff5ea632d2c4362ccf2c46200f11861d3d5a461ba7c19617e618d6105ed1760fd27c85fe8db155f57bf115f0aed525e542e935ca815a85c8581a55bc1c96e5b5bdba75b2b97465aa9b19959b50b9859a76ea1577cac4657725e56575d7b0e56b5173b56650c9955e5f96d536a91e25171bdfd4e04f6154d51dbb64d3e1ed84d3320ad4d21f0954ce7ac624ce3b64c4ab7752c
  | 7, 3 => 0x9d46d0fb9d3f32d69d1ccf2c9c8707669a9a9c9d9a1ae87b99a96ef6996a544a995eda82983f724e9805368397acbdb1979656a295cf48e894f64d12942894c89346e566913362cd9114064c901b65d28f0439188da15e9c8d9f7cfb8d4c72af8c5bedf68bc2d2918a89fb078a09ebf9896c9c9e890870db880948ff87ef607b87e64047879cb8be8676cf7185325e86848f9194847892e4846045eb84554d61840328a08395fa1282f8317e82bdd06b82483f678159c9f08146080f806c4422800a23d07ebd748f7e0913087ddf8e827d6d98b07d0a8db37b6994847b4e07a07b2df68d7a7d51517a4dbe1a79fe75a079a807f878975718770b5dba75b65fd3
  | 7, 4 => 0xd07a79c9d008803eceb9b6ddcde4a846cd88a925cd886acdcd3d5fe9cd221a8cc963e4c0c861f688c7846e85c62dc337c61e73d1c5c6048cc5c05a0ac5baed76c506b13dc47709d4c45af3f8c412c2bac3a8c66bc1ef4465c047c27ec03691f8bf9f569dbe8be309be31eb63bdd6c696bbc864ccbb70eca8b9344ae2b78e6097b777c4cfb7599c14b745e89db73af671b678c9cab5f12616b30c7f63b17be717b03607c1af18598aae5f719fadc0bf04ad87244fac5bd2c7ac52b293ab92c3c0aa1d5a1ca6b6a45ca5b7b460a53e5d47a4dddfcfa4a9a228a20951b7a1bba7cca16d9a7da11191f49f25729f9ee8402f9e2165459dede79d9d693aad9d65f69e
  | 7, 5 => 0xf48dc47df477ebd1f3f424f1f3e928d1f2eaf353f2c921e4f0efa983f0b3b958f0af8180ef03871eeee682d4ee9f484bee936416ee5c41c7ee1c3b25ec1a55b1eb5b6847eb31f22aea2a57a9ea27aeb4e81538b7e776ca17e668c321e618b202e5d3c32de53031e4e485ba91e329c42fe2989782dfc005fcdeea97d0dedfcd84dede61eadda7b50cdd8c6fafdd777b33dd3d3700dd141044dc9f5b07dbef145fdbbc3bfddb8b2296db4e918ddb126aabdae8fa02dac79d07da7d8061d9ec8cf9d9c529f5d8c49050d8bcdf0bd82b1f97d7c9d0fdd70629ebd633f60ad5669d3bd4a27a0dd46a395dd44bf036d441a246d3a10dfcd1d9204fd16292f5d14c61b5
  | 7, 6 => 0xfdf25fc0fcef2995fcead502fc5978d2faa06856fa76bac0fa3c768df905cab7f8d54773f87c35dcf78595cbf72cb833f6fc0241f5aa601df4a87c20f494a606f494334e
  | 8, 0 => 0x28e43b1e28c93b4a281f54352651bd6226404a902603f20d24ebbc02227957f720e98c7920e76f151f6c42e51f1de2f31d6cc1251cca14431bfa5e071b37b0251aea0a4d1a8a871e1a017ca419d9378519cec221191da05117beeb92179e9253168f19c1166637bb165c071915d5932115c9f8f4155c76d3143b447a13e03d4013d5d67113753dcd12859ef01203cd3d11f2fca41133706110fb98ac0ebf39420ebc67fb0dd52f760bfe0a830b0609310a944c7d0a7c280e0a79ceff0a1fa6d609cffd8209b19a35090539cd07db97c807c4f17b072b44210542e9eb053879fc0455b2390335e21d02364b0c0207384501dbcf0801203cb5011ae94c00e490f2
  | 8, 1 => 0x48c49ed04881287348729a87479b573f475dbbe84747e7a84732c7a1455186bb4518904744bce07c4464ac9d4328eb014273a13c426ce24241bedf3841a5e61041579f7d41063c8740c7e7073ff68f7c3f3c68383f2081f13ea9d6383e70b6583d421e443c82caf53c1a0eb13bef7fd43b7a38d33ab903833958a0f3394fb8b438b59803378e462f375cae6736c21e233674907336703f89360b263135758c3a353ad8eb34fd8f9434f24128343d60ba340a2dc33380ffa7326090e231e4c1ee31cd2cc231caa44b315793512efa42272eaf12402e8161812dc2dfc42dbc729b2b61d0852a9d954d2a92cbe42a134ad929d9da5e29c14690299e18fb298a64c9
  | 8, 2 => 0x6ecbe70b6e9f6f316db13d6a6d7021b16ce1db266c7230226be59fe46bdfc9916ba28d866aa6156169a020e96992b6f76990f250698745fb6905f1de687be4eb670c27f966a00faf6673a3f36633c4bb65a9e554658d4dec6589e6d0653f837664fe0ced648b31c763e0daa3632cf89862c0d36d623d59bb61da8d7c619d587e615fcb7160e283725d9313835d220a4f5cd9d4965ccd19515ab1743c5a659f51586cdc5d5843cc145709eed656f6dacc56cab36256bc14ea55eec6f455b0691a54faa4b6547a381d53af9a6d53a138d5536d36bc53064a7252d9dbb352c2d7205259d3f651e8ca485169f3c25146eedb50a5f51e4fb656414d654bd94999d4f8
  | 8, 3 => 0x8bfe1f158b313f378a80765f8a5c00318a59084f8a31c075896c6154887fc317873abcfc86ca8c498552cf178494356b847d64f584515c6283f51b8581a96b4a81825f16805cdfa17f4e6f717f3218677e66cd0b7e29b6107df89e587c5139427c29ac4f7bf5a68f7be7163e7be224367ba151157b9511f57b71e4607a915ed17a73dcc57a72d59578bbf1df789c2ad678684b4e781bbe8877cb5356775fe21d76f5200b769239d87656ba3b762e800a761042237546e97a7506df3b74b531aa748f851c744b2fc67432ac4a73d65445716e180b712eded371246430709007b36ffb47d66ffad12e6ff842d26fefbffa6fe334a96fdeeb236f7703606efb5b9c
  | 8, 4 => 0xaba72f48ab8343f3ab5143c1ab24231eaa8f5ebaaa83b7faaa179779a9167427a8b166afa854886da7b45779a7451c10a6c36e48a69ea38aa6132c8fa595d4a4a54897d8a4df4548a3bc95ada31aba40a2856c09a0cdf1f5a02f27be9eb37de09e7fde839e2ebeaa9d99e6009d74f3089c702a6a9ac5a49b9a6fb15599563c299953801d9856c76d980b9786973ed5bb96d0746a96bfd52d96207c3895cf9faa95beaa3695a5e40292e93b1e92b76c1d92271bc392251e769222e7709176e31190bff9e9904481bd8fd5b8278ed83cbc8e6174548dbb17a38d7d2b808d7050208d4cfa1f8cf9d90f8cf5db518cbc55858ca426748ca08ee28c7642ed8c564a1f
  | 8, 5 => 0xc93813c2c8056c20c74fc98cc749d4ecc6961c3bc665ab70c65c11b6c6160ec4c4fea445c401c7bcc397ce49c2f82f95c28895cfc2838668c25b793ec24a4dcbc1d0a481c1c7c6d9c1a17268c1162fb5c0b1d38bc0847af0bf203be4beaa9bedbe46a967be3cff8dbd803bb0bd29a123bc99bf6dbc61b383bc493651bbe65413bb73ec4ebaf6b536bac7e909b94a71c2b91526ddb8d96746b8c5c946b873dd03b777c4cfb6c6f64cb6b87180b6074455b54ee1f2b5416367b428e0a8b3a73663b38e477eb36f1e86b359fd8cb3294770b2f317fab270e6dfb1c03c6db1b9b89cb1835a13b12b8a76aec60e88adb40031ad8c860fad5b52d7ad2b887faba938e9
  | 8, 6 => 0xe7919837e6c9add1e6c5ad87e6b6c017e65117a9e605e7c2e5b3348ae548998ee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1b418c1e079795be052c65fe04b7191e02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df2178c2dec9a6b6de2301cddd4e61d9dcdb46dbdcae7700dbe4cf51db22e5a3db1f1e4fdb1011a3da67937eda3bba91d9ce1a0cd8bf007fd8a178c2d8a058a1d85ec19bd7202886d64c5e49d54d50f2d4950c5cd2ef6187d292fa8ed220727dd170931fd1300d07d12c9509d0a58c92cf539ec1cee4c0d7ceb0de56cdfdc547cd75390ecd3d5fe9cd2c68a3cb56f0a8cad798a1cacc134fc9dc7472
  | 8, 7 => 0xff4ee851fea82cddfdae81a5fc959272fb8c9ad2faea3f8cfa8ae9a3fa15893bf98822def9305a69f8213c27f7e6f7f4f6ba45b7f6b1a46cf6775773f65a6128f589f083f50052a3f4ea3e47f4d53b27f498f3c6f4062968f3b5d1abf27bd459f1585dc2f110d2ecf0f93e04f0cb414af0ca0198f0af7675f09436cef08bbb4af023cf4bef56e089ee9ef714ee43f5cfed4cb68cec49cb77eb94363ceb6e52dfea52f08fe9b0e5b2e98d012ee92179cde90c618a
  | 9, 0 => 0xdec9a6b6904481bd6992b6f73f2081f13d421e44343d60ba31caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x840400c81000015040400c010000058400000000700048400000a10000400404001210100210400004010100058404000000600000014000000400200400001510100008400000e10100018404000e10000000000000000300000004000a101002004040000002000184032084200481508061080200
  | 1 => 0x30440400d5101001204040084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2040
  | 7, 0 => 0x3494042101c94103c824e2073493082cb20a2481c6144103
  | 7, 1 => 0x3905d60d52111c840c4085104d00c63522121c91843d0449
  | 7, 2 => 0x55a5c43cc2502082062886441032c540541810838f29240f
  | 7, 3 => 0x21a14935341225020a3d21ce49a3d64833da404496208209
  | 7, 4 => 0x6885c81992051cf0ca20b2100dc5103d241b40810f404412
  | 7, 5 => 0x60841040511040820e1041db3cd0d048430c69a1c9748244
  | 7, 6 => 0x18925269921625641578a2104186c821265a2044071cf244
  | 7, 7 => 0x40881111b25868f2487c41003d021124c3d741a487350118
  | 7, 8 => 0x1c81c841911f6081df85b5842c71d024f4041c864820b204
  | 7, 9 => 0x41521a18925465f6881051cd1446886062c821021b112107
  | 7, 10 => 0x1135101046993902082c81d360750a2086096d00dc690205
  | 7, 11 => 0x4c841f20d2217e024740d1d52054086c540964759a204484
  | 7, 12 => 0xe20449b40461a4890cf11f488
  | 8, 0 => 0x4091d81c71c94096d241025620411124f1c8409404404587
  | 8, 1 => 0x1d02108092102441041cd3491c9209410649688407262109
  | 8, 2 => 0x60720725b2482071072492902071c91c32482441d2212408
  | 8, 3 => 0x49a10911225a2082477d04044082074092591c71c94091d2
  | 8, 4 => 0x1c821b1071c721034740920f2c74101df1c91d025035f1c8
  | 8, 5 => 0x11324a1d041f4073090d810929a21b1cb1c72121c320b244
  | 8, 6 => 0x1df10940914749a2576891c42072497d040710849a48841f
  | 8, 7 => 0x40740f1c91536082092082c72c41132c720d144493408409
  | 8, 8 => 0x2494c91c72481d220a2472043c910320748420b645244408
  | 8, 9 => 0x6c74852494101494843534851d040825a1d02444c96521c9
  | 8, 10 => 0x1c61c31c72041c41cf4101441cc1da20420910920650f211
  | 8, 11 => 0x2591102048c90cc59010825825264931024818754a387258
  | 8, 12 => 0x1da4841896871c91891c97c959025040811a10d24e40724e
  | 8, 13 => 0x60421b24e18918928758c1cf6c81c330924759024424c188
  | 8, 14 => 0x6891d22d020e20820420924939020849a25910e308407387
  | 8, 15 => 0x959a4964111c41c4107
  | 9, 0 => 0x92492471c71c91c91c7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 6 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 7 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 545 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 545 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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
private theorem z8_576 : ∀ i, 576 ≤ i → i < 590 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 576 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 590 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 46 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 46 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282362880226011747112686879728771072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105049__k11_aux

theorem PEqualNP.Outside.V_meta_105049__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880226011747112686879728771072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880226011747112686879728771072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105049__k11_aux.upper, PEqualNP.Outside.V_meta_105049__k11_aux.lower⟩
