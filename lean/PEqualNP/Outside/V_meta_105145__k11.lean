import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105145__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffff0f0f0f000000000000000000000fffff0f0f0f000000000000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00aa0000000000000000000000ffffff00aa0000000000000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0f0f000000000000000000000fffffff0f0f000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00aa000000cc00cc0000000000ffffff00aa000000cc00cc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0faf000000000000000000000fffffff0faf000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0f0f00000cc00cc0000000000fffffff0f0f00000cc00cc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0faf00000cc00cc0000000000fffffff0faf00000cc00cc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(20, 84), (36, 100), (48, 112), (52, 116), (68, 84), (68, 100), (80, 84), (80, 112), (96, 100), (96, 112)]
def r1sG : List Nat := [20, 36, 48, 52, 68, 68, 80, 80, 96, 96]
def r2sG : List Nat := [84, 100, 112, 116, 84, 100, 84, 112, 100, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88254605976660]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 89), (40, 104), (41, 105), (48, 112), (49, 113), (56, 120), (57, 121), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [25, 40, 41, 48, 49, 56, 57, 72, 73, 73, 80, 81, 81, 88, 88, 96, 96, 97, 97]
def r2sG : List Nat := [89, 104, 105, 112, 113, 120, 121, 104, 89, 105, 112, 89, 113, 89, 120, 104, 112, 105, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106967525322856, 107001750841456]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 96, 104)] (by decide +kernel) (by decide +kernel) low_116

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (25, 89), (26, 58), (27, 59), (27, 91), (34, 42), (35, 43), (40, 42), (40, 104), (41, 43), (41, 105), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115)]
def r1sG : List Nat := [10, 11, 25, 26, 27, 27, 34, 35, 40, 40, 41, 41, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 72, 73, 73, 74, 75, 75, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [42, 43, 89, 58, 59, 91, 42, 43, 42, 104, 43, 105, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 104, 89, 105, 106, 91, 107, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 104, 112, 105, 113, 106, 114, 107, 115]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [109175172067432, 109209397570160, 109097327274600, 55363528382762, 91583255947865, 56192455635498]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6c4084d4478e7c41
  | 5, 0 => 0xa1c63d9a847dbaec57b4027f3301f9ec2d4fcf5f18cc9ee4
  | 6, 0 => 0xdf0605d7d717d1f4d297004fcd1a0691b25c85777dacd9be739f5dad595bf14b569c0c2d4e9cd50441e4e9c004401c8f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf000f000f000f000f000f000f000f00f0f0f0f000000000c0c0c0c00000000f0f0f0f000000000f0f0f0f00000000f000f000f000f000c000c000c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0ff000f00000000000f000f000000000000f000f000f000f000f000f000f000ff0f0f0f0a0a0a0a0000000000000000f000f000a000a000f000f000a000a00f0f00000f0f00000f0f00000f0f0000f0f00000a0a00000f0f00000a0a0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 2 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fa0a00000a0a00000a0a00000a0a00005050505050505050505050505050505f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aa000a000a000a000a000a000a000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x290204188204
  | 5, 0, 0 => 0x6a2a18a352d075514813a8d4209d4692a0ea3298205
  | 6, 0, 0 => 0xd4541ecc0a8d454058032a02703006540687600d4544cec01a8a891d8111a8a83b006a2a2076028a80bcec3515c809dc035202d3b006a298276
  | 7, 0, 0 => 0x6a2a0276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff000003fffffc3c0fb00f03ff03cfffc00003c0c0ff0000ffff0003c0fc0003bcc0db6ccb2d803ff0000000
  | 0, 1 => 0xffff0000fc000003c0f00ff0fc00fc303fc36d800000000036f03cd803ff03ff03c000d80ffc0d3c338e03c0fb
  | 0, 2 => 0x33036d800000000000fffffffc00fc00fc3000d80cc80d0cfc924cd349ff0db6ffffd80000db00c36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffaae893fffffffffff55f4bff53ffffeadb7fffdbffab6dffff6d57d2ffd4fffcc5db6ccb2daabff4aab024
  | 0, 1 => 0x54920000915680b7d4fdbaa0b400ac003fffffeaba2455f4bff53ffeabff4bff03caaffd2ffc0f3c338e17c5fb
  | 0, 2 => 0x33176da2282400000055176d5400b400fc3885d92cc80d0ce8924cd349fffffffffffd1152db10cb6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x61c9809d60d528e8249a578420203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (25, 89), (28, 92), (29, 93), (36, 100), (37, 101), (40, 104), (41, 105), (44, 108), (45, 109), (48, 112), (49, 113), (52, 116), (53, 117), (56, 120), (57, 121), (60, 124), (61, 125), (68, 84), (68, 100), (69, 85), (69, 101), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (88, 89), (88, 92), (88, 120), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [20, 21, 25, 28, 29, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 68, 68, 69, 69, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 88, 88, 88, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [84, 85, 89, 92, 93, 100, 101, 104, 105, 108, 109, 112, 113, 116, 117, 120, 121, 124, 125, 84, 100, 85, 101, 104, 89, 105, 92, 108, 93, 109, 84, 112, 85, 89, 113, 89, 92, 120, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [107001818666096, 107031949832296, 97085075580244, 106984823608420, 89392789088345]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x932e1b74
  | 6, 0 => 0xd61221bdce189fc0bcaf0a72abc55a29ab927ca77330ab09
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cccccccccccccccc00000000000000033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cccccccc0000000000000000000000033330000333300000000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccf3333333222222223333333322222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7432b566432a567432506643251697643268764356
  | 7, 0, 0 => 0x7643256
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00007ffe003fc007f81fffffff800000383f87879c0003c7e667be0733655556fc00000000003fc0000000
  | 0, 1 => 0xfc03ff807e003ffff8001f0000007fffffc73367fff6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe4aad7ffe093fd52ff81ffffffffffff4ba3f87879c2517c7e667be0f33655556fe4aad7ffe093fd52ff81f
  | 0, 1 => 0x6c02ad007e001b5528001f00000000000fefbbf7fff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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
  | 5 => 1
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6f92113d
  | 6, 0 => 0xf476c5d5c3e03a50b31c75fe8b63455073bf584e5c54911351458ca53d78b30f328aca9e259014470437be2d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x152698
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (14, 46), (20, 84), (22, 86), (26, 58), (28, 92), (30, 62), (30, 94), (34, 42), (36, 100), (38, 46), (38, 102), (40, 42), (40, 104), (44, 46), (44, 108), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 84), (68, 100), (70, 86), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (80, 112), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [10, 14, 20, 22, 26, 28, 30, 30, 34, 36, 38, 38, 40, 40, 44, 44, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 68, 70, 70, 72, 74, 76, 76, 78, 78, 80, 80, 82, 82, 88, 88, 90, 90, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [42, 46, 84, 86, 58, 92, 62, 94, 42, 100, 46, 102, 42, 104, 46, 108, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 84, 100, 86, 102, 104, 106, 92, 108, 94, 110, 84, 112, 86, 114, 92, 120, 94, 122, 100, 104, 112, 102, 106, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [108088664282212, 108010750880360, 85994344032868, 97085092423252, 108140001776752, 108010750093928, 99188483566192, 90462252721236, 99214253369960, 108088663757924]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 4
  | 5 => 24
  | 6 => 84
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb77e2b0823e47c37868c4306ba4a4e6
  | 5, 0 => 0xf57e441ff1f2a0efc6b798ffc582393cc230481ec0cd31f2b4723151ac379514a09bfaa87daadd0276975a666e6ba68767b922fd4b2d017d479397054570ca413ff133ec3ebbd4293b69e30b3862066830c8a90416c37c060bd0de45022b05a7
  | 6, 0 => 0xab9b8b0daab263cfaa662b4aa4a4584aa419e321a408a560a3bc6cdba0902a04990ca5d2929743588870eb768329b9df812f92d3803ff3de7bebb8af7bbf91bd793f9b257829dace77c76deb7541fa40740c9a7d70baa95f67d0031b66e5fbe466e2adcd63a15aab5eb6f9ee5e9aa0925de930955a484c8b575783cb567c29555370c2774c3355634c14425a4900c2cb47cb6308447971ea4121a499407821cf38ed4b97365b98902fe355b32f2285752e716b0e2ded25b22cc3c1982c7789132a39445f27436743233de51b20b6c2f51b5ec6e918d2a06416aba0df1361871f10878fbf0bd32a630bd0de450794ed70065f8dad0466d66f025151a70114de3f
  | 6, 1 => 0xf77c9c79f4708304f161cca3e9698713e6d7f8b1df59dcfada62362dd5a02b4fd46acb8cd2f2f7e6c9dcc0d1c7524398c5920f95c54ddd47c0e5ddb8bf64e6d1b8114d91b6dbedceaffe837babe7c392
  | 7, 0 => 0xfb022fced37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a17fd5a89f0900429ea5623e9629d1cc8a8e202883f0f7ea7d93125077c76deb777b3566635d6ed14900c2cb47cb630845cf79b544996c484121a499407e18383b20f4e134e3af2317d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaa00aaaa0000aa00aa000000000141414141414141414141414141414142222222222222222222222222222222255555555000000000000000000000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402aaaaaaa80000000220022000000000050505050505050500000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaa880088008800880155555555555555551111111111111112a802a8000000000220022000000000055555555555555550000000000000000aaaaaaaa00000000888888880000000155555554000000015555555400000002a802a802a802a80220022002200220055550000555500000000000000000000
  | 0, 2 => 0xaa00aa0000000000aa00aa0000000000000000015555555444444445555555568280000282800002828000028280000555550505555505000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b555555555555555511111110000000000000000000000002aaaaaaaaaaaaaaad5550000555500004444000044440000
  | 0, 3 => 0xaaaa0000aaaa0000aaaa00000000000044444444444444444444444444444446aaaaaaaaaaaaaaaaaaaaaaa800000000000000055555555000000005555555500aa00aa00aa00aa00aa00aa00aa00ab11111110000000011111111000000002aa82aa8000000002aa82aa80000000044004400440044004400440044004400
  | 0, 4 => 0xaaaa8888aaaa888888888888888888895555540155555401540154015401540222222222aaaaaaaa22222222aaaaaaad55555555555555555550000555500000000aaaa0000aaaa0000aaaa0000aaab41414141414141415555555555555556aaaa828282828282aaaa8282828282855550000555500005050000050500000
  | 0, 5 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a000000000000000011111111111111112aaaaaaaa8282828000000000000000055550000505000005555000050500000a8a8a8a8a8a8a8a88888888888888889540154015555555554015401555555540002aaa80002aaaaaaaaaaaaaaaaaaa85050505050505050000000000000000
  | 0, 6 => 0xaaaa0000aaaa0000aa000000aa00000000000000000000004444444444444446aaaaaaa800000002a802a800000000011111111000000001111111100000000aaaaaa00aaaaaa00aaaaaa00aaaaaa0155555555414141415555555541414142828282800000000282828280000000055550000555500005555555555555555
  | 0, 7 => 0x155555555555555555401540154015402aaaaaaaaa802a802aaaaaaaaa802a8054545454545454545454545454545454aaaaaaaa88888888aaaaaaaa8888888955555555555555554141414141414142aaaaaaaa2222222222222222222222200550055000000000055005500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8b200428920041c614440c20404
  | 5, 0, 0 => 0x309a100528364660c60035c510050035c62cc500308658c5282545314600a0c94cc500308648450110c218b500308b300500218b40c500a0c23c0500a08e200500318b24c50030862cc500318b34c5
  | 5, 0, 1 => 0x318970c500318b6cc5011283189500a0c9300500a19024c500308b4cc500308604c500a1c614c5
  | 6, 0, 0 => 0x308695c318028318e6cc60112821858d802a4086148600a0863a3318a0c2185314702244a0c215802a10c214c600a086805318029f08614c60000c218b314044a0c219e600a0c278c01800c219a70c600a0854cc21807430861446
  | 6, 0, 1 => 0x292821853180283085328600a0c6389318044a0c2185600a0c214c018028218540c600a0c218e318a0d908614c700a0c261331800c219e70c600a0869cc218044a0c615b600a0e6185318028315b30060030854dc31802835c54cc6
  | 6, 0, 2 => 0xa0c219231802af09514c600308615c318044a0c218e600a0c238c018028218e40c6011283086b9802a6185308600a0c2144018028308616d600a0c218b31802ac08614c60031856dc3180283086acc6003a8615c318028309a4cc6
  | 6, 0, 3 => 0x112835c615800c215c300600a0d714c0180283086d0c600a0854e331800c218e70c600a0d718e31802b30c660c600308614b318000a0c624c500a0c27933180c830b114c600a0c218f318028214c20060112830850180c0a08614c6
  | 6, 0, 4 => 0x308661c318a0c218532d70035c615c318044a0c219a600a0c268c0180282dc614c600a0c2153318028308694c600a0c21b631800c218e2cc60030b518531800d718530460112830866180283098300600a0c54db318044308615c6
  | 6, 0, 5 => 0xa0c21b93180283a8614c600a0c617831800c219a3046
  | 7, 0, 0 => 0x283086c4531c028308660c628308614c01c00c218570c600a0d7185318acc308614c7011283086158028308530062af0c218531ca0c2f0614c700a0c218e318a0c21858cc7eca0c218531dd28308614c72830ba18531c028308614c6
  | 7, 0, 1 => 0xa0c615b318028308678c628308654531ca0c218e14c728308615c31c02830854cc644a0c218531ca0c2185304700a0c219a318a0fe08614c7f4a0c218531f228308614c7
  | 8, 0, 0 => 0x28308614c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc00f03c000000f3f38ceeee3332c0d8376ff0000000000003fc00ffc03f00f0fc3c0f0f3fc00000000000000f3c000000
  | 0, 1 => 0xffffff000034ffffffc360ddb0000000000003fffffc000000fc00000d83403f00003ffff0003c3f0000034c0ff000000000
  | 0, 2 => 0xf03c0000fffffc9f2ff000000ce003b00fff3c000000fffc3031cc447fffffc360d00000000ffffffc0ff0003600d8
  | 0, 3 => 0x3fc00ffc000073334fc9f224ffffffffffc000ffffc0000fffc3c0f0fc3c33800000360d00000000fe3f8000c0c800000d3
  | 0, 4 => 0xe3ff2c0d8376c0fffc3c0f0f3e3ffff0d837ffffffffff00fcfc03ff003fc0c000f3fffffff0003cffff3bb80ff0033800ec
  | 0, 5 => 0x3ffcffff3bf8000000360ddbfc03cf0000000000003ff00ece333ef0d8376c0fffffc0f0fffc03ffffffffffff0c0000000
  | 0, 6 => 0x3fc00f0003c0000003c9f224fc0000f03c000700003c9f20003fff0fffc3fff00f3fffffee000000ce338000ff003ffffff
  | 0, 7 => 0x3ffffffc0f0f3ffc3f0fffffcf8ccfbf3ecfffff332cfffff6fffffff38ceeeff332c0d8376ff000003f0f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdbfff5fffd7fc955f3f38ceeee3332c5d9776ffaaaeaadaa0093fd45ffc03f12f0fc3d2f5f3feaabaffffd4c955f3e288aac
  | 0, 1 => 0xfffffffffffffffffffffffff4a82b0f4bd54ffffffeadaaacfeaabaffffd4ffaaaebffff534bc3f0f4bd7ce4ff516ad00ac
  | 0, 2 => 0x4a82b0f4bd54c0555140000ac015545ce003b2dfff3ead8aacdaa83031cc447ffffffffffff000000549554e4ff517ff00fc
  | 0, 3 => 0x93fd45ffc03f073334e89a224ffffffffffffc0555140000acb43c0f0b428338888a1765d536e82bafebfd4d0c0c815255d3
  | 0, 4 => 0xf3ff6dffd77ff6fffd7fff5ffe3776d5d977ffffffffffaafc6c02ba003fc0c955f3f7adfffb7ffcffff3bfa4ff517bd00ec
  | 0, 5 => 0xb7ffcffff3bf8000001525553ffffffab6aab24ff517ff00fce777efdfb7ffd2f5fd7d2f5ff6c02ba54bfd4f6aa0c0852000
  | 0, 6 => 0x93fd45ffc03f0000000000000feaabaffffd4c72224a89a200dbfff5fffd7ffffffffffffff24028ace3390a4ff517ff55ff
  | 0, 7 => 0x3ffffffffffffffebfafffffcf9ddfbf7edfffffbbbefffff6fffffffbdeeeeffbbbefffff6ed0a0282d0a00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 5 => 6
  | 6 => 39
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x92974358853305c57dfeccf96089b81629f775de1c058d2b
  | 6, 0 => 0xfb022fcee68bc02ce42f692ee0379701d7dcbb9cd37497c9c47512ebb9965a73b33c519dae5a0ed7a8715d44a17fd5a8950589cf938cfe1e8eac80a887a1985283f0f7ea78a8109f777b356674da41bc6a12ba94672c3e1659c88df7535ce44947d0e34d449e8a5c4463441e360f600b33afad74321fc6b12c0bc92f28dd5a3c1fd30ae51f376cbd15d719df14e06d2411d0d488041a9dea0242f662
  | 7, 0 => 0xa95904f96b3ea21160b05f565f4485972faee1db2ebb9d352cdfff6127880699183a16db112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x4b6b858c
  | 6, 1 => 0xa
  | 7, 0 => 0xf1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (14, 46), (15, 47), (20, 84), (21, 85), (22, 86), (23, 87), (25, 89), (26, 58), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 42), (35, 43), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 108), (45, 47), (45, 109), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [10, 11, 14, 15, 20, 21, 22, 23, 25, 26, 27, 27, 28, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 44, 44, 45, 45, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 68, 69, 69, 70, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 82, 82, 83, 83, 83, 88, 88, 88, 90, 90, 90, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [42, 43, 46, 47, 84, 85, 86, 87, 89, 58, 59, 91, 92, 93, 62, 94, 63, 95, 42, 43, 100, 101, 46, 102, 47, 103, 42, 104, 43, 105, 46, 108, 47, 109, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 84, 100, 85, 101, 86, 102, 87, 103, 104, 89, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 112, 85, 89, 113, 86, 114, 87, 91, 115, 89, 92, 120, 91, 94, 122, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [91566076093524, 91393539189337, 109239596576872, 87098164925540, 109114573466216, 109209464693872, 109192353436772, 60607682015786, 91600435832921, 99218565442152, 109192470352996, 99292722324820, 91496213916273, 91393537354329, 89392822773332, 55363528382762, 109045851247720, 109209465410672, 99296378184788, 85994360875876, 84924914084452, 87123937536616, 109192469031524, 109191479503460, 99193668071466, 91600435831897, 109114574252648, 99343116413482, 91600435897428, 109192470877284, 34219335702826, 60710288239146, 87099040148068, 109157992198248]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 7
  | 4 => 23
  | 5 => 154
  | 6 => 744
  | 7 => 1650
  | 8 => 638
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeae26436af3289aaaa44fc16a13928e064ffc9c45feef06717eec691
  | 4, 0 => 0xfb3fc7c3da2e0e74d54080e0d2b06a14c4a34d6db2000fa2a69bc43b90dae21b8ffb4e8e8aea753185f708a37a784d786d3a2e166c3c389c57794bf646634f83458ad4f842ea4b5b2c996eb123c33a4e15dde9000519170a04409c7f
  | 5, 0 => 0x72c8fc6670e444526ee787496c0e1c7e69006976654b97a7651604686383659e5cd8120e5bf69a385794f37b55ed84ed5521ad8a5417a86f50d5b2474f3fb97e4e9a14bd4c5de8e14bf5b18d4664b071457b5d344442df2841b7093b40a9921c3ecd0de73df710de3b19f3d738d9329d362a57c7361eed6c360508be352c8e3331c99f2a304418e030149bd42fe1f45f2f3c21492a48b4bb273e6d2926324dad2402a94223813ef522898388226369e7224df4692222d432219d0c6220071d001ec9f9901dada4fd1b977c531a500a981494ec43125f15ef112b50ec10716b8d0f47f91a0f1d84a808b022c804f9f194042f73070195011c00e7924000a3a297
  | 5, 1 => 0xd79a3a4cd5805b43d47eec5bd42f767fd29b6381d261c792d1974905ce76a574cdc51ad2cacddce2c9fc5516c9eeee18c8c50681c814e666c6b96b4ac6759efac475314fc3be8535c1023dbebf95cb34bcda8161bbd666e5b8d8aee6b7f84320b53f26dfb2c91456b1e34137b0f8892ab0f28d6dae5499bead44e046a9601b1aa86d4a0fa7a91207a6de7b48a6562233a5eb73d4a51fd735a2906c1fa261ff9b9f3073119defc68b9d33b6089c1ec51e9bb9db0e9ba2bf599a442b559835b2e09737bd6696561acf9641613f8f507ee88eb073a78cfda1328abf70758530ea7a844349a8836ddc498274d0c08239597a7fa581fa7da4754d796fe9a377ecdf14
  | 5, 2 => 0xff317528fdeda963fdabeedefcc09db9f69c6555f6805e3af5a32e9ff5351036f5059a09f4071986f20f02ffef9ed237e52249ede4f11414e49ab043e41c02d1e412e730e3268546e0ee7473df742e16ddc91956dd97ff4bdcfb946cdb910f05db33561ed9a38ec2
  | 6, 0 => 0x15dd05c815d683c115993594155684b914fd1ab3146148af1459186f141276fa13c2c3e913c0e4d51392437d136ab6d613476bbd130099d9125cc79511cc76e7110de2b010f79d4b101dceb70f32bb140f17879b0f0e6bfa0e540c240e174c960e009ba00db98a2f0ce095870ca2fa840b52a1470af92c500af741de0a6fd1770a6fb2e00a0a612c09f48b8a099d43bf095ff16208e8d99f08e56f4c0828db7707cd26a60782cc0406ec575206b133ab0686bf390600f8db04fca8a704f90822047c4d1004635db1045df0c90452a9eb044f42d703e765fd0352a350033c042602c8a6570229d7b001c6b55201b1e65201a54ad0017ffa8900e7924000e63abe
  | 6, 1 => 0x2b58c99e2ac437452aabc54d2a7907f328e92e2d28bbb5232897d1392894f5c02863936227c0e7b1272e7a4126d4d00b26a256c425b3365325a2c5cf25313fa224cb4028244d1a162435bb742419a73e2340942823204d5b2286bc3c224655f92237133e22237f8921fe232b21f8890d21f79a66206e0105203095002006b8cc1fc8e4a21fa493321f9c4af31f477a551f0971301e572e2b1e4cc2f31e35f1c91d7521011d1677f51d0ceee31cdfd11a1ca1b1501c8502361c5b0eaa1c21906c1bcd58601a577a1d19fcef7619c8511019c29e8519c1ced4198c0ec319487b191930adba1909a4601825c95717f6bf5a1789a4ae16a878fd166672171648fcb4
  | 6, 2 => 0x3dbac5273d5a9ab93cc953333c26d5b63bbe42da3b9d8f363b96a0e83b6cf0573aebd7b93ad2e4633a0aeec539a0d22d39495dad391ee93b38db27a837be2427373d3d8137319e0b3701c37136bbd3343651b677363f93ed35c52ac335604b6f34ded4b2347aa6c6343dad4b34294e6733dcda2533d9ad5733aa2da5334c6abc3341b13f332ca3b3331a16a132e210e932c248e132c23fd8329ed8aa327ad12e323394bc319ed20f3114d51630812b5f302f124d300a0c6e2fffc8872ff5765e2feee3e02fd731422fcc29482fc12ba82f88399f2f44adee2eb600bb2e72d5612e3570142e09b60b2d072a8c2ccd87712c6866752be3170a2bb5cd492b9f2761
  | 6, 3 => 0x54414c9f540ea5b553e0ec3d53bc4e2053a1572952e7404a52c8bf02529948d55265d5fd525328a452152ad9518cc2e751739cd8516c7c1a51328b71512dd2775043c92550070ce8500248884f69f53e4f3f80cc4efe2e0c4eebb4084e7cc3bf4d9787324d4979334d4685654c8220884c7c47d04c5d94a04c3227b54c2438c54b80e3004b66dc704b02a1ca4a853d254a60501d49aed6e94984627749473a6c47f345094794f8b4464fa9de4618cd1b45dfce384420505143acb822438f24ff438b21d742a065814293228b422a6595420d139441ddd31441b6e59541afb19d417be20d4179612f40948b89400b87263fcad2303fa961663e6922c53dfea3b3
  | 6, 4 => 0x6d17509f6d16b2996c23d5fd6b71c1ae6a7e49466a4fb5046a3236f769eb281869c892b168e9569367ef983f674139a966f36d9166e04529666d3beb662c3f0b66169b51661578a1660a52e665f3b1c163d4b7676387d8996351e35a632e383e625210846244d05662054ec36179cc37612c2d796125dc916119e0ce6118def96101000a61008d88602812fd5f0090775e7b410c5e3751635e20512f5d9535075d89965d5cc523f45c89b2015bde2c9159add937599d2bb0594311d45910660458fcb650582a5edd57d0492e57822fed5778f9bc570b4af65684125a5646a88c554a35425544398555354e81551a61095516e4b554c984905497329d54767eba
  | 6, 5 => 0x8196580e8177d3878114edc180f6244d80a7dcfe802fb134801d32548018a0d77fe1c3eb7fe1a3357fe06af27ec31f3f7e7b405a7e0132327df53ada7d9acbcc7d7eabc57cc73c1c7cbf41307c8dd37c7c140f7a7bf59d297b6f52c17a0a8af679a2940b79959987790245a678ec0041788122977876883b7861bff8785deead7810f79176b373aa763f73c8760baf8c75e1277375de30237533dd6e749bd89d7475fd167457e8f4739da2f8737c55e0729bf53d7262fc327257d219722d72f4721714f371423a4f70df514a7096cdb57076e1fe7009635a6f617d356ee0ba486e9cca9f6e1f64fb6e1b49356df590256df0d4c36deb82ea6d6232f56d4d492d
  | 6, 6 => 0x98841cc798387bd698237543980a862397d6df0197b6ef9f973eefdd973585529695474a96023ac695a28555953f9c5094b96aaa942b75b5941812cf93bb635d938770c7934d2c9493244acf92bd0b14921fbd43921c562f921634ba91fbd14a917a66fd908f088690471c71902c59ec8ea839f18e7e863e8e0045088db5f20b8cdb9e198cc9756a8c4f117e8c242d618af7b1db8a11d3e68a1123be89e9d2bb89cc2abe897539b48973f605896a1809896524a588da0b1f8889a4e687e3e4d68762d1e086d976a186d5fe5b86d5005786b1ebb586a0287c865285f285e062078593bdda857a2bd484d041198403162083c5fc7983c5da2e83668fc882cbd807
  | 6, 7 => 0xb02924dfb026eb4bafac2f24af807e2eaf787dd1af7516bdaf0883d3aea51407ae696113ae64cf96adeaa298ad48d966ad2fda35ad0f4dfeacc76f19aca86170ac3abe0dac2dc389abf47c4fabc31ce6ab51d177ab136adbaae7261daada023baa4cbf03a9f110cfa9a41493a94d4d24a94b9daca8e8e327a856b9b5a801e1eca7632794a5eb73d4a5338722a4d2a253a4a69e7ea46b6e6da3a52c17a39932b4a2e863dea23f557ba1e032ffa03c5d079ff0688f9fb7b06a9f8e690e9e5410939db4cb059d64d74e9d1673489cfa0e329cf4bba79cca60f99c731d839c4f287c9bdfc91c9b6f5d5899e6940a99e30c1399c3f840998b979398da1051989d5044
  | 6, 8 => 0xc5332fcec4e17609c40ae030c4093584c3eeb414c34fed56c34a0c9cc2f20c77c2de1375c2944a6ac24e5b1ac237861ec18e893ec170798ec15506adc1519f99c1229f1bc10939d3c06bec02bf6c353dbdf3b7e3bde1e7e3bd941212bcda8161bc97b122bc933cc5bbab6229bba7de4ebb97cbddbb24717abaf70ee5babd21f8b9b116e8b96108cfb943e09ab8d33f4fb8d209f4b88c994db81255d6b7fbe20bb72639deb717df84b711786cb6e7e13eb6876600b6684396b5e6d949b5af009fb578928ab5506f1bb5212f16b4d96c83b4c317a5b47663deb37eaaefb3444b07b3287cf0b2eaf88ab26cb754b25f5b53b0f17dfab0c788b1b0927f6bb09173ae
  | 6, 9 => 0xdcab131fdb942ffadb77e7f2db482540db045489da39c1dbda0f4ba5d98f34e0d980f7e7d9369d45d8a02893d83d3f8ed7e044e1d7dcddcdd7cbb124d7ac53a9d751e117d63f90a9d6172ef2d5331de4d4605496d368ced9d29b6381d29a0bffd2889291d2025e84d0bca9ffd096eaa4d092358dcfeb2dbbcfd68892cf7bc682cefb3593ce32ed67cdff7a90cd307db1cc992fd2cc618d44cc3dc148cc00f9c4cb8c2dcfcb40ea66cad52075cab14746ca2bf7dbc9c4cde8c9b94259c98b5632c9502930c8ba0071c88a9febc877cf12c83e7337c82f3ad2c810a9c0c7d7c652c74c6808c69fa081c6862b0fc665e1dbc64782dcc62bb459c53e18ebc53ab1d7
  | 6, 10 => 0xf17123c4f0fb4b96f0f57b6ef0e07929f03df3d2f0046d52efced604efa604aeefa1356cef20d304eec0c024eeba09ffee4b2959edf2998cedbc9b7ced0c6930eca4063aec4e6c50ec0b4b5eebe040d1ebba5f6feb2f5d12eab73c95ea914ffeea1b5f7dea120499ea0b880dea09874ee90950b7e9091393e8e23968e7cb77dbe739d7b4e70a55fae704dad0e5ef7ac5e4ffa65ce4f8d6d3e3c4c149e3978517e363b5b7e32aa96de3259b42e27c3b7fe2629633e234567ae2163070e0ea4aa5e04db1a6dfe23e31dfcfd47cdf6a50d8df672780df4548b4df408b72df3dacb9df3ab569de9466c8de1d8934ddf85de3ddc49920dd6cff99dd2adeb5dcc6fd38
  | 6, 11 => 0xff2afb49fee31963fe9e4759fe99ad84fe9140defddba75cfd96e84bfd476ea9fd3afebffca9b1dafc69ddf7fc1e5390fbbd806afb9f59bffb91f791f9ead497f9d85c8ef8d7c7dcf8c7dfb9f8c09f9cf888a14cf811e847f7836886f7670794f61c2864f5d78a13f5612303f539a604f4e048cef4d82723f477e318f3eae47ff3e9c99bf3cdbffcf3916596f38a47aaf37f5e8df2bbcfdcf210cc6df1ee2f72
  | 7, 0 => 0x9cbe13e099af120098feb92098f4acd0935c21c090bc3260891d3ec086cb65f085e96e20826637f0806e4e007f0224907c8a35407bd204807b3f6a5079d593f0782cc040747625607392e7e0703f3cf06eb86ba06d5343206cb4f9006a58873067e8d7006700013065ea58606477c680640f02605e0128305b0d54a05ad6d9105a1098905356f3f052a474c05018f9104c9b6e704bec3ef045ad592043be55e03bc41f303b4ae7b037b8987036ac18802faa2e102d6b59702c735ee02c3a51a027f762502793894024a68570217f6ea020f2afd01cb171101c7c30c01c1c8eb01844485017ffa89016d22d9012ce18000f7f11000bd337000a61875008cadbf
  | 7, 1 => 0x12a578e812a45baf12a42c2b1285b4f31269369b12101224120a12aa11925abc11775f7011691162114000a21139a35a1129b4bb11191dab1100ace410cb774d10c2f505108b2fd6107ee1451066cc861023f01b0ffb2b260ff81bd90ff2c9fb0fc78a690fc36dc60f86a24a0f6354fd0f6004aa0e9dc66a0e9ae28d0e977a600e262e370e150fb00dba13390d933ef30d783e9d0d5e2c030d5877940d1c85c60d1281590ce2650f0c8d03de0c0f1ef80bd989630badf30d0b9faaee0b840eb90b66c6c60b5dff560b4e86960b37ca880b30fd1d0ae66ab50ac3c2f00ac27edd0ab1d04f0a8910280a44ae240a35e04f0a305a710a15f3e70a0cd57a09dd2841
  | 7, 2 => 0x1c2440a01bd8fca61baa94c31aefe2661ae84c021a8af6b41a5ba0ae1a3cd7d11a39ebfb19a027c1195cd3261946ae23193f4ae41917860919011df918c30b6f18b8204618a60c7a18a26eed188bb0621881bb0a18696a68184c88ef181b4e411815c0da17f82e6017dcf0d817c27b88179f56e0175f864b175e0d31174d79111749f11a1706d02816f27c9a16d7bf3216d5794f16ac241d165248d91649e231161db57d15e1007b15ce4e6915c96317158ea45c1580982315670eae15622a0e1536f5a0150d896314e9bf2214ba80641441992f1422267f1414fd4d13fdc17713fc2c5113cca60e1380f38d133f340b130d36ff130c415613096a5c12dfbd1b
  | 7, 3 => 0x282aaa3b27fd4f1127e6ad5c27af3d692757f5d6274327e3273beb0a27081a1826fafb2926f7941526e7e61026e631ac26668a432604191425f663cf2586f8f425771f2b2564635c251ff9a0246cacb8245a8f7724334f4d24115f1d23e44d0523daaaca237b0ade2378220f233cdc41233bb589231f07da230a286422cbbd57227eed50226f8be6224850102239875a21af3d44218bec962182218f2175bda52174f9112129e58620f2b3e120df12ea20bfad6f20ae55402094ee5120917237207ba2a3203b44382006b8cc200418631ffdbfd21f2b79f71ed15e401e22fe391e15127d1e01f7391df8bd821c98c68b1c9097a41c71e4881c60ea6b1c359b2d
  | 7, 4 => 0x30e7574830c1874830a9c6a9302f124d300855542ff0dabd2fcc29482fca71a22fc6405a2f5530392f40cafe2f3605002f3496002eff1bb82edfd7012ec3067e2ea2529b2e6d20802e62bb862e5863012e3d73472e00737b2da28bf22d920e5c2d13142b2cfe0c6a2ce0e2382cdf62d82cc663a72c9b14692c8965cb2c2992942c09cb8b2be3170a2bc090202bbf38c12b895bc02b57f9062b51879f2b067f2b2ae907422adb17f52a838c252a6230c02a5c92ff2a1133ed29ffda8d29e3487529c92c4f29aa786a299da0842994a890298cc5a8295b6156292cd8e7292a01ed290b1ed12904cf2529018c1128e7344628da5ab328c747de28be29712839bed8
  | 7, 5 => 0x3dff59f23dd4e5803dbcd7213d8a41553d6d90453d49fa513cdabede3c763adf3c2e3a943c09677a3bdfaa3d3bbfd1513ba5b52b3b41eb9b3afaf7193a53e6de3a1647b43a04e49639fa21cc39ab11f43985848b39732b50395d73d2390150a3386c32b7386169bc3844886a37ffac0337dc1a513783701d372e54cc36c2c61036b585e236630e69365c1b033642a91835fecd0835d323af35513a7f3550415f350338fa3498c889347ab70e345fed0e345b762c3449c64133a2557d339b8194337549813352c3963315346132df779132c545dc32bf0662328181fc327dfa05325632be3240518a322aa14b3226858531fd01b231400f67311da77830f9801b
  | 7, 6 => 0x46692393464fa9de464e6ea44635974446168c2a45c7f0564598f8e745917dfa4575c7ca45553f884552fee7453e4e044501609d44f1bd3d44c5664a449b8f3e445e0ad8442856a044095c8243da3c2743a169a24398d6e643929960438d9ffd438943f44371731e436df6ca434e2aa4434382584301d3e242a4fdf2429a14d5428bfec142749ce7426384a3423e078d41f094fa41dca50e4158701541551bd7414eaa50412de94d40d2088b40948b8940802c95407d670a405c40e34058f17e402e194f4004bf4d3ffb2f713fc23a413fb540213f8ec7693f84e48c3f66c3a93f549d393ec585cf3ec2225c3ebec2ae3ebc699f3ebbebb43e956d863e2281c9
  | 7, 7 => 0x4f2fae9c4f2f8ef04ebf7f264e6507c84e4c144e4e3631694e1bd2254e0ac3704e04f6154dfdcfab4deb255e4daf738d4d8076044d7ce0cc4d745a754d6c88044d4045134d32f97f4d1e74774cd215fd4ca055284c83a5fa4c79eec84c4da15a4c37c6724c30b8a94bea8d404bd606374bc468224b526d134b4d97c54b467cb24b03f5024ad358644ab6d7b14a9762b84a77870c4a43093d4a3d53c24a38a5ba49dd75b7499efa2a498c6bec496638ed494dc8ea493c1125491384b748f312d6488aaf3a485b9b8f484b38dc48471d164842a79c483e998a48171bd147db55e447d4fca94776b23b4734ee68471a17ac46eb99b446dbfe3246c839904675e834
  | 7, 8 => 0x5a55f5c85a11f8265a0cd1305a04736659ed6ff659ea1b6859b96e7759b18585596704bc593190ac59091d7259053ad558b6388d57b3e6e9577907a6570331b856e7dcee56c6a0c756b5173b566188c25648d1e256070d9a55eca32755b731dc5596417f557df27e556ef3b35566d9d9554a7fa6554729e855200b345506e36754ff352254b6764c5497707f5462dc16545125c35442928e53fe502253d021ab539ee2765392541d537e13f9536a91e25340ee3e52f9014652f73cc452f4068052ab4345529265b75283bea75230629b51f3d5ae51c9840d51bb169f510786b550da350a50767cff504b4d28500248885000f1064fe776f84fe0084d4f69438b
  | 7, 9 => 0x64271bc163d7187c63a10d9563686534630a18df62fa3f2962f2ad8e6236c44d620cfb826204a61d61e7721761c4729c618ded46612c2d7961200dca60f3eff560171ebd5ffe7fcf5fce97245fbf91bb5fb203bb5f8c3e265f5b66965f4c0a025f24d4995efdb0f25ed566845e8b0b645e7b410c5e7af0d55e7a70745e6694185e21f32a5e0842b65de5ef405ddd22a35dc52a045d9a97c35d3cf1d25d378f395d36b9835cf3b5ca5c6f06355c51a3b65c2afb815c03a08b5bfb4bcf5bf9ce315be193a55bde2c915bb8ca865bb5aa935b8fdcba5b64f2af5b5f7c945b4a2c2d5b3c467f5b2f385c5b21f82e5b1e81915b0e71645ad2b60c5a9addfb5a75c153
  | 7, 10 => 0x6e62309d6e57fb536e3ddf2d6df55bd16dd47e7a6dd475796da1d0876d71e4736d0af16d6d08985e6cf2899a6cec92016ceafa406cae71b66ca2f2a26c7766d76c4292896c41dfd46c27a52b6c0e6cfc6bd7c96d6b93fbf26b7f01cc6b34f9f16b1e4e316b1513196b12ba756b04b8c36af45aa56a5d6d8d6a5ce90c6a246d9a6a09992e69b459946983752669723065694baf006931d89668f9e0c368b2210768619d0b68255abe67dfa94067b0686767828600676024b96747949566fc8cd366f3a02e66e9484066b49a3c669225b2666ff89a662ab7876622f0a9661cab18660d3eeb65cb6ba365aeee1e6548fcf3653a98bc647651c364713b016444e277
  | 7, 11 => 0x79241d71790245a678c5d11c78bfda4378756459786ac26e77eb28e9776b85a17759196a7749a58377311d3476db9df97694e8197625c9ff76178cb075ef865375517b82754e146e7533679174d6c80574cdec9b74c34c0c74c24d2f74bd7c17749bd89d7481c603746eb095744c7a99744c28c0738459b972d76e64728b6a4472723b477263c02c72562a0c721d0e8e721be5d9720bcf6a7184b8e47170b811716ac3be7151c986714e02a1713c407e713b16857116ff467106daa570e4d45270dd3c9570da39ce70d40c7e70cca9527098fe7f708f8134708c04e070607915703d20ac6fb0790f6f5514796f0d31046ee0ba486ed3aa2c6e93a4626e6c0d69
  | 7, 12 => 0x82cf0947828287ca8278271582688dbc82649a208218446381fef43381e5b6b781ce267c81c5efae81b98ef281a40185817b5ce4814e4b048142ead881141d2980e6c36080df7a5f80b9885780b0623380a2ed728096d1e3802f8b5e7fbbfeb07fb69e797fa543ec7f63ac617ee6df907ebd748f7eb7d2ea7ea358697e8418b47e836c017e3c67c67e1cc0b37ddea6b47dd0fff87d7f39fa7d1437bf7d13eaf27d0d2faf7cff4c067c6800e47c0960437c09507f7be23a397bbee2427b6690d07b643d287b35e3317b32b7c17b32a4e67b20877f7b205a2c7b08434f7af0fce87a82de5e7a7d1bd87a737fe679f31e1879c76d92797f781b796f777579269ed0
  | 7, 13 => 0x8c1463c38c0003358bbf66068bbaf12b8ba4d5568b8f72e68b1f3aef8b00c48f8ad8f9228aa8e5f58a891d648a87e8498a5f09208a420c138a36db318a344baf8a2dc26489fc154189f3052f89d827e98997c97e8987c8cc8973e9a48951777288f805f588dc4f8288b9864e88a77ffe8850a225884a06e7883da61f883a1e28881bae09880cee8687f5ddf087ef607b87e2a9a887b83536879e27248799327c8798f628875bae16872572fa86e9adc286db185886c9ad63868b433b868b2fe38687d549864c54538647bd1d861c2e0f85d6897c858695c5849c6bf684961446848f9194847892e4845e76be83f9976a83ad5b2583779b3f82efcd1082e3420f
  | 7, 14 => 0x96f8904f96c38503966c1a70966ae86f9667385796319dc49614ba70960ed42695d7360a95aa9881958a33a0957fab2195738f3a94d02aed93ff3e4593d8b83c937bc7e4937a1b1d934d2c949329b4689248a4349200cbe791e919b991d10b0191b86f9491abe7fd91945fd99171199191451bdd913bc6719127c9dc91238f3e910866ae90fe0fbe90fb7e4b90f0952e90d19bdd909689db90941777901c17b58fe80ac78fc3ac9c8f89be728f4736618e999fa78e51afca8e441ff08e0d92d98e0bc07a8ddb5abd8dc931fe8d5449188d4d25798d38fc838d2195438d126c0d8cd964bb8cbfa31e8cb75a7a8c85d2718c7551018c49af878c4661908c24ff4b
  | 7, 15 => 0x9f0f90d99edd66de9ecfa8da9ead82819e69d8349e3c8ef89e176ecb9e0b91d79e0341399dd8ccc79d977a079d833d0d9d5e80fc9d54ae659d1299bd9d0f26c79d0baa739cfce74e9cefd4bc9cbd756f9cbc98229caf28c39ca0039b9c9822559c8253ef9c1b8ba89bd8e9f99b9cd6d09b92527f9b8cf9d09b78c7539b7673659b0d9c679abd84c09a8db0ae9a7d5cfc9a602d159a5d01ff9a552cae9a383f6a9a1a2efb99ec7ff499a96ef6999a02cc997b0665996ee66c9964da9a995eda829950e78299229835987b95bc984822e4983c5c4798237543981f8bc4981dae7297c0d07d97931eee974ec901973910e497248a2997202e209709c675970011f0
  | 7, 16 => 0xa8fcb6fca868787fa8472532a82e5aaba82b1c4ca81ac8e4a7a959eca79f75eda7501816a71f4004a6f71db0a6eefa16a6c3aad8a6b7216ca65c24f5a64b2e81a638dc61a626013ea5efbd1fa5ecd2b1a5ca50f5a56f79faa5414124a52e01a8a51d4be4a4d55030a45004c9a44f2b4aa4001112a3fbf24ea3ec7e5aa3b43106a39daa41a37ca761a3307e98a30fcab5a302407da2da989aa2d7f20ba2ccd645a2c6791ca2a366f8a29b6a6ba26a4718a225a5faa1d49452a1b3ff1da1808c45a1805d3ea13dc0a3a1134c31a0dff563a0c97d86a0a7792fa0873262a05f3204a03f6afb9f8d98769f8324429f7181e09f5f6e149f5e7f6d9f3b1ca49f21c330
  | 7, 17 => 0xb2e2f42eb2ca0770b2c32d25b2b0923cb2863780b2789a5bb2115aa0b20a6775b1cdd83eb1ad707fb1a32fb5b14e0abcb117a580b0eb5c7fb0de1c51b0a89646b029b0deb01a553baff3f7a7afe89d7eafa095e0af778b0baf750a15af24759caefe9aeaaee8334faecd5a69aec15ef8ae996afaae86b496ae725cb0ae41a896ae322b3fadf88a58adf81484adecdff4adcaebecad95f754ad3007c6ace5c93aacbd1471ac9d4b7eac82173dac71c6afac65e7a8ac5bd2c7ac564c50ac523555ac05a4c8abbc4773ab74cbc3ab5dfb1eab392a54ab2b35feab22fdfcaaf7b587aa9420a4aa346c78a9f54c86a9e1cf85a9b0b1b9a9a41493a94db1aca92d2bab
  | 7, 18 => 0xbdbe8c31bd8f8998bd13b98abd10466dbce80808bcb8b0f6bcb49530bc8cd5b6bc8a20bebc7cbc86bc464da1bc21c0afbbfa41b6bbc864ccbbc3745abbbb3b4dbb887c7fbb878fc6bb3418a8bb119da2badbbb63bace1b3bbabd21f8baa00935ba4748c1ba2c554eba0d184dba0ae387b9ada751b9375b9fb937000db8ec665fb8e36373b8dfe71fb8cb82f2b859b78db84bc6d0b7d46b43b77241e9b76678ceb710088cb6d3c6f3b6d3c395b6d0dfbbb5e996d6b5b165e7b5a3bbd3b59682bdb574d8fab55bb435b54488cab53e23dab5371cfab530286ab525092eb50ca888b500b7beb4f6d4e1b46f7acfb422b83bb4189bbbb3dd09e5b3d7dd0cb30c7f63
  | 7, 19 => 0xc83be006c813aa97c811f812c7d6f5bac7c73524c7c61fb2c7adb006c7a59af4c7383d11c71ad989c6f73aa8c6ccbd27c6b7e4fdc67ed741c66fa402c62bb459c5d810bac5b429e9c5687563c56630fac55a2a10c55a2346c5464492c53d2625c537b917c5321e52c53154c8c4fbddbbc4bf7d0ac4bc01dac49fb601c4871c5dc47e3942c3ede37cc37fb222c3487105c3246cf4c313fc70c2ad4645c2536500c1ff50b4c1e36010c1dcdf04c1a9f9e5c1894602c17e92afc15d3254c11b9b0fc0f11e14c0c99b53c0b3447cc05b6139c0026716bffa0792bfd91259bf87f530bf7ad17dbf16cc31bee2288dbe7f2bcfbe3316a8be14056cbdfe8e3fbdfa4dd2
  | 7, 20 => 0xd17ec85ad17590e0d0f9b3c2d0dc7e4fd0d19668d0ced0ddd04e8caed045cd86d02fa409d0100f4bcfecd867cfc95142cfa22348cf8f7048cf765337cf64d7cccf57979ecf03fb04cf007eb0cefcf6b9ce9ae0cdce94b77ece860bb7ce619ee1ce5f712dce4e4622ce35ee21ce26e691cdbd0c68cd7c0294cd3ada45cd2dcdf1cd20acdaccebd7fdcc99620dcc669e25cc496e56cc446739cbe758aecbbac237cbaf31f0cb84bd7ecb48f4f9cb37e1d1cb214f4fcb176c72cb03894ccaf61bb6cabc6ffbca9d48a3ca3efc4eca089ebcc9bcb42bc96a27d9c95440f8c945605bc9172d44c8ea9f01c8c84686c8c2d0b5c8b04fcfc8a88f48c8605c18c83e3575
  | 7, 21 => 0xdbb721d9dbb49797dba99926db94e0fedb4abb3edb357291db2e107ddb20de73db19108ddab1d0d2daa84752da73848cda34d615da222d67da010b13d9ec8cf9d9e84218d969bdaed9369d45d8b711f5d8b3a6c1d860e58bd8444f58d80e85afd7fe70a0d7c464a3d7c0e84fd73642d7d71006a7d70bcc77d6d19409d682427ad624b7ebd6037abbd5fe0f03d5badec4d572c29cd4550fcad4472276d43ee6d4d42dbc0fd42d09d5d40d082cd3eaf761d3e467f1d3e17c61d3d7d611d39f0defd39c51fed321735fd31ed56bd2dd1eced2ba8ec5d29c3388d295f810d28a48fcd2814610d27dc9bcd27a56d6d2514c02d240b5b8d2306997d219bf61d1a91410
  | 7, 22 => 0xe5e99108e5d83bd8e5d3c32de5abbc3ae592816be58f2ec2e528c86ce485ba91e45a5298e44b8c35e4459a81e4205b86e3ea001fe3e634bee3d7eb34e3d420f2e35afae6e35a96c8e30ddaa0e2fbba84e2f11c14e2dbfd61e2bf99fce2a5312be2a2270fe28e07fae24ea647e2225662e1e899f6e1db59c8e1db0a1ce1805d51e13de105e0dd078ce0d2663fe0951d45e08e32fbe05251a3e02fe6a6dfdd4bbcdfbe9c6fdf9b9c36df71e8a8df565032df3b8e03df358e02df281c36df0d0535df0681a5dec6529adeb3bb0dde8a0d08de7a2fb9de75df9dde50faa1de096a95ddd38d60dd974b13dd455094dd17d239dc40dd8fdc203b73dc198727dbfb299c
  | 7, 23 => 0xeecdd997eea91f56ee46e8e8ee08eb95edf84031edd9983fedc280a3edb5ee6dedb54efbedb4ffc6edb1d2a7edae57cded8889f2ed784389ed4a3ecaecb0f16ceca9b022eca30d89eca061deec0c0acfebfa5a3aebba5f6feb935a2deb63acf4eb477ce2eb1eb0d8eae07d5beab89a10ea4dbb54e9f35729e9d4ec79e9d2a346e9d08f45e9c8c069e99d712be98abb04e927ea22e90950b7e8f75c4ae8eb90d0e89f8a0fe8975068e8821a09e87e4c4ee878840de86cfec7e856ea32e7fe643ae7e545a2e7d97a98e7d6062be7d186bee7962871e72f4d8be729ff9ee702f557e7014dfae668c321e6503b9ae63a5bb8e619fd63e60d6ff8e603d098e5f35d5e
  | 7, 24 => 0xf8b68fc1f85763bff838a23cf7f624edf7f4781ff7bb82e7f7ae3510f7a0f4e2f7716ffdf757a70cf73aca35f737e003f735234cf6fc7e8ef68800fcf5f97fc7f5843789f5353541f5331345f52def05f4f61812f4c4b163f4b52652f4ab13bdf49dd205f48dc47df47c8197f44badfaf41548bef3f55c56f3f424f1f3ec3de9f3c522d2f3b7e2a4f38624b5f3667e36f2f19ae5f2d34b1cf2a68522f2713c5bf2536c16f23e7812f2366f09f210455ff1ee5b8bf1e5d68df1b5788ff19ff405f19b254bf181afd9f17c2bc2f14c2303f1417604f11a2739f0f5b7c2f0a4b23ff0934123f06eead0f05a6807f00a7f76f008d9a9efeb3a30efd50b66eefe3d26
  | 7, 25 => 0xffa8cb86ff8e5b83ff713fb6ff6375c0ff2c0fadfe932c9efe8e9fb3fe8323fafded103bfdac0e7dfd9c6aa0fd96e84bfd84175bfd7f85defd0886c5fcce3241fcb48e90fcadcda0fc821ce0fc792c06fc6db308fc6a6169fc67ec09fc5978d2fc2a0446fbe22561fbde1376fbc92630fb5e3d05fb4879d1fb05dc33faf8861afae590ccfad40a08faa106b5fa663212fa5e49b4fa2e2123fa06cc4ff9f6ba5df9f4b883f9f3480af9b12052f9807218f9573119f928661ef8e643b8f8e60afef8d54773f8c94348
  | 8, 0 => 0x2073dbac1fdcceb81ee09f861e8624621e0d69d71df557b81d6cc1251d4925861d29cf891cf51ab41ceb37d71a80a4a91a69146e19cec221191da051190c087619056fde179e92531783eafc175364fb168f19c1166078f414e4c638144d75e413f2b34813e03d4013d5d67113b0aa6913525e1412afea6012034bf411d6327b1134d98b10cf47f7100673930ff72b020f6354fd0ea2ab780e5087eb0c7be21b0c5d09e50c3965cf0b8bc3500b66c6c60b0609310a7c280e0a1fa6d609c00ece09362f25090539cd07778738072f7f9a0703f3cf0681adb404782a160455b239040b5797039fa6b502c61e3b02b1e7b6020738450163536b01203cb500672439
  | 8, 1 => 0x3ab903833969f3d6394fb8b4392c4c5d38fa1ff638b598033842a06a382406ff37e13b5d379bce5137933a553758d8c135fd6649351f4ba534a6bbf3348ca9593415ef4933af252d3380ffa732d3b47832b0d2f13271372f326090e231b11721316461b03158e5f730f8a7682fed1c872eeb9d9e2ecb0af82e8161812de250752d9095e52d8ab2772d5db3a82d137bb42c54b4db2b61d0852b1fd4852ae1f8ba2a68cb132a6571862a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda286ba29d28501ec727dc96a0279ef90526bb18582603f20d25cf8ed225050bbd24582c8423d4433c223364cd212b6303211ed87820d7c66920d53b2f20d44a15
  | 8, 2 => 0x528778155259d3f651e8ca4851b693ab5193eedc5184b1504fd860234f8361d94ef8d9b44d7b386b4d2c78994c39fd774bda97b44bc883e84ba432784b9cd3284b8cf7014b7de2204a80849f4974c04748c49ed04884a17c48812873485d335648262bfc479eb2bf4747e7a847311ff74729fcca465611ed462e36a145c7f056458bae09454ab35b451c491b44a1f912443d19be438943f44340ea8c43154169431145a4429afbc4428f55044210a9cf41ee016441dca50e41bedf38416b83fa41579f7d4129e34b40bb73743fb6052e3f3c68383f2f8ff33ea9d6383e8e344a3e70b6583d6725923cff9faf3c72e43a3c47a3c83b6409d33b20111c3ac0c3fa
  | 8, 3 => 0x68cac95766a00faf6633c4bb65c297b665a3f96a6589e6d06548fcf365386bc5645a3edd633cdcc762ece9106256236e6252acaa61c4ca0961aab76f619d587e61705634615feab561437d3a60de9ed75ffebdc45fe8db155fdbcaf95fbbd8765f4c0a025f2c42f95ee1b02f5ed814615e7a70745e76f40d5e46c38d5e10b92b5d7a22bc5d5a6afc5d220a4f5cf92bd15cd9d4965ccd19515c2d37a15c09abb45be9bf4c5be0a0df5b104e755b03cc9f5b0107145aec5f875a659f515a5db14f5a3189ca595bcad858afec955886daca56cab36256bc14ea569d824c555817c95497707f546451005398c6f2536d36bc53580fea5320374052f4ce4052c74340
  | 8, 4 => 0x7f4e6f717f4caa8d7ee6df907e5546467e439ce07e29b6107dbe67387caee35a7cacc4a47c9d6db97be224367b71e4607b6994847b4f81ea7afdcd527a915ed17a4a86af79fe75a079e4cdcf78bbf1df78684b4e7823d80b781bbe8877f911f877d54625778082467761408c771805597656ba3b75d9148e75ae762f74a1af3c741e585273effae773d65445739aba4d72ddcc4d71d18b37712eded37124643071219ea5709007b370253891700d6a296ffb47d66fed42076e9f6f316e6463096deb298d6ddf9bf86ddf391b6d7021b16d58edfc6c9dac1a6c7230226ba5f3e66ba28d866b6945db6af34b896ab65cf36aad1ab569a020e96990f25069214476
  | 8, 5 => 0x973ed5bb973e1753971b78fa9631d63d961097e395b644f094c20398946db52f943c37c093ef512a9315d877924c0e4492251e7691890b86913ca0a89073265d9016997d90063eec8ff294fe8fd5b8278fb8059a8f76f72b8e51afca8e446f9c8e2a5d028d2ca4e58cf5db518cdbc8b78ca08ee28c39ef2c8c27b2438bf9ac1f8bf8ef468bd8affb8b313f378af699a08a80765f8a59084f8a4c21108a31c07589bf663988895147887fc317873abcfc873a781287229b2986f6d09986b12f5d869920c38679d8ee863e8dca84554d61843c13038429fe238379858d8335bccb82b4986e82912c53815e91d78096d1e380761e00805cdfa18040ebe57faddb68
  | 8, 6 => 0xaea6f46eae97cbcaadeac070adb40031ad95f754acfa78fdacf5c393ac857047abd6dc81aba938e9aba72f48ab8d39dcaaf8f363aaab0016aa913bfaaa8f5ebaaa2928b5a9fe99aea990779ba9167427a8a06769a89c5e09a8836763a76ef207a7451c10a6cad64ca6ca2c42a69ea38aa693bdeea6132c8fa53e5d47a4df4548a45d8df3a3bc95ada35d48d6a2dc573ea2b5914ca2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9e80c2f39e7fde839d74f3089d5b548d9d4e86f59d4346a79c8471599c702a6a9c5450049c35912b9b2729919a1ae87b99f35381999d40fd99563c299953801d98ede3119856c76d9823754397a08bf09749932f
  | 8, 7 => 0xc8056c20c7eb5986c74fc98cc749d4ecc705df31c66fa402c5abd77cc57e8c6bc4c3a943c44606acc42f1e97c3b68ee5c39c7c4bc397ce49c37a77fbc33e8f23c29e68eec25b793ec24a4dcbc22f99e2c2054b3fc1c7c6d9c1666d39c0ded9e4c0b1d38bc068b8e9c01f313fbfa849dfbe9151c1bdfb7090bdab94d2bcfc50b1bcfa3e40bceb6dddbcb47917bca76cc7bc61b383bc25a7b5bc234ea6baf6b536ba7e2584b8a6039ab816bc4ab7f3667ab6ec6992b6e81122b574d8fab4c678f3b3a73663b36f1e86b3491b5db3294770b2f97e81b2eae545b2de2e72b2d915e7b2c7bb5ab270e6dfb1e4d48fb1b9b89cb1935d20b1835a13afdf0f0daed3962e
  | 8, 8 => 0xe267e2dce17f6a1ee15a8946e1424fc0dffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782df333469df281c36deea97d0ded08536de1a2cf5dd2676c2dc3c4b8bdb9cc1d4db34880bdacbd15ada67937eda3bba91da117184d980a4dad94878acd92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d64c5e49d6324223d54dbb4ed4f48d21d4a2d4acd33a43c5d303e22ad2e7ae7fd220727dd1bae1c4d18f0176d170931fd157a9bfd134612bd0c5d5bfcfe6e6c3cf7e006acee80324cee4c0d7cecdbb2dcdfdc547cd1d64afcb9ed109cb82b72ccaa8a944ca30b375ca247a61c9d64155c9c2ec3ac9a9074bc93813c2c8f9ad78c8df9adec8ca003f
  | 8, 9 => 0xff8781e4ff350b83fea82cddfe1aa226fd95197efcfd74c7fbd7cab9fbb7c077faea3f8cfa3b72c5f88aecd1f8213c27f81e769cf7e6fda7f7705476f6e3b16bf5d284e5f5b7f4c5f4e5aef1f4d26aa8f4abbd70f43e127df412b20ef2d80fa1f2b86089f2301733f1551f9cf00a7f76efd70c9eefac982cef463ff4eeed9b24eeeb9debeeddb2bbee43f5cfedaebc5debedfa60eb9a0147eb96dffceb6e52dfe9f35729e8d3dd55e8975068e86b9dcae8083267e7ab06f8e7ab016fe7a23e5ee6c9add1e6b6c017e60659a2e5d309aae5b3348ae59728e6e591dc4ae548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e37423f2
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c9544dabc56e85b2c2f82f95b777c4cfb398956eaa83b7faa4f402a5904481bd867a875885e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe41acd78dd19d93785158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0faf0faf00000000000000000fff0fff0faf0faf0ee00ee00aa00aa00ffffffff00000000cccccccc00000000fff0fff0faf0faf0fff0fff0faf0faf0ffffffff00000000cc00cc0000000000ffffffff00000000ffffffff00000000fff0fff0faf0faf0cc00cc00c800c800ffff0000ffff00000000000000000000
  | 0, 1 => 0xfafafafafafafafa0000000000000000ffffffffffffffff0000000000000000ffffffffffffffffcc00cc0088008800ffffffffffffffffcc00cc00cc00cc00fff0fff0faf0faf0fef0fef0faf0faf0fff0fff0faf0faf0ff00ff00aa00aa00fff0fff0faf0faf0cc00cc0088008800ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xfafafafafafafafafafafafafafafafafff0fff0fff0fff00000000000000000f0f0f0f0f0f0f0f00000000000000000cc00cc00cc00cc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00aa00aa00ee00ee00aa00aa00ffffffffffffffffccccccccccccccccfff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffff00000000ff00ff0000000000ccccccccccccccccccccccccccccccccff00ff00aa00aa00cc00cc0088008800cc00cc0088008800cc00cc0088008800fff0fff0fff0fff0cc00cc00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 4 => 0xcccccccc88888888cccccccc88888888fffff0f0f0f0f0f0fffff0f0f0f0f0f0cccccccc00000000cccccccc00000000ffffffffffff00000000000000000000ff00ff00ff00ff0000000000000000000000000000000000ffffffffffffffffff00ff00ff00ff00cc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 5 => 0xff00ff00ff00ff33ff33ff33ff33ffccc0ccc0c8c0c8c0cc00cc0088008800ff00ff00ff00ff00cc00cc0000000000f0f0f0f0f0f0f0f0c0c0c0c000000000ffffffff0000000000000000000000000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 6 => 0xffffffff33ff33ffffffffffffffffffaaaaaaaaeeaaeeaaaaaaaaaafaf0fff0faf0fff0faf0fff0faf0fff0ffff0000ffff0000cccc0000cccc0000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000fff0fff000000000fff0fff000000000fff0fff0faf0faf0ccc0ccc0c8c0c8c0
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000ffffffff00000000ffffffffff00ff00fa00fa00ff00ff00fa00fa00ffff0000ffff0000ffff00000000000000000000ffffffff33333333fffffffffff0fff0faf0faf0ff00ff00fa00fa00
  | 0, 8 => 0xffff0000fafa0000ffff0000fafa0000fff0fff000000000ff00ff0000000000ffffffffaaaaaaaacccccccc88888888ffff0000ffff0000cccc000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ee00ee00cc00cc00cc00cc00000f000f050f050f000f000f050f050ff0f0f0f0f0f0f0f0c000c000c000c000
  | 0, 9 => 0xfff0fff0fff0fff0ccc0ccc0ccc0ccc00000ffff0000ffffffffffffffffffffffffcc00ffff0000cc00cc0000000000ff00ff00fe00fe00cc00cc00cc00cc00fffffffffafafafa0000000000000000ffffffff00000000cccccc0000000000fa00fa00fa00fa00fa00fa00fa00fa00ff00ff00fa00fa00fe00fe00fa00fa00
  | 0, 10 => 0xffffffffffffffffcccccccc00000000ffff0000fafa0000fefe0000fafa0000fefefefefafafafacccccccc0000000000ff00ff55ff55ff11ff11ff55ff55ff000f000f050f050f00ff00ff55ff55ffffff0000ffff0000cc000000cc000000ffffffffaaaaaaaacc00cc008800880000ff00ff55ff55ff00ff00ff55ff55ff
  | 0, 11 => 0xff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000fcf0fcf0f8f0f8f0cc00cc0088008800ffffffffffffffffff00ff00aa00aa0033333333333333333333333333333333
  | 0, 12 => 0xffffffffffff0000ffffffffffff0000cccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fafa0000fafa0000fafa0000fafa0000ffff0000ffff0000ffcc0000ffcc000000000000555555553333333377777777
  | 0, 13 => 0xffffffffffff0000ffffffff00000000ffffff0000000000ff00ff0000000000ffffffffffffffffcccccccc8888888800ff00ff00ff00ff00cc00cc00cc00ccfafafafafafafafac8c8c8c8c8c8c8c8aaaaffffaaaaffff0000000000000000ffff0000aaaa0000ffff0000aaaa0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 14 => 0x555555551111111155555555ffffffffffffffffffff0000ffff0000ffffffffffffaaaa0000000000000000ffff0000ffff0000ffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaffffffccccaaaa8888cccccccc88888888ffffccccffff0000cccccccc00000000ffffff0000000000ffffff0000000000
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffff00000000ffffcccc00000000f0f0f0f0f0f0f0f0ffffffffffffffffffff0000ffff0000ffff0000aaaa0000fffffffffefefefeccccccccccccccccff00ff0000ff00ffff00ff0000ff00ff00000000000000003333333333333333ff00ff00ff00cc00cc00cc00cc00cc00
  | 1, 0 => 0xffff0000fafa00000000000000000000ffffffff00000000fcfcfcfc00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fffffffffafafafafffffffffafafafafffff0f0f0f0f0f0fcfcf0f0f0f0f0f0cccccccccccc0000cccccccccccc00000000ffff0000ffff0000cccc0000cccc
  | 1, 1 => 0xfff0fff0f0f0f0f0ccc0ccc0c0c0c0c0ffffffffcc00cc00cc00cc00cc00cc00faf0faf0faf0faf0fff0fff0fff0fff0fffffff0f0f0f0f0fffffff0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff00ff00cc00cc0088008800
  | 1, 2 => 0xffffffffffffffffffffffff00000000ffff0000ffff00000000ffff0000ffffffff0000ffff0000ff000000aa000000fffffffffafa000000000000000000000000000000000000ccccccccccccccccffffffffaaaaaaaacccccccc00000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000
  | 1, 3 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffcccccccc55555555cccccccc55555555ffffffffccccccccccccccccccccccccffffffffeeeeeeeecccccccccccccccc0000ffff0000ffff0000000000000000ffffffff00000000ffff000000000000ffff0000fafa0000ffff000000000000
  | 1, 4 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffff0000fafa0000f0f00000f0f00000ffffffff00000000ffffffff33333333ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ff00ff00aa00ff00ff00ff00aa00ff00fffffffffafafafafefefefefafafafa0000ffff0000ffffcccccccccccccccc
  | 1, 5 => 0xaaaaaaaaaaaaaaaacccccccccccccccc00000000ffffffffffffffffffffffff00000000ffffffffffffffff00000000000000000000000033ff33ff33ff33ffffffffffffffffffcc00cc0000000000fffff0f0fffff0f00000000000000000f0f0f0f0f0f0f0f0cccccccccccccccc0f0f0f0f0f0f0f0f0000000000000000
  | 1, 6 => 0xffaaffaaaaaaaaaaeeaaeeaaaaaaaaaaffff0000ffff0000ccccccccccccccccfffffffffafafafaccccccccc8c8c8c80000ffffffff00000000ffffffff0000fffffffff0f0f0f00000000000000000cccccccccccc0000cccccccc00000000fffffffffafa0000fffffffffafa0000ff00ff00ff000000ff00ff0000000000
  | 1, 7 => 0xffffffff00000000ccccccccff00ff00ff00ff00cc00cc00ff00ff00ffff0000ffff0000fcfc0000fcfc0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0aaaaffffaaaaffffaaaaffffaaaaffff000f000f000f000f000f000f000f000fffffccccffffcccccccccccccccccccccf00cf00cf00cf00cc00cc00cc00cc00
  | 1, 8 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ffccffccff00ff00ff00ff0000000000cc00cc0000000000ccccccccffffffffccccccccffffffff0000000005050505ffffffffffffffffffff0000fafa0000fafa0000fafa0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00000ffff0000ffff3333ffff3333ffff
  | 1, 9 => 0x555555550000000055555555ffffffffffff0000cccccccccccc0000ffff00000000ffffffff00000000ffffffffff00ffff0000ffffff00ffff0000f0f0f0f0f0f0f0f0f000f000a000a000ffffffffffff0000ffffccccffff0000ffff000000000000cccc000000000000ffff0000ffff0000ffff0000cccc0000
  | 1, 10 => 0xffffffffff00ff00cccccccccc00cc00ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffaaaaaaaaffff0000aaaa0000fffffffffafafafaffffffff00000000ffff0000aaaa0000eeee0000aaaa0000ffffff00ffff0000cccccc00cccc0000fffffafafafafafa0000000000000000
  | 1, 11 => 0xff00ff00ff00ff00ff33ff33ff33ff330000000055555555ffffffffffffffffccccccccc8c8c8c8ccccccccc8c8c8c8ff00ff00ff00ff00fc00fc00fc00fc00ffffccccffffcccc00000000000000000000ffff0505ffff0000ffff0505ffff33333333222222223333333322222222ffffff00ffffff00cccccc00cccccc00
  | 1, 12 => 0xffffffffffffffffff00ff0000000000ffff0000fafa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3cc00cc0000000000cc00cc0000000000ff00ff00ff00ff0000ff00ff00ff00fffffffff0ffff00000000000000000000ffffff00ffff0000ff00ff0000000000ffccffccffccffcccccccccccccccccc
  | 1, 13 => 0xfff0fff0f0f0f0f00000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f005050505050505050505050505050505fffff0f0f0f0f0f0ffff000000000000fff0fff0fff0fff0fcf0fcf0fcf0fcf0ffffffff00000000ffccffcc00000000ffff0000ffff0000ffff3333ffff3333aa00ff00aa00ff00ff00ff00ff00ff00
  | 1, 14 => 0xffffffff0000000000000000ffffffffffffffffffffffffcccccc00cccccc00fff0fff0f0f0f0f0fcf0fcf0f0f0f0f033333333000000003333333300000000ffffcc00ffffcc00cc00cc00cc00cc00faf0faf0faf0faf00000000000000000f0f0f0f0f0f0f0f03333333333333333ff00ff00ff00ff00ff00ff00cc00cc00
  | 1, 15 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffaaaaaaaaaaaaeeeeaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffff00ffff00000000000000000000ff0000ffff0000ffff0000ffff0000ffffffff00ffff0000ffffcc00ffff0000ff00ff00ff000000ff00cc00ff000000fafafafafafafafafa00fa00fa00fa00
  | 2, 0 => 0xffffcccc00000000cccccccc00000000000000000000000033333333ffffffffffff0000ffff00003333333333333333aa00ff00aa00ff00aa00ff00aa00ff00f0f0f0f0f0f00000f0f0c0c0f0f000000000ffff0000ffffffff0000ffff0000ff00ff00aa00aa00ff00ff00ff00ff00ccccccccaaaaaaaaccccccccaaaaaaaa
  | 2, 1 => 0xffff0000aaaa00000000000000000000000000ff0000ffff000000ff0000ffffaaaa0000aaaa0000ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00fafafafa00000000fafafafa00000000ffffff00ffffaa00ffffff00ffffaa00fafafffffafafffffafafffffafaffffccccccccddddddddccccccccdddddddd
  | 2, 2 => 0xff00cc00ff00cc00cc00cc00cc00cc0033333333333300003333333333330000fffffafaaaaaaaaafffffafaaaaaaaaafffffffffafafafafafafafafafafafa000000000000fffffffffffffffffffffffffafafffffafafffffafafffffafaffffffffffffccccccccccccccccccccccffccffccffccffccffccffccffccff
  | 2, 3 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0fafafafafafafafafafafafa00000000ffffffffffffffffccccccccffffffffccccccccffffccccccccccccffffcccccccccc00cccccc00cccccc00cccccc00ccccccccccccccccccccccccffffffff0000000000000000cc00cc00cc00cc00ffffffffff00ff00ffffffffff00ff00
  | 2, 4 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaacccccccccc00cc00cccccccccc00cc0000003333000033333333333333333333ffff0000ffff0000ffffffffffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffffccccffffccccffffccccffffccccffffffffffffffff000000000000ffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 2, 5 => 0xffffffffaaaaaaaaffaaffaaaaaaaaaa05050505050505050000000000000000ffff0000ffff000000000000ffff0000ffffff00ffffff000000000000000000ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ffffffff00000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 2, 6 => 0xcccccccc00000000cc00cc0000000000f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000ffffff00ffffff00ff00ff00ff00ff000000ffff5555ffff0000ffff5555ffff0505050505050505ffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000
  | 2, 7 => 0xfffafffafafafafafffafffafafafafaffff0000ffff0000ff00000000000000cccccccccccc8888cccccccccccc8888aaaaaaaaaaaaaaaaffffffffaaaaaaaa33003300330033003300330033003300c0c0c0c0c0c0c0c0ccccccccccccccccffffaaaaaaaaaaaa00000000000000008888888888888888cccccccccccccccc
  | 2, 8 => 0xff00ff00ff00fffafafafafafafafaffffffffffffffffffff0000ffff0000fafa0000fafa0000fffffffff0f0f0f0ccccccccc0c0c0c00f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffffffffccccccccffffffffcccccccc
  | 2, 9 => 0xffff0000f0f00000ffff0000f0f00000aaffaaffaaaaaaaaaaffaaffaaaaaaaafafa0000fafa00000000000000000000fffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffcccc
  | 2, 10 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaafffffffffffffffffff0f0f0f0f0f0f0f0fafafafafafafafafafa0000fafa0000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a00f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 2, 11 => 0xffff000000000000ffff00000000ccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000ffffffaaaaaaaaaaffffffaaaaaaaaaaff00ffff0000ffffff00ffff0000ffffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccccffffccccffffcccccccccccccccc
  | 2, 12 => 0xffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000ffffffff00000000fffffffffffffffffffffff000000000fffffff000000000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555cccccc00cccccc00cc00cc00cc00cc00ffffffff0000ffffffffffff0000ffff
  | 2, 13 => 0xffffff00aaaaaa00ffffff00aaaaaa0000000f0f0f0f0f0f00000f0f0f0f0f0fcccc0000cccc0000ccccccccccccccccfffffffffafafafaf0f0f0f0f0f0f0f000000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffff
  | 2, 14 => 0xccffccff00000000ccffccff00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f0f0f00000f0f0f0f000000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc33333300333333003333330033333300
  | 2, 15 => 0xcc00cccccc00cccccc00cccccc00ccccffccccccffccccccccccccccccccccccaa00aa00aa00aa00ff00ff00ff00ff000000cccc0000ccccccccccccccccccccffff0000ffff0000ffffff00ffffff00aaaaffffaaaaffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffaaaaaaaa
  | 3, 0 => 0xffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 3, 1 => 0xcccccccccccccccccccccccc88888888aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff33003300330033000f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 3, 2 => 0xffffffffaaaaaaaaff00ff00aa00aa00fffff0f0fafaf0f0fffff0f0fafaf0f000000000fafafafa00000000fafafafa33333333333333333300330033003300ff00ff00ff00ff00fffffffffffffffffffafffaaaaaaaaafffafffaaaaaaaaaffccffccffccffccffccffccffccffcc05050000050500000505000005050000
  | 3, 3 => 0xcc00cc00ffffffffcc00cc00fffffffffffffcfcfffffcfcccccccccccccccccff00ff00ff55ff55ff00ff00ff55ff55fffcfffcfffcfffccccccccccccccccc0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffffffaaaaffffffffffffaaaaffffcc00cc00ff00ff00cc00cc00ff00ff00
  | 3, 4 => 0xfffff0f0f0f0f0f00000000000000000ccffccccccffccccccffccccccffccccffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 3, 5 => 0x3333333300000000cccccccc00000000ccccccccccccccccaaaaffffaaaaffffaaaaaaaaaaaaaaaa0000ffff0000ffff0000fffffffffffffffffff0ffff0000fffffff0ffff0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000
  | 3, 6 => 0xffffccccaaaa8888ffffccccaaaa8888ffffffffffffffff00000000ffffffffffffff00ffffff00ffffcc00ffffcc00aaff0000aaff0000aaff0000aaff0000fffffffffa00fa00fffffffffa00fa0000000000ffffffff00000000ff00ff0033333333330033003333333333003300fffffffffff0fff00000000000000000
  | 3, 7 => 0xff00ff00ee00ee00ff00ff00ee00ee00aaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffffff0000ffff0000ffff0000cccccccccfcfcfcfcccccccccfcfcfcf00000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0f
  | 3, 8 => 0xfffffff0fffffff00000000000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaafffff0f000000000fffff0f000000000fffffffffffffffffcfcfcfcfcfcfcfc0000000055550000000000005555000000ff00ff00aa00aa00ff00ff00aa00aa000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0
  | 3, 9 => 0xfafafafafa00fa00fafafafafa00fa00ffffffccffffffccccccccccccccccccfff0fff0f0f0f0f0ff00ff00000000000000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00ffffffffffffccffcccccccccccccccccc
  | 3, 10 => 0xffff0000000000000000000000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555ff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccf0f0f0f0f0f0f0f000000000f0f0f0f0ff000000ff0000000000000000000000
  | 3, 11 => 0xfffffafafafafafafffffafafafafafaccccccccccccffffccccccccccccffffffffffffffffffffffccffccffccffccf0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f000000000000000000000fafafa00fafafa00fafafa00fafafa00ffffffff05050505ffffffff05050505fefefefefefefefecccccccccccccccc
  | 3, 12 => 0xffffffffff00ff00ff00ff00ff00ff00f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff00ff00ff000000ff00ff00ff0000cccccccccc88cc88cccccccccc88cc88ffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaafafac8c8fafac8c8fafac8c8fafac8c800000000050505050000000005050505
  | 3, 13 => 0xff00ff0000000000ff00ffffffff00ff00ff00ffffff00ff00ff00ffffffffeeeeeeeeffffffffeeeeeeee0000ffff0000ffff00ffffff00ffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffffffffff3333333300000000
  | 3, 14 => 0xfffafffafffafffafffafffafffafffa00000000333333333333333333333333fff0f0f0fff0f0f0fff0f0f0fff0f0f00000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafcfcfcfcfcfcfcfcfcccccccccccccccc
  | 3, 15 => 0xff00ff00ff00aa00ff00ff00ff00aa0033303330333033303330333033303330ffffffffffffcccc00000000000000000000ffff0000ffff0000ffff000000000000000000000000cccccccc0000000000ff00ff00ff00ff00ff00ff00000000fffffffffcfcfcfcccccccccccccccccf0f0f0f0f0f0f0f00000f0f00000f0f0
  | 4, 0 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff0000000000ffffffff00ff00ffffffffff0505ffff0505ffff0505ffff0505ffff0000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccf
  | 4, 1 => 0xffffffffff00ff00ffffffffcc00cc00fffffffff0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffff0000ffff0000ffffaaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00fffffffffffffffffafafafafafafafa
  | 4, 2 => 0xffffffffff000000ffffffffff000000f0f0fffff0f0fffff0f0fffff0f0ffff000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff0000000000003333000033330000333300003333
  | 4, 3 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f00000000333333330000000033333333ffffccccccccccccffffcccccccccccc
  | 4, 4 => 0xffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 4, 5 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fefefefefefefefefefefefefefefefefff00000fff00000fff00000fff00000ffffcccc00000000ffffcccc00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 4, 6 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb00c00302805000c020240030200301cc0601400301003000c02004003
  | 4, 0, 0 => 0x601300c004020060140e40200400c0e40401700c0040201700c164048050001540081400007404c1200c0040080803407400808030074008080040e40080a0440040201000c0f40200b00c0e40080403400400804030004
  | 4, 0, 1 => 0x201d0700740200a0140e4008080240e40081b0001540081a0000740081706400406005000154
  | 5, 0, 0 => 0x202017030165000020200a0b80e5000080b42c0802b50001804c050a80e500008060050a40e50000204c210000f50000204c190800050001300c200a000500022008080281c5000020200a09c0e50002607c250802450001300c200002350001804c05038005000220080804c1b500002084200001550001f07805000155
  | 5, 0, 1 => 0x130b4200ac0050000204c1b03800500002020040340e50001804c050d00e500002020040300e5000020401703000500022008080101450000508028000155000020601100015500033008210001550000807c050c815500808010310680e60001f00c20000155000020200a0940e500002020180c00e5000020802f000155
  | 5, 0, 2 => 0x50842000015500008010180140e50000807c0b0140e50000204c1b0a80e50000205c140001650000804c120e40e500002020380700e5000020201b0a40e50001f04c200dc005000020281c0380050000207c1c00007500013084030800050001f04c3600c005000020d4140a80e500002060130340050000206013030005
  | 5, 0, 3 => 0x80281c0f00e50001f0fc050800050001f0f80508000500002010140a80e500008048050f40e50001f00c200a40050000804c1b0f00e5000080ec130140e5000020200a0500e50000204c3406c0e5000020200a0440e500002010140380050001f04c050c8005000020281c0a80e500002020210c81550003a07c1300c205
  | 5, 0, 4 => 0x2020140380750000207c45000155000020201f0c00e5000131102d0802b5000020204307007500002020420c815500008010140f00e500002020141040e50000800c400802350000204c210c80050000804c1200c0e5000020200a07032500022008080101a500008060130e40e50001d04c210800050001804c250ac005
  | 5, 0, 5 => 0x20b42000015500002020131304b50001f04c4a0800050000211c100500e5000020200a0700e500008040490140e500008120130140e500008060050f40e5000020fc210800050000802c120140e5000020f82108000500022020130480550000807c1300c0f50004707c130140e500808028460700e60000804805038155
  | 5, 0, 6 => 0x20101a0a80e50000207c13144005000080101f0140e50000204c420c80050001f04c03080005000080601300c0e50000804c051400e500002020100504b5000020200a0680e50000208440080005000020204913c0e50004e07c1300c205000080401700c0e5000020101a0380050000807c130144b50001f04c4d0802b5
  | 5, 0, 7 => 0x20201c14c0e5000220201804c05500008074170701650001f00c400800050001f014200001550000800c2008c1550000806005038155000020201b0f40e5000210803c000155000130480503800500808010310500e60000211c130840e50001300c5208023500002020100300f50004e07c05080155000020601c000075
  | 5, 0, 8 => 0x1f158130140e5000020201a0380750001004c03080005000080101d0700e50000807c131542b50001f080390001550001f04c050000f5000080101a0f00e500013048050a80e50003307c1300c0050000804c051500e5000020201a1040e500002020170640e500002020130844b500008048050a40e50000804c03080165
  | 5, 0, 9 => 0x80b4200ac1550001f05c1300c005000020201b03815500002020181680e5000020205907007500013048050d00e5000020200a1600e50003307c050001550004e00821080155000080601315c2b5
  | 6, 0, 0 => 0x3a07c13198200ad80000808084201940e6000020201804c1c12d80007c050d0200a40e6000020201f114290398000201f190050800e60000807c630142003980000808040620500e60006107c13014200398000080807c131800e60003a17c13070200ad8001785d04c1c0802460000211c1f04c5c0398000880807c130142060000000821080000554000080816c210800e6
  | 6, 0, 1 => 0x330201f04c030398000081f04c450a80e60004e0081f04c1c1a98000081f030200a40060001f094200ac00055800008101241c038006000081a41f04c050398000cc02020130bc0e6000021a00804c210398000080805c130840e600002084200a40e0018000880202018070156000020201809c0e055800008130b4200380060000207c350702a03980019c5e060130700e6
  | 6, 0, 2 => 0x207c130704b0018000081f04c72038006000080401300c200398000201f0741315c2060000807c200e40e0558000201f04c050380f600033020130142803980007c131c4200ac0060007007c130702009186f07c6e04c1c0800e70000210c130842000180000808060131b40e60000804c050806c03980002010074170700e600002020130846b039800088020201804c276
  | 6, 0, 3 => 0x80601d04c1c0398000081f04c1c0006a60001f04c57110200ad80000808040170840e60004e0081f04c1c0c98000080804c780802460000207c17070000598000201804c1a0f00e60000807c13014770398001d81f04c05080006000021a41f04c1c1d58001d01f04c050800e6000020201f04c5c12d8000880807c130803960000807c13014730398000205f16c1c0802b6
  | 6, 0, 4 => 0x20203d0802f0398000081c084200001560000807c050b02003980000826020180700e60000804c1e0142803980000808040140380f600002020180940e0558000080807c131ec4b6000020201f04c570c98000084707c130440e60000804c1e048050398000207a04c1c0800e6000020201804c790398020981f07020038247000020202d0802903980000002020040680e5
  | 6, 0, 5 => 0x2020180443d0398000081804c580380060000207c13114340398000cc02020210f40e600002040490702a0398001f80804c210800e60000211c1f04c140398001f4220201f0142060002200808060130958000201f124130140e600002084200a42a03980007c110803c0001560000204c1c1400e0018001d0220081804c1c6000021f01804c1c039800008130b4200a80e6
  | 6, 0, 6 => 0x20101f0700e0018001381f04c050800e600808010310601c039c00088330201f04c0560000807c840142003980007c13014200ac00600002020101241103980000813084520800e6000830080804c210398000201f208050800e60005e07c1320420091800020050f4200a00e60001f04c05080800398000080807c7f070326000330201f0140e0558000201f04c570802b6
  | 6, 0, 7 => 0x13084200f00e0018000201f224050800e6000020201f04c1112d8000cc02020132200e60000807c1704c030398000201f04c450f00e6000020201804c1c09180000808030400802360000207c130700e21d8000208604c210800e60000207c130702a12d80000808188130840e6000020201704c2f0398000080804c212140e60000804c21080390398000cc02020131080e6
  | 6, 0, 8 => 0x20201f04c1412d8000081f04c8e080006000220080804c21081800088020208d07c1c6000220201f04c1e0158022301f070200380070000207c570800005588b0c41f070200380070088a07c1c0800e001c0007c13030200f0006000020201c0a4500398000201704c050a00e6000080741c080230558000080808420038156000020201f0281c0398000201f07805038156
  | 6, 0, 9 => 0x804c050802f039800088020201804c936000020201f04c920398000081804c910700e60000204c1c1402a0398000000804c120140e5000020d0210802903980000818240130700e60000202064084200398000080818c210800e60000218413084200398000080807c8f0800e60001f04c050800e00180000808060580a40e6000670981f094200398000201300c20038236
  | 6, 0, 10 => 0x80601304405039800008081a4130840e60000207c13070202598000cc0804c050840e60003a07c13094200ad8000080804c111400e600002060131602a039800008180700e000156000020609504c1c0398001f4020201f0700f60004707c130703c0398000080807c130709460000211c1f04c1c12d8000cc020201303023600008074130702005980000808060130140e6
  | 6, 0, 11 => 0x8040490703c0398000080804c210380f60000817c1c0802b0558000080804c190800e600008084200a43c039800008080603f0700e60009907c13094200018000201300c200a00e6000020101f0702a039800020130b4200f00e6000022601f04c1c039800008080603e0700e6000220081804c1c0018000081804c270380060009702013084200ad8000880807c050f4206
  | 6, 0, 12 => 0x804c570b4200ad8000cc0807c1315c2b6000220201f05c1301580002013078050840e6000021d8130842000180000808070280c815600074008130842003980007c13080390380060000207c9c0800005580004c210802a0f00e60000807c05080290398000080807c130300f6000020201f26c3205580007c13014200389a6000020200407c110398000080807c580c8156
  | 6, 0, 13 => 0x20601c0a80e0558000201f284130140e600002020200bc0e0558000081f04ca00800e600008014210f4200398000880202018070296000020201809c290398000082611c1f0700e60000807c130149f0398002780807c130140e60001f04c050802a0398000cc08060130140e60000807c130703c12d8001380207c110801560001f04c03148200398000080807c132740e6
  | 6, 0, 14 => 0x204c21080800398002940804c210800e60000207c110800005580008802060130702a6000020601309c2a0398000080806011038156000220080804c200bd8000cc0202021038156000082901c080a30558000201f00c200381560002200808040170518001f4220080808420600002288130702a03980007c25080290ac0060000804c12070050398000081804c25038006
  | 6, 0, 15 => 0x2020180500e0558000080807c1c1040e60000207c132981c03980007c130949f0ac006000020981f07020091800088020201804c1160003307c130140e0018001380204c210800e6000220cc02020130858000080805c130302360000807c200e42903980000808210210800e60000804c1c1403c03980000813084200ac006000220201f04c030818000200508028038156
  | 6, 1, 0 => 0x202013080ac08d800088020201804c1460001f04c200e42a0398000201f04c052ac206000020201f09c3205580004c34084200f00e60000807c13014202a9800088020201f2a42060004e0081f04c0c08180000808040170300e60000805c13014210398000201f01420038a860002202013014200a1800020a704c050800e60007d008080601c0398000201804c580f00e6
  | 6, 1, 1 => 0x2020131141b03980000808060130340e6000020201804c0c03980007413070200002360000204c210800e00180007c1307805038006000020200404c140398000080807c131b4326000021a41f1901c039800020130b4200382b60000202018094290398000080807c131140e6000020201804c1c1d58000200407c1c0f00e6000ad0201f04c1c08180000808224210800e6
  | 6, 1, 2 => 0x7e07c130d0200398000080807c1c03807600022008080843d08180002013014730a00e60000804c2100c20039800008131102d0800e600002020130441b0398000cc0807c050a40e6000020e81804c1c0398000081804c250a80e60006f0981f070200398000081f04c110000f60000207c13030200018000201f04c3600c0e60000807c1704c570ad88b0081f07020000167
  | 6, 1, 3 => 0x1f04cb20802b0018000081303052080236000000201804c0503940025c0807c1300c206000020201f094320558002c45e07c130700e6000080601c0f00e0558002c013070200ac0060000807c13080370398000cc1f04c050a80e6000020204305c1c059800088020201f04caf6000220201f014200558020201f04c030800070001f0143d0800e0018002b80807c1315c206
  | 6, 1, 4 => 0x1f04c660802b00180007c1704c05038006000220080805c130858000081f04c580c800600002020170500e05980007c13070202d00e60005f04c1c0802b00180000808084200a40e60000807c1e01429039800008080601c0f40e6000220201804c1c0f180000813084200389a6000080601309c3c0398080c41f07020038b370001f04c34080390398000087c07c13070326
  | 6, 1, 5 => 0x807c132dc05039800008080302008c15600002020130849f0398000201f04c710802b60009e0080804c210398000081f04cb60800e60000211c1007c1c03980000813084200a80e60000204c1c0a03200180007c13078050a80e60000804c57080280ad8000080807c132d40e6000330081f044000558000081f04c9b0c8006000020201816c1c0398000cc020201306c0e6
  | 6, 1, 6 => 0x2202013014210818001d02207c130142060005e174640702003980007c050f4200a80e60000202049070ba0398000081005c1403800600002060132e40e0018000980807c050800e60000202018070320558000200508420038156000020201f04c1c12d8000080807c131c80e60000207c0c10020001800008082e020038a86000020200410c1c0398000081807029038006
  | 6, 1, 7 => 0x2060130440e00180008802020040601c600033008130840e0018000201804c250f00e60000804cbe0803c039800290130702028c0060000807c130140e0c980007cbd04c050800e600002020172f01403980007c1300c2003800600033008080281c03980007c13014bb0a80e60003307c13014340398000081f08079000156000020201303020059800008130802f038006
  | 6, 1, 8 => 0x1f05c130142a0398000081804c14038006000020201007c1c12d80007c13014203000e60000207c210800005580002013084202fc0e60000207c1c0c8000558001781f04c250802460000806013070050398000201f15c200ac1560000202013084202a98000081f04c0308000600013014200a00e0018000cc0207c1303000600002020210800e2a18000201f04c250ac0f6
  | 6, 1, 9 => 0xcd07c13070200398003301f04c050800e6000020201832c1c0398003281f04cc90800e6000c807c13014200398001bc1f31c1c0800e60000207c1309c3200180007c13078050d00e60000831813314200398000201804cc40f00e600002040130302000180030c020201f04c1c6000020201804c9b0398000201f04c050802460000207cc204c1c0398000086907cc10700e6
  | 6, 1, 10 => 0x67178130842003980002013084200f00e60001f04c910142003980007c9004c050800e60001f014340f4200398000080807c450f40e600002040170502a03980000808060110a40e60003300808084290398000cc02020130b40e60000807c03080290398000205d04c050800e60000810c130142008d80000818070290a80e600002020200bc2903980007c13014440800e6
  | 6, 1, 11 => 0x8260201f0700e341c00000020201306c0e50000807c13014200398001381f04c250802b60003300808010140398000081804c110a80e60000202018050290398000cc0204c210a80e60000807c13014cf03980007c1300c200a80e60001f01420038000558000880202021080156000020843d0800e00180002005080290a00e60005e07c1333820039800008130802f0a80e6
  | 6, 1, 12 => 0x1f0440508000055800008140800008c1560000207c13094320018000081804c140a80e60001f05c1301434039800060130703c0380060000207c1c0a8320558000201f04cd20140e60000807c3f014200398000081f04cd10800e600013014200a02a0398000201f0f8050800e60000207c05080000558000881f04c05080006008080103107c1c039c00088020203b04c1c6
  | 6, 1, 13 => 0x82901335c20039800000020200a0700e5000020201f05032055800358d504c050800e60000204c14080000598000201d04c210800e600002020181901c039800008110802800015600008060130940e0ad8000081f05c130300060000807c570b0200ad800008d407c13070006000020201f044320558000201f04c030800060000205c130840e00180034c0807c130702b6
  | 6, 1, 14 => 0x2060130703200180004c05084200380060000807c130142036d80007c050802a0381560000207c13070da0398001d02200813084206000020201804cd9039800008210f4200a80e6000970201804c1c0ad8000880807c050802960000807c1308039039800008130d0200bc0e60000204c0c0800008d8000081f04c202b0006000020980808420039800008d504cd80800e6
  | 6, 1, 15 => 0x20201304811039800008040601c0380060002207c13014200a98000084707c133740e60001301434080280398000080804c450a00e6000020201704c2d039800020130300308023600002020130840e0c9800008bd04c210800e60000837013014200398000081804c110d00e6000080601c0a43c03980000813084bb0a80e600033008130d021039800008080601a038156
  | 6, 2, 0 => 0x807c050800005581f1b813070200ac0070000204c21080c00398001f40807c050800e60000204c0c080280018000081f38020000156000021d81804c1c0018000083a07c13070326000740081804c1c039800060130702a0f00e60000804c200bc3c039800020df04c050800e60009e0880807c130158000201005c140f00e6000de0080807c1c055800088020201804c1a6
  | 6, 2, 1 => 0x20200c0802908d8000080804c1c080e360000232013084200398000081f04c1c080e26000020201f04c550398000201f04c120140e60001f04c570802b0018000081f04cab0802a60000202013084200918000084707c131600e6000020200a0601c03980007ce104c1c0802b6000020200404c1a0398000201804c110f00e600033020130843c0398000081704c210a80e6
  | 6, 2, 2 => 0x20201f04cdd12d8000089004c210800e6000020d0210f42003980000813030200a82360007d088020201807180000002020040500e50000807ce5014200398000001f04c03080005000020201804cc403980002005084200a40e600008060130503c039800020130142d0800e60001f04ce40802b0018000201f0703c0c81560000211c13070280398000cc0807c130140e6
  | 6, 2, 3 => 0xe907c13014200398000080804c2133c0e60004e0081804c1c039800138023a0130700e60000208420038000558000082607c620700e6000020201f16c1c0c98000201f39c1301420600002060130702b0018000e81f04c050800e600013014210802a0398000081f04c1c3980e60001d240130702008d80000813244210800e60001f014340800e0558000080807c45038156
  | 6, 2, 4 => 0x207c1c0a4320018000080807c131604b60001f07413044200018000201f15c200a42b6000020201804c57039800008080f8210800e600002020eb05c210398000880204c21080006000020ec130700e0018000081f030200001560003307c130942b001800020ea04c210800e600002010180702a0398000201f04c1e0140e60002207c1301434081800088020201f04c456
  | 6, 2, 5 => 0x207c1c080003bd80007c1315c200a82b600002020183041c039800020ee07c050800e600002020130702812d8000081f04cb90c8006000330201f04c3903980000811084200001560000807c13014ed0398000081704c340840e60000229c130d0200398000201d0fc1c080236000020203f0842003980000808010180440e6000673b01f07020039800020210f4200f00e6
  | 6, 2, 6 => 0x220080804c2d08180000808040143b40e60000807c05080650398000080807c203c40e60000805c130843c039800008080b4200381560000007c05080000554000201f16c050800e60000207c1304432001800020f004c050800e6000220084707c130718000201f04c052ec0e60000211c1f04c27039800008e804c1c0380060000807c1315c9f0ad800008080607f0700e6
  | 6, 2, 7 => 0x807c130146b0398000201f3d4050800e6000020201804cf403980207c133cc200ac007000020201804c9c03980008802020101241c600002084200a80e0558000080807c1c038f26000680201f04c050398000201f05c130140e60001f014200a40e00180008802020210802960001301434084200398000080804c450840e60000207c13050320018000201f04c1e0e40e6
  | 6, 2, 8 => 0x2020041641c0398000201f0f4200e40e60000817c1301420039800008080601c1040e600002060130700e2698000201f04c1c080f7600002060130680e001800278220080804c216000220081f04cb608180010c1f04c050800060000804c0c0803c08d8000880204c210802a60000202021100200398000083b04c1c0a80e60000204c0c084200018000081f04cf6080006
  | 6, 2, 9 => 0x20201804c450398000201007c170140e6000023ec13070200398003e81f04c050800e60001f05c130942b001800020040601c0f00e60000202021080000558000084707c130940e6000020201804cb90398003780207c130700060007d00808084200398000086907c13070246000083e413014200398000080807c1309c4b600002020103e01c039800008080ec130440e6
  | 6, 2, 10 => 0x807c134003c0398000081f0f8110800060001f070050800005580000808394210800e60000804c0508028039800008083fc130500e60000807c1704c390398000080804c420383260000211c3b04c1c0398002b81f04c250800060000807c133f8050398000080807050038156000330080804c21039800020fd07c130140e60000207c1c080fc0558000201f074132ac206
  | 6, 2, 11 => 0x2020180700e01d8000cc0807c050f40e60002200808060131618000083a04c210800e600033008080101a039802020100c4170500e7000020202d0b020039800008080601a0a40e6000020d0210800e0558000080805c142e80e60001f014200a42a0398000080807c131440e60000207c3f0442000180008802020130705060001f04c1c0f0320018000080806058038156
  | 6, 2, 12 => 0x22008080101f0718000090207c1307020600002060130682a0398000080807c130944b60000207c130704b21d800008080601c038a8600002020130782103980020c0807c130140e60000207c131140e0018000080807c1713c0e6000020e81f04c0c0818000880204c34084206000023a4130842003980000847060130700e60002200808404130718000201f060130140e6
  | 6, 2, 13 => 0x804c200e4280398000880804c210803c60000807c1e0143d0398000203b04c1c0f00e6000020203b04c1c12d8000081804c1c0d00e60000807c13081060ad8000080804c120140e60000202013084ed0398000081f04c204140e60000204c144102a039800020210803c0381560000807c6204c050398000201f40c050800e600013094200a02b0018000201f04c052140e6
  | 6, 2, 14 => 0x807c03100200398000080804c212ec0e600083008080401403980000808060134200e60001f04c0c00c2000180002013048110140e60000807c050800e05580007c1341c200ac006
  | 7, 0, 0 => 0x20201007c171600e7000330080804c1c0840e700022008083b81f070207000330087607c130700070000242808060130700e70000207d0904c1c0a80e7000020201f070bb038157000740cc0207c130700e70003307c130702a0f00e7000000880807c130142060000207c13050bb0a80e70000204c1108028038007000023301f070200a40e7000970e81f04c1c0802b7000220080807c13070ed70000804c25080280f00e7
  | 7, 0, 1 => 0x207c13070204380e700022008084341f04c1c70000804c1c014200a00e7000330201f04c110f00e70000207c1704c110a80e7000000201804c1c0f00e6000020205d070200a40e70000207c13044203000e7000020201f04c1c0c8007000330080807c134300e7000220080807c1c0f4207000830201f42c130700e7000020201804c110700e70000202043070200a4237000020201f04c140383270000207c13070200a8247
  | 7, 0, 2 => 0x80805c130840e60000207c130d0201e40e7000020201f450130700e7000020201f04c9c0800e70000207c90070200a40e70008b0080807c130704b7001130080807c13070207000024481f188130700e7000020201f04d110800e70000204c1408028038007000020201005c1c0a00e70000804d10080280f00e7000020201f04c110802470000207cc707020038007000220080807c13070bb70000207c130700e0010f7
  | 7, 0, 3 => 0x670086907c130700e70000207c1345c200380070000810c1f04c050800e7000020201f04c204580e700033008080ec130700e70000804cc4080280f00e70000210c13070200a8237000330080807c134400e7000023201f04c110800e70000202013030210800e70083107c1307020038008000024540807c130700e7000830080807c133740e7000020201f014200a40e7000220080807c5b070207000220080807c93080297
  | 7, 0, 4 => 0x207c13070200389a70000202014080290382370000207c1346c200a80e7000020201f04d1a0800e7000330080807c133100e7000220080807c13464207000020201f0702933c0e70011800808060130700e7000021a00807c1c038157000020e81f04c250800e7000330201f04c140f00e70000207c20160290a80e7000023301f04c110800e70000217413070200a80e70000207c1704c140a80e70001f05c130703c038007
  | 7, 0, 5 => 0xde0080807c130700e700002070200a4280a80e7000220081f070200a4007000020205d04c110800e70000207c13014200a80e7008080401f04c050800e8000220081f04c930802a7000020201f478130700e7000970080804c210800e70000207cb90800e0001570007d088330080807c1c7000020204304c11080237000020201f04d1d0800e70000807c11014200a40e70000807c13470200f00e7000020201f04c14080247
  | 7, 0, 6 => 0x970201f16c1c0802b70000207c13244110800e70000207c130702a33c0e70000807c13080790f00e70000207c9004c110800e70000807c1704c250382b70000207c130d0210800e70000804013050200f00e7000020201f04d203d00e7000970080807c130302070000207c110d03d0800e7000020201f04cb90800e7000830080807c131600e70009e088020201f04c93700022008680201f04c1c70000207d1f070200a80e7
  | 7, 0, 7 => 0x260201f070200f00e7009230201f07020038b380004e0cc0207c130700e70007d0080807c930800e70000807c250803c038157001220201f04c050800e70000207c13380200380070000202011080290a00e7000330081f04c1c0ac0070001f04c11014200a80e7000000080804c0c0802360000202059060130700e7000020201f04c1c0812170000204c140802a038237000020205f07020038157000220081f04cb9080007
  | 7, 0, 8 => 0x330080807c134980e7000ae0201f04c250800e7000220080817c130702070009e0880207c130700070000207c13204200380070000002013014210800e60000207c1308125038007000020201f188131600e7000020201f04c1133c0e70000207c3e070200a80e7000020201f04c253b40e7000830080804c1c0a00e7000224900207c130702070000807c13014200380070000207c110800e000157000670985e07c1c0800e7
  | 7, 0, 9 => 0x20201f0f8110800e70000807c1c01420038157000220081f04c11080007000330080807c1315c0e70000202014080290a00e70000807c134a4250800e7000220201f04c250803c70000807c13014c50800e7000020201c0843d0800e7000020201f070204a00e70000207c13244140800e70000207c3f070200a80e70000207c13071270a80e7000083a81f04c110800e70000207c9004c140800e7000740881f04c1c0803c7
  | 7, 0, 10 => 0x807c130703c0383270000807c110f4200f00e70007d0081f07020038007000020201f04c252ec0e70001f04c201603c038007000330080807c1324c0e70000207c140800e0001570000000808010180700e6000024ac1f04c1c080007000020201f4a8130700e7000020206204c1c0a00e7000020201315c2d0800e7000220080807c13198207000970201f05c130702b70001f04c1c2ec2a0f00e70000204c11080280a80e7
  | 7, 0, 11 => 0x22008080401f05c1c7001320080807c130700e70000202013071310a00e7000220201f04c1c0142070000807cc40803c038157000020201f04c1c0813070000207c1704c110d00e7000020212f07c130700e700002020fd07c1c038157000020201f04c1c0392e70000207c13070204b40e7000020201f0fc110800e7000020201f04c1433c0e70000807c13084200f00e700002358d5070200a40e7000020201f070204b0157
  | 7, 0, 12 => 0x24d80807c1c0800e7000740081f05c130700e7000000201f04c570802b6001350201f04c1c0800e70001f05c130702a0f00e7008104d01307020038008000220201f04cc40803c700022008083f41f04c1c7000330080807c7f0700e7000020201f04c1c4cc0e7000970205f04c1c0802b7000330080807cc10700e70000204c14080280a80e7000ae25c0807c1307020700013070200a03c038007000220081f04c14080007
  | 7, 0, 13 => 0x804c25080280382b7000020201f380200a40e70009e0080807c134e00e700002358d504c110800e7000671781f04c1c0802470000248c08060130700e70000807c1d04d370800e7000021a00807c130940e70000807c13070200f02470003300808060130680e7000020201704c1c0840e7000000081f04c1c0c8006000330080807c131700e7000970201f04c660802b70000207c2508029038007000021d81f05c13070007
  | 7, 0, 14 => 0x330080807c134f40e7000cc07c13070200f00e70009e088020201f0702970013c0080807c130700e7000020206907c131600e70000207c13030200380070000807c13070202fc0e70000207c130813b038007000220081f070200a42a70000807c1704c110f00e7000220080807c134e82070011829013070200380070000202064070200a00e7000020201f0601c0381570000207c13014340800e7000020201f04c1c039397
  | 7, 0, 15 => 0x207c13380200a80e7001400080804c210800e7000020213f07c130700e7000020203b05c130700e7000220080807c110802970000810c13070200f023700002020eb04c210800e7000220080807c1804c1c70001f04c11014340800e7000020201f04c111140e7008080c41f04c140800e8000020201f05c134400e70000207d3e04c1c0800e7000970201f04c201602b70008b0201f04c050800e7000020205e04c210800e7
  | 7, 1, 0 => 0x330080804c580a00e7000020201f05c133100e7000330080807c132700e70000204c11084200380070000807c13030030800e7000020201f04c11080db70000807c13014200a80e70000207c110802a038157000020201f04d0833c0e70002220c020201f04c1c7000671785d04c1c0800e70000807c20160290f00e7000830080807c1309c0e70000817413070200f00e70000807c1704c140f00e7000020206904c1c0a00e7
  | 7, 1, 1 => 0x220201f04c930803c70000000808084200381560000207c130702028c0070001f04c91070200f00e7000020201f0702050c0e70001f24013070200f00e700002020dc04c110800e70007d088020201f05c1c7000025081f04c1c0800e70009e0880207c130702a7000020201f04c580380f70000207c13204200a80e70000207d4104c1c080007000330080807c133d00e70000807c1346c200f00e70009702013070200a02b7
  | 7, 1, 2 => 0x1f04c201602a0f00e70000207c140802a0381570000202013070280380f70009e088020201f04c1170001f070200f00e000157000330081f04c1c0389a7000220080807c6204c1c70000804c1c014210800e7000220081f04c110802a7000020200407c130700e70000207c17514130700e70000204c110d0200a00e700008070200a4280f00e7000220080807c14080297000020201f04d440800e70000807c13014200f00e7
  | 7, 1, 3 => 0x25201f04c340800e700002020130702051c2370008b00808040140800e70000007c13014200380060007d278020201f0700e70000207c1704c1c0ac0070000008802020130842060000804c140803c03823700002020df04c110800e70000207c13070ed03800700000008080ec130700e6000021d81f04c2016000700146088020201f04c1c7000020201007c170940e7000740081f04c201600e70007d0081f070200a80e7
  | 7, 1, 4 => 0x20201f04c1c5300e7000020201f04c1c52c0e7000021d813070200a0007000020201f044200001570014a00808060130700e70007400813070200a00e700013070200a02a0f00e70000807c3e070200f00e7000220081f04c140802a70007d0080807c110800e70000207c1c0f4200380070002207c13070200f0007000330080807c132e40e7001490201f04c050800e70004e0081f05c130700e7000023b81f07020038007
  | 7, 1, 5 => 0x207c25080290a80e70000207c5b07020038007000020201f04c1c5380e7000020201f04c1c0394d70000804c11080280f00e7000330080807c131140e7000020201f05c1315c0e7000671c01f04c1c0800e7000ae0081f04c1c080007000020201f030200a40e70000807c3f070200f00e70000207c13070bb0380070000807c250800e0ac157000020201f0813b0a40e700118020a4070200a40e70009e088020201f04c147
  | 7, 1, 6 => 0x20206907c1c0381570000207c130813b0a80e70000202011084200a40e70007d088020201f0805870000807ca404c050800e7000020201f04d070800e70011829013070200a80e7000220080807c64070207000023581f04c1c0802470000810c1d04c1c080237000220201f04c250802b70000248d4f07c1c0800e7000020204304c210800e70007d0080807c140800e70080807c1c0802b000158000020e81f070200a40e7
  | 7, 1, 7 => 0x22008081a41f04c1c7000020206907c1309c0e7000020201f070205400e70007d088020201c080287000d635413070200f00e7000021a01f04c1c03800700118020a404c110800e70001f0749004c1c0800e70000202013310200a00e7000020201f04c1c0384b7000830080807c130940e7000970201f070200ac157000330080807c580381570000804c14080280f00e7000020201f394110800e70000207c13030200a80e7
  | 7, 1, 8 => 0x7d088020201f4e8207000ca0201f04c050800e7000020e81f04c110800e70004e0081f04c201600e70000204c11084200a80e7000220cc020201f04c587000330080807028038157000020215204c1c0800e7000020201f05c1c038167000020201f04d510700e7000020201f04d1c0800e70000807c13014340800e7000760201f04c050800e70000207c110d0200381570000207c13080580ac007000022c01307020038007
  | 7, 1, 9 => 0x220201f070200a43c70000204c1c080280ac00700083008080ec130700e71bc024d01f04c1c0800e80000807c1315c050800e70000807c1d04c1c0800e7000020201308420038007000330084707c130700e70000207c132c820038007000020201f54c130700e7000020201f04c1c0386a7000000201f014200a40e6000021781f188130700e7000020201f188130940e7000024880804c210800e7000020201f39c13044207
  | 7, 1, 10 => 0x1f070200a83c038157000220080807c130700f7000020201f04c0c0800070000207c13070bb0389a70004e00813070200a00e70000217c1307020038007000020201f04c1e0440e7000020201f07073038157000020201f04c201e40e7000330080807c1c038a87000220cc0202013070287000020201f04c1c5540e7000330080804c270a00e70000807d5404c050800e7000220081f04c110d0207000023a41f04c110800e7
  | 7, 1, 11 => 0x25681f04c1c0800e70000007c13014200a80e60000207c1319820038007000080401f04c050800e7000330080807c135640e7000020980807c1c0800e70000807c1d0fc1c0800e70000207c13560200389a70000207c13070ed0a80e70015707c13070205580e7000020201c08420038157000020e81f04c140800e70001f04c250803c038007000021d81f07020000157000020201f070bb0a40e7000740081f07020038157
  | 7, 1, 12 => 0x20201f05c133d00e70000202013070280395d70000207c1c0f4200a80e70002207c13070200a83c7000020201704c580a00e7000025701f04c1c0800e7000020201f05c132700e70000807c110803c038157000020201315c200a00e7000220080807c130707370000000808060130680e6000023b81f070200a80e70000256c0807c130700e70000807c13380200f00e70000807cd504c050800e70000207c1307020038fc7
  | 7, 1, 13 => 0x8300808060130700e7000020401f05c1c0380070000207c135842003800700002020ee07c110800e7000220080807c13430207000020201f04c710800e7000020204707c130700e7000330081f04c1c0d00e70016007c130702057c0e70001f04c1c014200380070009e0880807c130703c7000020201f04d5e0800e7000671781f04c810800e7000220080804c1c0842070000807c13204200f00e7000020201f04c113b40e7
  | 7, 1, 14 => 0x20201f04c1c5980e7000330080807c134200e70000807c140803c038157000023f41f04c1c038007000020205d04c1c0802470000207c5b070200a80e70000207c1704c1c0389a7001650880807c130942070000207c13560200a80e7001640201f04c1c0800e7001461f4220080807c1c70000207cbd04c1c0800e7000220201f04c110803c7000020201358c200a00e7000020201f04c1c5880e7000020201f44020038157
  | 7, 1, 15 => 0x8080403104c140800e8000220080807c13440207000020201f05cbc0700e70000807c13094200396b70000202013050202e80e7000020201f04c143b40e70000807c13014200382b7000020201f31020038157000025a81f04c1c0800e7000020201f04c112ec0e70016900808060130700e7000021a00807c1c0a40e70001f04cc40803c03800700168088020201f04c1c70007d0201f070200f00e7000020201f59c130700e7
  | 7, 2, 0 => 0x20201f070205b80e70000207c13070203000e7000970201f04c250802b7000220080807c4904c1c7000220080807c13310207000740880207c135b4207000020201f5b0130700e7000220201f04c140803c7000020206907c130940e7000020201f05c132e40e7000020201f04cf30800e7000000081f04420000156000020201f16c110800e70006700808060130700e70000207cb90802903800700002020f004c110800e7
  | 7, 2, 1 => 0x210c9004c1c0802370000807c13270050800e7000020201f04c1c080247000020201f04c205c00e70000207c1c0802b0001570008b0080804c210800e7000020205f070200a40e7000025bc0807c130700e7000020201f424130700e7000670cc5e07c130700e7000020201f044201940e7000021a01f04c1c0a80e7000020201f04c142ec0e7000020201f04c4f0800e7000330080807c130704b7000020201f04cd70800e7
  | 7, 2, 2 => 0x21a00807c130440e70000207d7407020038007000023201f04c1c0800e70080807c1307020000168000330080804c250a00e70000207c11080290380070006f0201f04c1c0802b70000207c1804c1c038007000020201f04d730800e70004e0081f07020038157000020201f04c1c5c80e70000807c25080290f00e7000220cc020201f0701570000204c110d0210800e7000330080807c270381570000207c135c4200a80e7
  | 7, 2, 3 => 0x20201f04d770800e7000020201f04c111ac0e7000020201f3e0130700e70000807c1c014200a40e7000830080807c131700e700002020185d8130700e70000217c13070200a80e7000020201f15c200381570004e0880207c1307020700022009750201f04c1c7000220cc020201f04c2770000807c13030200f00e70000807c130813b0f00e7000830081f04c1c0380070000202013084200a80e7000020201f04c250380f7
  | 7, 2, 4 => 0x7c13014340800e6000000080807c131140e600002020ec07c1c0800e7000021d81f04c250800070017800808060130700e70000248c1f04c1c080247000740081f04c250800e70000207c1408029038007000330080807c131b40e70003a07c13070200f00e70001f04c250802a0f00e70000207c13080580389a70000202013080f40a00e7000020201f04c8e0800e70000202013270200a00e70000202013084200f00e7
  | 7, 2, 5 => 0x2020430fc1c080237000220080807c1704c5870000807cc4080290f00e70000207c1c0d03d0800e700002020df04c201e40e7000220080807c1315c2070000207c130717903800700002020fd07c1c0a40e7000020205f04c110800e7000020213f3b81f0700e70000207c13198200a80e70000207c6204c1c038007000021a00807c130500e7000330080804d100a00e70000210c1f04c11080007000220080807c13498207
  | 7, 2, 6 => 0x220080807d7d04c1c70000202069060130700e70000211c1f05c130700e70001f04c1c014200a80e70004e0081f04d7c0800e7001490080804c210800e70087007c1307020038008000020201f04c050800e7000220097b07c130702070000204c1c080280389a7000d60201f04c050800e7000330080804c1c1400e70000000813084200380060017a1380207c130700e70000207c9004c1c0800e70000804c11084200f00e7
  | 7, 2, 7 => 0x807c13070ed0f00e7000083a81f04c1c0800e70001f04cc40802a0f00e7000020201f04c9f1600e70009e0080807c131600e700002020132e4200a00e7000023f41f04c1c0a80e70000207c900fc1c0800e70000207c135fc200a80e7000020201f04cd80800e7000220080805c130702870000207c135f8200380070003300808060131600e7000000081f04c0c080006000220080807c13390207000020401f05c1c0a80e7
  | 7, 2, 8 => 0x1f04c250800e0ac0070009e0080804c1c0a00e700033008080101f0700e7000082641f04c250800e700002020fd07c130440e70007d088020201f094207000330080807c131e40e7000020201f0601c0a40e70000807c1301420038237000083b81f070200f00e70003300808040130500e7000220081f04c1c080007000741f4220081f070207000330201f074130700e7000020201007c170440e70002200808060130700e7
  | 7, 2, 9 => 0x807c13608200f00e7000020201007c170500e700022008086041f0702070000207c1107020000157000020201005c490700e70000807c13070bb0f00e7000020201f394201e40e70000207c1704c1c0d00e700033008260201f0700e7000330080807c2503815700022600020201f0702070000207c6407020038007000220080807c13170207000000084707c130700e600002020130709f0a00e70000807c1c0f4200f00e7
  | 7, 2, 10 => 0x207c1c0800008c1570004e0081f04c250800e70000207c11080290a80e7000220cc020201f04c2570000207c1804c1c0a80e70000207c135f020038007000026181f04c1c0800e70000807c5b070200f00e700074088330081f04c1c70000207c13094200ac007000020201f04d850800e7001180201f04c050800e7000330087c07c130700e700002610130702060c0e70017a0081f04c1c038007000080401d04c1c0800e7
  | 7, 2, 11 => 0x330080807c110f40e70009707c13070200ac007000330081f04c58038007000000080804c2d0800e6000830081f04c1c0a80e7000020201f31c1c0800e7000020201f04c1c0390f70007e0201f04c110800e700002020130d0210800e7000021d80804c210800e70000807c130702061c2b7000020201f04c81080247000020201f080f4038157000021a41f04c1c038007000020202016028038157000020201f27020038157
  | 7, 2, 12 => 0x808040490700e60000207c1c0800e0549a7000220080807c13080f47000020201f04c200e40e7000023a41f04c201e40e7000020201f08058038a87000220080804c20160287000220080807c13270207000020201f070206300e70000202013050200398b7000020201f060130440e70000207c13070206280e70000000808084200a40e6000330080807c130840e7000020201f04c1c6240e7000020201f04d880800e7
  | 7, 2, 13 => 0x207c6204c1c0a80e7000020201007c175640e7000671a05e07c130700e7000330081307028038007000680201f04c1c0f00e7000671781f05c130700e70000807c13014200a00e7000020201f05c130704b70000207c14080290a80e7000830080807c130440e7000020215404c210800e7000020201f04c1c6380e70001f070200a43c038007000740081f04c930800e70080807ca41901c0800e8000020201f04c206340e7
  | 7, 2, 14 => 0x1f04c1c014340800e7000020201f04c1c1140e7000020201f04c1c6400e7000020201f2e420038157000020201f04c112140e7000220081f04c1c0809a7000020201704c250a00e70000807c13044200e40e70000000813084200a80e6000020201004c210800e7000020201c08028038a870001f04cb90803c038007000330080807c1363c0e70000207c13070200001670000207c130700e0000f7000d30080807c130700e7
  | 7, 2, 15 => 0x20201f0709f038157000000080807c130704b60009e0080807c1c038157000220080807c132e4207000020219207c130700e70000817c13070200f00e70000204c1c08420038007000086441f04c050800e70000807c25080290382b700033008080601c038157000330080807c130702470000807c8604c110800e7000830080807c130500e70000207c1307073038007000020201f15c2c0800e7000020201f188130440e7
  | 7, 3, 0 => 0x807c130703c6540e70000204c1c0d0200a00e7000220cc020201804c1c7000020201f188130500e700033008cc07c130700e70000807c13198200f00e700033008080601309c0e7000670082607c1c0800e7000830084707c130700e7000020201704d100a00e70001f04c110803c038007000020201f04c206500e7000020201f0f4201e40e7001930080804c140800e7000970201f04c9c0802b70000207c1343020038007
  | 7, 3, 1 => 0x3300808174130700e7008700201f04c140800e800002020df04c1c0800e70000207c13440200380070000207c64070200a80e70000807ce704c1c0802b70001f04c250802a0382b7000020206907c1c0a40e7000220080807c130709f7000330080810c130702370000202013084200382b7000020201f04c204940e7000020201f65c130700e70007d088020201f24c20722c020201007c250800e8000026580807c130700e7
  | 7, 3, 2 => 0x1990081f04c1c0a80e70000207c4904c1c038007000020201f18c110800e7000671781f04c201600e70000207c13310200380070007d0080807c1c0800e7000021841f04c110800e7000330080807c1346c0e70001f04c140803c038007000080401f05c1c0f00e70000807c13660200f00e7000220080807c13044207000970201f070200a42b70000807c130949f0382b7000330080807c580a40e70009700808060130700e7
  | 7, 3, 3 => 0x21a41f04c1c0a80e70003300808070290a00e7000020201f0843d0800e7000220080807c20160157000740099b07c13070207000026680807c130700e70007d0880207c1c080007000330080807c130140e7001230201f04c050800e7000220cc020201f04c9370000207c110d0200a40e7000083f41f04c1c0f00e7000330081f04c910700e7000020201f190110800e7000020e81f04c1c0802b7000330081f240130700e7
  | 7, 3, 4 => 0x22641f04c1c080007000020206907c130440e70002200808070200a0157000970201f04c1c27c2b7000330201f04c110140e7000330080804c14038237000020201f05c131e40e7000000080804c1c1400e60006717813070200a00e70009707c13070200a82b7000330081f04c580a80e7000330081f0700e000157000020201f04d9e0800e7000020219d04c1c33c0e70000807c1d05c130700e7000020201f04d9c0800e7
  | 7, 3, 5 => 0x24881f04c340800e7000020201f6801c0800e7000970201f04c110802b7000021d81f070200a4007000220cc0207c13070007000330081f04c270380070000207c13094200389a7000740081f070200a40e70000000808060131600e60001f070200a42a0f00e700002098680201f0700e700002020130714b0a00e7000020980807c170700e70000807c13094200ac007000020201f070730a40e70000807c1367c200f00e7
  | 7, 3, 6 => 0x8130d0210800e600008074130702003823700002020130714e0a00e700022009360201f070207000740880207c1704c1c70081f1b813070200380080000268c1f04c1c0800e7000020201f3941c0800e70000207c130702a0380f7000026881f04c1c0800e70000202013044201b00e70080807c13050200ac008000020201c084200a40e7000020201f04c1c6840e70003300813070280a80e7000330080807c3e0700e7
  | 7, 3, 7 => 0x22c020201f07020038168000020201f07020039a77000020201f04da60800e7000330080804c110a00e70009e088020201f04d387000020206907c130500e70000207ce104c1c0800e7000021d81f04cb90800070000807c11080290f00e70000207c13498200380070000807c1804c1c0f00e7000220080807c1704c2570000207c1369420038007000026901307020038007000330080807c3f0700e7000220080807c1c080a87
  | 7, 3, 8 => 0x204c1c084200a80e70000207c1324c20038007000224f0020201f04c1c7000020201f04c1e0140e7000020201f05c130840e7000970201f04c140802b7000023580804c210800e70000207c1c0d020038157000220080807c1356420700000008080101f0700e60000207c1704c58038007000830201f04c1c0f00e7000020201f04c110380f70000207c1315c200380070000207c13070730a80e7000830080807c130704b7
  | 7, 3, 9 => 0x20201f310200a40e7000330080804c140a00e7000220081f04c1c0d0207000023a41f04c1c0800e7000740081f04c110800e70000205c13070280380070001f04c110802a0f00e70000807c14080290f00e7000020201f04c2527c0e7000020201f04c111cc0e70009e0080807c130940e70000207c13430200a80e7000742780207c130700e7000020e81f04c1c0800e7000020201f440200a40e70003300808060130940e7
  | 7, 3, 10 => 0x207c13070206b00e7000026ac1f04c1c0800e70000002013084200f00e600033008d6354130700e7000020201f6a81c0800e70000207c13270200ac007000020201f04c1e0700e7000026a41f04c1c0800e7000020201f04c140380f7000026a01f04c1c0800070000807c1d04c201600e70080807c13070200ac1680000807c13078110140e70000807c13014201e40e7000021d81f04c110800070000807c6204c1c0f00e7
  | 7, 3, 11 => 0x20205e060130700e70000207c13310200a80e7000671781f07020038157000021d81f04c140800070008b0203107c1c0800e70000207c1317020038007000740081f04c140800e7000220080807c136b82070001f04c140802a0f00e7000020201f05c13070247000020201f0143d0800e7000020980807c201600e70000807413070200a00e70000207c13071ad0389a70000207c13440200a80e70085e07c1307020038248
  | 7, 3, 12 => 0x1180080804c210800e70000202025080280381570004e0081f070200a40e7000220cc020201f070297000740880207c13080587000000201f04c050800e60007d0880207c1c0802a7000330080807c270a40e7000020201f04c206bc0e722c020401f070200380080000207c1c080290ac007000022300807c1c0800e7000020201c1cc280381570000202013080790a00e7000740081f04c1c0800070000207c4904c1c0a80e7
  | 7, 3, 13 => 0x220080804c1c1cc287000330081f04c25038007000020201f04c206c40e7000020201f124130440e70000207c132e4200ac0070000817c13070200382b70002219c5e07c130702070000207c132ec580a80e7000330081f0702a0381570000807c13014210800e7000020201f04c1c081b07000023301f05c130700e70000807c110143d0800e70014000808060130700e70007d278220080807c1c70000209808070200a00e7
  | 7, 3, 14 => 0x220080804c25080287000020205d05c130700e70081007c13070200ac008001b30080807c130700e7000671781f1901c0800e7000020201f15c200a40e70000807c13070206c80e7000330080807c133800e70000807c64070200f00e7000740880204c1c080287000020210d07c130700e70007d088020201f044207000020201f04c580383270004e0081f04cb90800e7000020204305c130702370000207c13071ad0a80e7
  | 7, 3, 15 => 0x207c1327020038007000020211008028038157000330080807c132040e70000207c130709f0ac007000020201010c170700e70000207c13070202cc0070000204c1c2ec280a80e7000020201f04d580800e7000220cc0207c130702a7000330081f04c270a80e7000330080807c11038157000020201f04c1c6d00e7000020201f04c9b03832700000008080601c0381560000807c13198200382b7000020201f09420038a87
  | 7, 4, 0 => 0x81a41f04c1c0f00e700000088020201804c1c600000008080601309c0e60007d088020201f0502070000207c13498200a80e7000020201f210110800e70000207c13044200ac007000020201f05c130140e7000220080807c1704c9370000207c9005c130700e70000207c13080f403800700002020130702803832700002020110f4200a00e70000207c13044202000e70000204c2016028038007000a50201f04c110800e7
  | 7, 4, 1 => 0x204c1c0d0210800e7000020201f030400800e70007d0cc020201f0700e7000330201f04c580f00e70001f04c1c081b60f0007000330080807c140381570000207c1704c580a80e7000020201f04c851e40e7000220080804d10080287000020204307c1315c2070081f04c1c080240ac0080000207c1315c200a80e7000026d40804c210800e7000020201f070201940e70004e0081f04c110800e7000220cc020201f04c117
  | 7, 4, 2 => 0x26ec1f04c1c0800070001f04c110d0200f00e70000207c13390200a80e7000020201f04dba0800e70000207c13050200ac007000020201f04c1c039b970009e0080807c1324c0e7000020201f070206e00e7000020201007c1c3b40e7000024d0d504c1c0800e70000807c1704c110140e7000020201f04c20160247000020201704c140382370000207c1324c200a80e70000007c13094200ac006000026dc0807c130700e7
  | 7, 4, 3 => 0x20201f08079038157000020201f04c1c1ac0e7000330080807c130707570000202013070200a0247000020201f224110800e7000023581f188130700e70000807c130703c0380f70003300808674130700e70000807c1d07020038157000026f00807c130700e70004e0081f04c140800e70003302013070280f00e7000220cc020201f04c1470000205c13070280a80e7000220081f05c13070007000083181f04c050800e7
  | 7, 4, 4 => 0x7407c13070200f00e70000207c130709f03800700033008086fc130700e70009e0081f04c1c038007000220201f07413070207000082901307020038a37000330080807c250a40e70000807c13070730f00e70000207c13071be0a80e7000020201704c110a00e7000026f40807c130700e7000330081804c1c038007001240081f04c1c0800e7000000201f04c200e40e60000202043060130700e700002020135cc200a00e7
  | 7, 4, 5 => 0x207c9004c201600e70000807c13430200f00e7000740880207c1c08015700002020135dc200a00e7001180cc08290130700e70000207c1304420038007000671781f04c250800e7000220080807c130807970000804c1c084200f00e70000235413070207040e7001780080807c130703270002200808040130502070000807c13070206d96b70007607c13070200f00070000207c13070207000e70000207c13170200a80e7
  | 7, 4, 6 => 0x670201f04c050800e70000248c0804c210800e70000207c1c2ec2a038157000020201f080f40a40e70000202020160290a00e7000020201704c140a00e7000020201f270200a40e700022008260201f070207000020201f04c030800e7000220080807c25080157000020201f04c1c70c0e7000330080807c130300e70000207c13244201600e7000020201f04c1c6540e7000330080807c134ec0e7000330080804c1c7080e7
  | 7, 4, 7 => 0x202013014200a00e7000020201804c1c038007000220080804c930802870000807c13440200f00e70000807dc404c050800e70000204c91070200a00e70000224013070200a00e7000020201f04c5833c0e70000248808060130700e7000020201f0842003815700002358d505c130700e7000020201f0700e0c81570000207c201600e000157000330083a07c130700e7000330081f04c250a80e70000202013044200bc0e7
  | 7, 4, 8 => 0x807c13310200f00e70000204c20160280a80e700022008087181f04c1c7000b10080807c130700e7000220080807c130703270000207c13270200a80e7000220080807c110f4207000020201f04c27038327000220081f04c2016000700002070200a00e000157000020201004c0c0800e7000330080804c110840e70000000808060130940e6000220081f04c1c2ec2a70000207c1c080290389a70008b7140807c1c0800e7
  | 7, 4, 9 => 0x207c1c0800e000a870002200813070200a0007000330201f0703c0381570000202004060130700e7001c90201f04c1c0800e7000020201f2e4200a40e7000020201f04dc80800e70004e0081f04c1c0809a7000020201f04c1c081c770000804c11014200a00e7000020201f04c9c27c0e70007d0880807c1c0803c700002020130702833c0e70000807c4904c1c0f00e70000207c13080f40a80e7000220080807c13084207
  | 7, 4, 10 => 0x207c135642003800700033008083b81f0700e7000020203f070200a00e7000020201f05c133800e7001480201f04c050800e7001930080873013070207000000cc0807c130140e60000807c1372c200f00e700033008080601c0a40e70000807d7604c050800e700002020ff07c130700e7000020201f07020090157000020201f04d9f0800e7000020203e070200a00e70000207c1704c250380070000207c1307020728007
  | 7, 4, 11 => 0x24d01307020039d070000207c132e4200a80e70008b008080ec130700e70000207c13044200389a70004e07c13070200f00e7000330080807c1c0f40e7000220cc0807c130703c7000020201f73c130700e7000330201f04c270f00e7000220081f05c130702a7000020201f04dce0800e7000020201f0709f0a40e7000020201f7341c0800e70007e0201f04c1c0800e70009e0080807c1c0a40e70001f04c1c0803c0ac007
  | 7, 4, 12 => 0x330080807c5b0700e700002021d304c1c0800e7000220080807c13748207000020201f1901c080247000330081804c1c0a80e7000220080807c1704c11700002020430702008c1570000202013084201e40e70000807c13498200f00e70000807c1d04d0c0800e7008080403107c170700e80000807c13014200e40e70000807c1c0803c7440e70000807c1d04c250800e7000020201f05c1c2e80e7000023301f07020038157
  | 7, 4, 13 => 0x20201f04c1c7500e70000207c90070200381570003300808060130440e70000207c13070200009a7000020201f04c1c2140e70000807c13070200e40e70000807c1324c200f00e70000207c13050200389a7000020980807c250800e700022008cc07c130702070000207c130709f0a80e70007d0080807c170700e70000807c1704c580f00e70009e0081f04c1c0a80e7000020205d070200381570000807c1315c200f00e7
  | 7, 4, 14 => 0x1460080807c130700e70008b00808060130700e70000805c13070280f00e7000220080807c20160297000020201f04c1127c0e7000087581f04c1c0800e7000220080817413070207000220080807c1704c147000020201f04c1c7540e70000807c8604c1c0800e7000020201f04c1c5e40e70009e0080807c130440e7000020201f01420038157000740880207c13094207000220080807c93080157000220201f04c050800e7
  | 7, 4, 15 => 0x330080807c1c0c8157000020201f04c1c4c40e7000020201f04c25038327000220081f2401307020700002020110843d0800e7000020201f070cf038157000020205d1901c0800e70000207c13071040a80e70000207c201602a038157000020204304c1c080167000330081f070290380070006f07c1307020039d770000207c13094bb0a80e7000220080807c1346c207000000080804c210800e6000000201f04c1e0140e6
  | 7, 5, 0 => 0x220081f07020000157000020201f04c1427c0e70009e0080807c130500e7000330081f04cb90380070000204c1c1cc28038007001d90080807c130700e7000020201f05c137600e70002200808070200a42870001f29013070200ac007000020201804c1c0a80e7000020e81f16c1c0800e70003300808060130500e70000807c1101420038157000220080807c1301420700002020140800e08c157000220081f04c91070207
  | 7, 5, 1 => 0xa50201f04c201e40e7000020201f05c134ec0e7000220201f04c110142070009e088020201f04c587000220080804c1408023700118020a405c130700e7000020201804c1c0f00e70000204c2508028038007000220080807c13070cf7000020201f04c2733c0e7000020201f07020091db700002020d407c130700e7000220081f04c201602a700002070200a02a0381570000807c13170200f00e7000020201f768130700e7
  | 7, 5, 2 => 0x207c1704c250a80e70000207c1c0802a038a870002200813070200a02a7000220080807c3e070207000330080807c133740e7000020201108028038157000021841f04c1c0800e7000000201f0143d0800e60000202010290170700e70000207c130700e0014d7000087741f04c050800e7000330080817c130700e7000020201f04c1c0ac0f700083008080401f0700e7000020201f05c130300e7000020201f7701c0800e7
  | 7, 5, 3 => 0x207c1341c200380070000204d1008028038007000220080807c3f070207000330080807c131980e7000021781f04c1c080247000020201f04c250802470007d0080807c201600e70009e0880202013070287000330081f04c110380070000207c1c0d0200a40e7000000081804c1c038006000020201f04c204180e7000020201305020038167000330201f04c250f00e7000970080807c13070327000020e81f05c130700e7
  | 7, 5, 4 => 0x4e0087607c130702070000207c132e4340800e7000020201f784130700e722c020201f07020038aa8001990080807c130700e7000020201704c110840e7000020201f04c1c7800e7000020201f04c11081ca7000020201f04420038a87000220080804c110802870000277c260201f0700e70017a0080807c130700e7000020201f04dde0800e700002020a704c110800e7000020201007c620700e70000207c13564200a80e7
  | 7, 5, 5 => 0x207c13070206d800700002358d507020038157000020e85f04c1c0800e70000807c13044202fc0e7000330081f04c140380070000807c13080f40f00e7000020201303020038237000020201f04c1c081e370007d00808070200a00e7000330201f04c1c0140e70000804c20160280f00e7000020201f04c11080aa7000020201f04c202b00e70000807c13270200f00e7000020201408028038157000027880807c130700e7
  | 7, 5, 6 => 0x1f0741307020038007000671781f070200a40e7000000201f05c130140e60000807c13474200f00e7000020e81f04c660800e7000330080807c137900e70001f04c1c0803c0389a7000330201f04cc40f00e7000330080807c1326c0e7000020201f05020038a87000220080804c14080287000020201804c1c0383270000202013070201b00e7008080401f07020038b380007d0080807d3a0800e7000220080807c135b4207
  | 7, 5, 7 => 0x20201f04c207a00e70000207c9004d0c0800e70000879ca404c1c0800e70000207c13080790380070000202013014210800e7000020201f798130700e7000220201f05c130703c70000204013050200380070000207c13244250800e70000207c9004c250800e70000202013070207940e7000740880207c1324c2070080807c1301420038008000020201c1cc290a00e700002020ee07c170700e700022008d635413070207
  | 7, 5, 8 => 0x20201f04cce0800e7000970201f04c050800e7000330201804c1c0f00e7000020201f04c2533c0e7000021d808060130700e7000670080804c210800e7000020201f04c1c7ac0e7000020e81f04c201600e7000020981f070200380070000207c250800e000157000020201f7a81c0800e7000330081f070290a80e70000807c132e4200f00e70000202025080290a00e7000020201f04c207a40e70000807c13014c90800e7
  | 7, 5, 9 => 0x21d81f0f81c080007000220081f070200a815700002021c404c210800e7000330080807c110a40e70000807c130709f0f00e700000008080601c0a40e60009e0201f04c1c0f00e70000204c1c1cc280a80e70000202013030200a00e70000807c130781c0140e7000020201f380200381570000202013698200a00e70000804c11014210800e70006f1781f04c1c0800e7000740081f04c1c0800e700002020bc04c140800e7
  | 7, 5, 10 => 0x220080807c133802070000202013044730a00e70000807c1315c200382b70004e0081f04c1c0802b7001650201f04c250800e70019308802020130502070000202018550130700e70000207c13070207b00e7000671781f04c110800e7001461f4020201f0700e70000207c131c4200380070009e088020201f070157000020e813070200a00e70000204c25080280a80e70000202110080290a00e7000220081f04c25080007
  | 7, 5, 11 => 0x807c201603c038157000330080807c140a40e70000207c13070207c8007000020201f04c1c7c40e7000220080807c13204207000000080804c200bc0e6000020201f7c020038a870000829013070207bc0e7000220080807c11080157000027b80804c140800e70000207c1308420038007001680080807c130700e70000000808040170500e60000207c130700e0c8007001ed00808060130700e70000207c110f420038007
  | 7, 5, 12 => 0x671781f04c140800e7000020201f04c207d80e7000000201f04c030800e60000807c1c0143d0800e70000204d10080280a80e7000020201f04c570802b7008260201f2901c0800e800002021f507c170700e7000020201f04c583b40e70006707c13070207d00e7000330081f04c110a80e70001f04c1c0803c4b40e70000207c13070207cc0e7000000081804c1c0a80e6000020205f16c1c0800e70000202010060130700e7
  | 7, 5, 13 => 0x207c1315c440800e700008070200a03c038157000220080807c140801570000000808060130440e6000025200804c210800e7000000cc02020130840e6000020201f04df90800e70000207c1c0802a7e00e7000020201007c1c0380f7000020201f04cc40800e70000207c1704cb903800700002021f7124130700e7000020217604c210800e7000740081f04d6d0800e70000207c133cc200380070000207c13030520800e7
  | 7, 5, 14 => 0x14a0086907c130700e70000207c1307020090007000020205f05c130700e7000020201f04cbb1600e7000020201f080790a40e70000002013014200a00e6000330081f04c140a80e70003307c130703c0380070000207c13070207f00e7000220080807c137ec2070000202013070ed0a00e70000202013070207e80e70000807c1d070200a40e70007d088020201f0702070093407c13070200ac008000220201f04c201603c7
  | 7, 5, 15 => 0x808060130500e60000207c1704c11038007000000080807c1c0c81560000807c1704c250f00e70006f07c13070200ac007000020201804c1c0382b7000020201f04dcb0800e7000020201c0f4200a00e70000807c1c0803c038a870000207c13070202000e70002202013070200a03c7000020201804c1c33c0e7000020201f04c207f80e7000a50201f04c1c0800e7000020201f04c1c6b40e7000020201f04c1c081fd7
  | 7, 6, 0 => 0x20201f03020038157000330201f04c250382b70080807c6e04c1c0800e8000020201f0813b0381570000204013050200a80e70000202013071b40a00e7000740880207c1c08029700118020a4070200381570000277c0807c130700e700033008087fc130700e70000807c13564200f00e70004e0081f04c1c0800e70001f07413070200a80e70000202013070bb0a00e7000025d40807c130700e70000207c130702a0386a7
  | 7, 6, 1 => 0x20e81f070200381570000207c250802a0381570000807c1d04c110800e7002010080807c130702070000207c1c2ec290a80e7000220080804c210800e70000807c1704c1c0140e70000210c1307020000237000020201f04da50800e7000330080807c640700e700002021a404c1c0800e70003300808010180700e7000020205b070200a00e7000220080807c250802970000207c13080790a80e7000020201f04e000800e7
  | 7, 6, 2 => 0x220080807c13030207000220080807c130813b70008b0084707c130700e70000207c1346c20038007000021a00807c131600e7000020201f04c1c0395d70000807c130702080c0e7000020201f084200a40e7000020201f04c1c8080e70002246008290130702070001f04c1c0d0200f00e7000020201f070290383270000207c2016029038007000021741307020038007000020981f070200a80e70000207c1704c14038007
  | 7, 6, 3 => 0x20201f04c208180e70000881413070208100e7000084bc1f074130700e700074278220081f04c1c700002070200a428038007000020201f04d630800e7000220083a07c13070207000220081f04c250802a7000020980807c110800e70000207c1301420038007000081781f04c050800e7000220081f04c93080007000020201f04d110802470000202011084200381570000807c1704cc40f00e70080807ca404c1c080248
  | 7, 6, 4 => 0x677141f04c1c0800e70000207c13084200a80e70000207c13070cf038007000740880207c130442070000207c130702a038327000020201f07020038ef70000207c110f4200a80e7000020201f820130700f7001400201f04c050800e7000330080807c133640e7000020201f04c1c81c0e7000020201f0702028c1570009e088020201f04c2570003325c0807c130702b7000021a00804c1c0a00e70000807c1d04c140800e7
  | 7, 6, 5 => 0x2021dd04c210800e7001656a00807c13070207000020201f04c1c8300e70000807c1382c200f00e7000020201f04c1c6f80e70005e07c13070208280e70000207c13044bb0a80e7000330081f04c110d00e7000741f40207c1c0800e7000330201f070290f00e70003300808824130700e70001f04c11014200380070000204cb9080280380070000204c140800e000237000220080804c11084207000330081f04c1c0c8007
  | 7, 6, 6 => 0x740880207c130502070020f0080804c210800e7000020201f04dd80380f70000235808060130700e70000804c1c1cc280f00e7001800080807c1c0800e70000807e0e04c050800e70000207c3e070200380070000207c13070208349a7000000201f01420038156000020201f04c110383270000207cbd04c110800e7000020201f070200a42470007d0080807c250800e7000020980807c140800e700000008080843d0800e6
  | 7, 6, 7 => 0x207c3f07020038007000220201f070200f0157
  | 8, 0, 0 => 0x20201f04c1c0821103a0000080807c1d04c1c0800e8000000080807c13080f4039c000000202013080580a00e7000000080807c1327020039c00500020201f05c130700e80000248c0807c130502003a000008680205e07c130700e8000020205e07c1704c1c03a0004600807c13070200f00e8000020201f04c1c0821003a000000330080807c130940e7000020201f04cc40702003a0000cc020201f04c1c038008000020201f04c1c081b603a0000cc024880807c130700e8
  | 8, 0, 1 => 0x2130080807c130702003a0000080807c13070207c80e8000086441f04c1c0803c03a00025c020201f07020038158000000080807c132e420039c000080807c13044201e40e800000088020201f05c13071c00088020201f04c250800e8000020221207c130702003a000008760201f0f81c0800e8000740880207c130702003a0000000207c13070200389a70000207c13070200a95f03a0000080807c13070340800e80000807c13070200a03c03a0000081f550132441c0800e8
  | 8, 0, 2 => 0x1400080804c1c0802803a0000080807c1307020038248000330080807c130702a03a0000080807c13044210800e8000020205e04c1c0802803a0000080810c1f05c130700e8000020201f04c1c0821503a00022c330080807c130700e8000670081f04c1c0800e002000088970080807c13070208000670205e07c130702003a000000020201f04c1c27c0e700000278020201f04c1c039c00008081781f04c201600e8000028500807c130702003a0000003300808060130700e7
  | 8, 0, 3 => 0x20201f04c9c0702003a0000080807c1704c1c038008000024880807c1704c1c03a000000330081f04c1c038007008080403107c130702003a4000081f5d81307020038008000020204304c1c0800e08e0670080807ca404c1c0800e9000020201f04c1c080ba03a000000220080807c130805870000000808070200a00e055c000cc020201f04c1c0f00e8001230201f04c1c0803c03a0000081f85813070200a80e8000020201f04c1c0820d03a000000020201f08058038157
  | 8, 0, 4 => 0x20205e07c1c0800e0560000880207c1307020038008000330080807ca404c1c03a0000000207c13070340800e7000970080807c130942003a000088026a00807c13070208000330080807c130700e0ca0000080810c1f04c201600e8000670080807c1c0802903a000008d60201f04d1b0800e8000220080807c1324c2003a000000020201f05c130940e7002170080807c130702003a000000020201f07020038a870007d0080807c130702003a000000220080804c1c080287
  | 8, 0, 5 => 0x670080807c130442003a00000808040a404c1c0800e8000020201f04c1c2ec2a03a0000cc021d80807c130700e800022008081781f04c1c0820001d0220080807c13070208000020201f04c1c0821903a000500020201f0702003815800002021f707c1704c1c03a0000080807c13044050800e80006f0080807c130702003a00019c0207c13070200a80e8000028600807c130702003a0000098407c13070200a80e8000020204304c1c0802803a0000080807c132e41c0800e8
  | 8, 0, 6 => 0x207d7604c1c0802a03a0000000202013094200a00e7000220080866c1f04c1c08200019c020201f04c140800e800000088020201f07020055c007b4330080807c130700e80000202013070200a00e0020000000202013070730a00e7000024880804c1c0802803a0000cc020201f550130700e80000019c5e07c1307020039c000080807dc404c110800e8000000cc020201f07029039c00089400080807c13070208000020201f04c201600e002000594020201f04c1c0800e8
  | 8, 0, 7 => 0x20201f04c1c0800e36e0000000202013440200a00e70000807c13070200f15603a000008083b81f04c1c0800e8000020201f05c130703c03a000088020201f070200a40e8000025200807c130442003a000000330080807c130440e700000000020201804c1c0398000080807c130702086c0e8000020201f5d8130442003a0000080807c13070208680e8000020201f05c130702a03a0000cc020201f354130700e8000000cc0207c130702a039c000cc020201007c130700e8
  | 8, 0, 8 => 0x20201f240130702003a0000080807c130702061c0e80021d0080807c130702003a000278220080807c130700e8000020221c07c130702003a000008081781f04c250800e8000220080810c1f04c1c0820000080807c13070200398b8000220081f04c1c0802a03a000000330080807c130500e7000000081f05c130700e001c000cc020201f04c1c0382b8000330080807c13070cf03a000008cc0201f04c1c0800e80008b009230201f0702003a0000080810c1f07020038158
  | 8, 0, 9 => 0x80807c250800e055c0022c0202013070200a00e8000020201f87c130702003a0000080807c13080580a80e8000020201f0702003800056000000020201f04c201e40e7000024880807c1c0800e056000000020201004c140800e7000020212b07c130702003a0000081f04c1c0800e001d78000970081f04c1c0800e002000878020201f04c1c0800e8000220080807c130442003a0000000807c1d04c1c0800e7000020201f04c910702003a00022c020201f04c201600e8
  | 8, 0, 10 => 0x21d80807c1704c1c03a0000080804c1c080280f00e8000000081f04c1c2ec2a039c00000220080807c13094207000670201f04c1c0803c03a000000740880207c130702070000202013070200a02a03a00064c020201f04c1c0800e8000220080807c13070200020000080807c13080580f00e8000020201f04c1c0820a03a000088020201f04c140800e800022009220201f04c1c0820000080807ca405c130700e800002021f507c130702003a000000020980807c1c0800e7
  | 8, 0, 11 => 0x20204307c134302003a00046002020a404c1c0800e80000207c138881c0802a03a0000080807ce704c1c0800e8000330080807c130441c03a0000080810c1f04c250800e8002210080807c130702003a0000000204c1c08028038007002200080807c130702003a00020c8b0080807c130700e800033008d60201f04c1c03a000000020201f04c210800e7000000080807c130700e0c9c00000020201f0443d0800e7000000081f04c201600e001c00008087741f04c110800e8
  | 8, 0, 12 => 0x21d80807c130805803a000460330080807c130700e8000970081f04c1c0802a03a000000023301f04c1c0800e7000020222307c130702003a0000080807c1307020038a38000000080807c1704c11039c000080807d4104c1c0800e8000000080807c1307020091c000cc020201f04c1c038238000020201f3541704c1c03a000008d6020d504c1c0800e8000000cc0807c130703c039c000000207c1704c1c0a80e7000970080807c1c0802903a0000201f5d813070200f00e8
  | 8, 0, 13 => 0x1400081f04c1c0800e0020000080807c1c0803c038158000220201f04c1c0803c03a0000080807c13070201e40e8000020201f04c1c0815f03a0000080804c1c080288440e8000970080807c130442003a000000020201f080580a40e700000008081741307020039c00000020201f05c130500e70002222c020201f04c1c0820000085e07c1307020038008000020201f04c250800e0020000080807c1704c1c0382b8000000080810c130702008dc000080807c1c0802a038158
  | 8, 0, 14 => 0x970080807c130502003a0000000207c1c0800e000157000220080807c13070200f2000890020201f04c1c0800e8000ae0080807c130702003a000000020201c080290a00e7000330080807c130702803a00019c023581f04c1c0800e8000000080807c1301420039c00000220080807c1324c207000000081f04c9107020039c00008084d01f04c1c0800e8000000081f2401307020039c000080807d5404c201600e8000220080807c13070200aa0000087602013070200a00e8
  | 8, 0, 15 => 0x20201f04c1c0822503a0000080807c13070207040e80000807c13070200f00e5ae0000cc020219107c130700e80000000813070200a02a039c000080804013070200a00e8000000880207c1307020001c000080807c110703d0800e8008081781f290130702003a4000000807c13044050800e7000000080804c140800e08dc000080855013070200a00e8000000080807c13070cf039c000000207c13080580a80e7000020201007c130805803a0000080807c134a41c0800e8
  | 8, 1, 0 => 0x8b0080807c130942003a000500020201f070200a40e8002270080807c130702003a0000080804c1c080280382b80000210c1f04c1c0800e00200019c020201f04c1c080248000020201f04c1c0815603a000008d60201f05c130700e8000020201f858130702003a000008081781f070200a40e80004e0081f04c1c0800e0020000080807ca407020038158000028980807c130702003a0000081f04c1c0802a60c0e8000020201f04c201600e0ae0000000202013044200a00e7
  | 8, 1, 1 => 0x20201f04c250803c03a00019c020205d04c1c0800e800022008760201f04c1c0820005000207c13070200a80e8000020201f05c130700e08e0000000807c1704c1c0f00e7000020203a07c130702003a0000085e07c13070200a80e8000020201f04c250802a03a00000002358d504c1c0800e700033009230201f04c1c03a0000080807c1704c110700e8000020203107c130702003a000008760201f07020038158000220080807ca404c1c0820000000202013050200a00e7
  | 8, 1, 2 => 0x23580807c130805803a000000020201f04ce00800e7000020205e07c130502003a0000080807c13070050800e8000020201f04c1c081f403a0000000207c1309420038007000220080807d5404c1c0820000080807cd507020038158001180080807c1704c1c03a0000000207c1c0802a038157000970201f04c1c0803c03a000500020201f04c110800e8000020201f04c1c0800e4b20000092207c130702003800800000088020201f070200a5c00008081781f04c110800e8
  | 8, 1, 3 => 0x88141f04c1c0803c03a0000080807c1c0800e0ac15800000088020201f04c11081c000080807c1704c1c0a00e8000020201f710130702003a000008d602013070200a00e8000020204307c1c0802903a0000009e088020201f04c1c70000807c130441c0142003a0000080807c13310200f00e8000220080807cd504c1c082000008086101f04c1c0800e8000000880207c13070200a9c00088020201007c13070208000000080807c110800e055c0084c220080807c13070208
  | 8, 1, 4 => 0x25200807c130702003a000460020201f04c201600e8000024880807c1c0802903a0000000804c1c080280f00e7000020219107c1704c1c03a000000220080807c130502070000210c1f04c1c0802a03a000088020201f04c1c0802b8000670092307c130702003a0000080804c11070200a00e80014a0cc020201f04c1c03a0000007d0080807c1c0800e7000000201f04c201603c039c0000a290201f04c1c0800e8000000080807c140800e055c000081f8a01307020038008
  | 8, 1, 5 => 0x8b0080807c131702003a000000020201f04c204ec0e700000460082901307020039c000080807d5404c250800e8000020222a07c130702003a0004600202013070200a00e8000020201f04cb90800e0020001f4220080807c130702080008b0081f04c1c0800e002000000020201f094200a40e7000220080807dcc04c1c0820000080807c1c0802903800800002021e707c130702003a0000080807e0805c130700e8000020204307c130442003a000008760201f04c250800e8
  | 8, 1, 6 => 0x20201f04c1c081ef03a000008d60201f070200381580000207c13070200f00e0020000205e07c13070200f00e8000020201f05c13070ed03a000009220201f04c110800e8000000083a07c1307020039c000000207c13094200a80e7000020201007c130942003a0000080807e2b05c130700e80000207c13070200a80e0020020201007c1307020038009000027140807c130702003a0000080810c1f04c140800e8000000080807c1303020039c000092207c13070200a80e8
  | 8, 1, 7 => 0x165088020201f04c1c0820000080807c1c0800e08c1580022d0080807c130702003a0000000807c1c0803c038157000020201f04c250800e0ae0000080807c13050200380080080807c13070200382b0024000080807c1107020038158000670080807c132042003a000088023580807c1307020822c020201f290130702003a4005000807c13070200f00e80000202013070200a00e62e0000000202013044210800e7000028b00807c130702003a0000080807c1304420038008
  | 8, 1, 8 => 0x248c0807c130805803a0005a4330080807c130700e80000207c13070200a80e26a000000020201f04c1c2ec0e7001180080807c1c0800e056000088020201f04c1c080238000000880807c13070200f1c00008087741f04c1c0800e8000830cc020201f04c1c03a0000080807c13070200396b8000970201f04c1c0800e0ae00000002020ee07c1c0800e7000220080807c130441c082000000000201f04c050800e6000330080807c1804c1c03a000000020201f04c1c3b40e7
  | 8, 1, 9 => 0x81f070200a40e001c000080807c138881c0800e80008b0080807c130442003a00000a2e0201f04c1c0800e8000020201f070200a00e0560000087607c13070200380080000810c1f04c1c0803c03a0000092302013070200a00e8000020201f070200a43c03a000089180080807c130702080008b0081f04c1c0802a03a00019c330080807c130700e8000020201f04c1c0800e05a00025c020201f04c1c0802b8000020201f070200a42a03a0000081f2901307020038008
  | 8, 1, 10 => 0x1780cc020201f04c1c03a0000081007c1307020038008000020201f04c110803c03a0005800207c13070200a80e80008b0080807c130502003a000008086441f07020038158000330080807d7604c1c03a0000000207c132e4200380070000807e2f04c1c0803c03a0000081f5501307020038008000023580807c130942003a000088020201f04c1c080288000020201f04c110802a03a0000081f04c1c0802a0f00e800000008680201f04c1c039c00008260205e07c1c0800e8
  | 8, 1, 11 => 0x1490080807c130442003a0000cc020206907c130700e8000020201f2f0130702003a0000080807ca4070200a40e8000000081f04c110800e001c001f4220080807c1c0800e8000000201f04c250803c039c00088020219107c13070208000020201f04c140802a03a0000080807c130702051c0e80000807c13070200f00e002000000020205f04c1c0800e700002020130441c0842003a0004880807c13070200f00e80000207cd504c1c0800e0020000080807c1307020039d78
  | 8, 1, 12 => 0x1570201f04c1c0803c03a0000081f29013070200a80e80000810c1f074130702003a000009ee0201f04c1c0800e8001180080807c130942003a000008760201f070200a40e8000220cc020201f04c1c03a0000000207c130502003800700000008080401f05c1c039c00008088141f04c1c0800e80000207c13070200382b00200064c220080807c13070208000000201f04c1c01420039c00008082641f04c1c0800e8000020201f05d0b04c1c03a0000080807c13050200f00e8
  | 8, 1, 13 => 0x670080807c1704c1c03a0000081f55013070200a80e8000020201f05c6204c1c03a000009a80201f04c1c0800e80000202013070200a22503a0000080807c13044340800e8000021d80807c130442003a0000080807cd5070200a40e8000000081f070200a42a039c000087607c13070200a80e8000830080807c1704c1c03a00000a300201f04c1c0800e8000020201f290130442003a0000880248c0807c13070208000000201f04cc40803c039c0000002020fd07c130700e7
  | 8, 1, 14 => 0x23581f04c1c0800e002000008760201f04c1c080008000020201f070200a40e0ae0001bc0207c1307020038008000740080807c130702003a0000201f04c1c0802a0f00e8000021d80807c130502003a0000081f04cb9070200380080000207cd504c1c0802a03a0000080807d5404c110800e8000020401f04c1c0802a03a000000830080807c130700e70008b0201f04c1c0803c03a000000020201f044200a40e7000000080807c1804c1c039c000080807c13270200382b8
  | 8, 1, 15 => 0x207c13070200a80e0ae0020201007c13070200382b9000021c00807c130702003a0000081f04c1c0820d0a80e80000207c130441c0800e002000000000080804c210800e6000020201f550130502003a000460020201f04d260800e8002310080807c130702003a000000020201f188130700e7000020201f354130442003a0000000207c13044200a80e7000020201007c130442003a0000201f04c1c0803c8100e80000207c130702003800742000000020201f050200a40e7
  | 8, 2, 0 => 0x807c133101c0803c03a0004600207c13070200380080000807c13070206d83c03a0000cc970080807c130700e8000670080807c130805803a0000080807c13044200382b8000020223207c130702003a000009120201f05c130700e8000020219b07c130702003a0000081f04c1c0800e0002380000248c0807c130942003a0000080807c130709f0382b8000020201f04c1c0800e2ce0000000207c13050200a80e7000020201007c130502003a0000001f04c1c0803c038007
  | 8, 2, 1 => 0x207c13070200a00e00200025c020e81f04c1c0800e800000008081a41f04c1c039c000080807c1704c1c0380f8000023580807c1c0802903a000138020201f04c1c0800e80000807ca404c1c0803c03a0000080807c13070200ac008000020201007c135642003a0000080853c1f04c1c0800e8000220080807c1704c1c03a000009bb0201f04c1c0800e8000020201f04c140800e0ae0000084307c9004c1c0800e8000670080804c1c0802803a0000000807c13094200382b7
  | 8, 2, 2 => 0x807d5404c1c0803c03a0000099107c1307020038008000000080807c130700e03dc000080807e2f04c1c0800e8000020201f070200a40e08e000000330080804c1c0a00e7000020217604c1c0802803a0000000207c13044340800e7000000201f070200a43c039c000080810c1f0fc1c0800e8000023581f04c1c0802a03a0000080807c11070200a40e8000760201f04c1c0803c03a0008cc020201f04c1c0800e80000025c0807c13070200adc00000330080807c131600e7
  | 8, 2, 3 => 0x201f04c110803c039c00008d60201f04c140800e8000670080807c1c0800e0560000080807c17124130700e8000220080807c130805803a0000081f04c1c0802a038238000000080804c1c08420039c00000021d81f04c1c0800070000807cd504c1c0803c03a000460020201f070200a40e8000001d00207c1307020039c000001f04c1c0802a0f00e7000080401f04c1c0803c03a000000020201f04c1c1cc0e70000207c130441c0802a03a000008d60201f04c110800e8
  | 8, 2, 4 => 0x201f04c140803c039c000080807e2804c1c0800e80000255c0807c130702003a0000201f04c1c0803c0382b8000020980807c130702003a000000020201f04d100800e7000020201f070200a42803a0000092307c130702003800800033008081781f04c1c03a0000080807c1307020038aa80002219c020201f04c1c08200025c020201f16c1c0800e8001180081f04c1c0802a03a0000080807c1307020039ca8000220080804c1c0802803a0000080807c1304420038238
  | 8, 2, 5 => 0x220080807d7604c1c08200248c0807ca404c1c0800e9000020201f04c110802803a0000000207c13070200ac007000020201f04c1c0800e26a000460020201f04c140800e8000000cc020201f0700e055c00008086441f070200a40e8000970080807c1704c1c03a0000081f04c1c080280a80e8000001f4220080807c1c081c00000020201f124130700e7000000080807c1331020039c00460020201f04c110800e8001400cc020201f04c1c03a00019c020201f1901c0800e8
  | 8, 2, 6 => 0xd60201f04c1c0803c03a0000093407c1307020038008000028d40807c130702003a000088020201f07020038158000970080807c131982003a000008086441f04c110800e8000000080807c1704c58039c00000020201f04c570800e70000807ca404c1c0800e0ae0008d0020201f04c1c0800e80000207c130441c0d02003a00025c020205f04c1c0800e8000026441f04c1c0802a03a0000004e0081f04c1c0800e700000088330080807c13071c00000330080807c1309c0e7
  | 8, 2, 7 => 0x8b008080401f0702003a000009230201f04c110800e80000807c13070200f00e08e00025c0202013070200a00e8000020201010c130702003a000524020201f04c1c0800e80000807c130441c0803c03a0000092307c13070200a80e8001600080807c130702003a00025c020201f04c201600e8000000080805c1307028039c0019c021781f04c1c0800e8000670080807c130942003a0000cc020204307c130700e8
  | 9, 0, 0 => 0x80807c13070200a00e8460020201f04c1c0800e80080807c13070200382380000807c13070200f00e70080807c130441c0800e8008d60201f04c1c0800e8000020201f04c140800e70080807c13070200382b8000020201f04c110800e70080807cd504c1c0800e80000207c13070200a80e7008080401f04c1c0800e80080807d5404c1c0800e8000020201f070200a40e7008760201f04c1c0800e80080807ca404c1c0800e8
  | 9, 0, 1 => 0x9220201f04c1c0800e80080810c1f04c1c0800e8000220080807c13070207000020201f07020038157500020201f04c1c0800e8008081781f04c1c0800e80000202013070200a00e7000020201f04c201600e725c020201f04c1c0800e8000020201f05c130700e7088020201f04c1c0800e8000330080807c130700e70080807d7604c1c0800e819c020201f04c1c0800e8009230201f04c1c0800e8008086441f04c1c0800e8
  | 9, 0, 2 => 0x207c13070200380070080807c13070200f00e80080807c13070200a80e822c020201f04c1c0800e8000020201f04c250800e70080807c1307020038008
  | 10, 0, 0 => 0x20201f04c1c0800e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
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
  | 0, 0 => 0xffdbfc00000000000000000000ffdbff3000330032d0afff000000000003cf003cc00000000000ffdbfffff03fff3fdfefff00000000000000000000000fff0000000003ffffffffc00000000000ffdbfc000000003cc0e000ffff0000000000000000000
  | 0, 1 => 0xe38039cffdbfc0000000000000ffffffffffffc0000000000000ffffffffffffc0000000030c0affffffffffffc000000003ce0f0000000ffdbfff3f03f3f3fdfe0000000ffdbfffc003fc032d0a0000000ffdbfc0000000030c0a000ffff000003ffffc0003fff0
  | 0, 2 => 0xe38039cffdbfff3fcbf3fbfdfe000fc00fffffc00000000000000000000ff03fc0000000000000000e000f0e000000000003ce0f0000000ff03ffc3f03c3f3f0fc0000000ccd8033000330032d0affffffffffffc03cf003cfcecf000fc00fffffffff03fff3ffff
  | 0, 3 => 0xfc00fffc03fc003fc03ff0ffff039cccdb3333efb33ef2daafff0000000003fc003fc000000fc0e3e0f0e3c003cf003cfcecf0000000ccd8000000000030c0a0000000c0c0000000000030c0a000fc00fffffc000000003ce0f0000000ccd803fc003fc032d0a
  | 0, 4 => 0xfc00380c0c30003cf003cf0c8a0000000ff03fffffffc3f3f0fcfc0000000000003cf003cc0000fffffff0000000000000000000000fc00fffc0000000000000000000000000003fffffffffffff000fc00fffc00000000003ce0fe38039cccdb33332cb332b2daa
  | 0, 5 => 0xfff03ff0003ffffffffffc31f00000000f0c3c00000000030c0a000fc00fffc0000000000000000000000ff03fc03c0003c00000fff00000000000000000000000fff0000fffffc00003fffc000ffffffff00fc003c0fc3c0c0f03fff03ff0003fc03ffc03fc00f0
  | 0, 6 => 0xffffffffffffffffffffffffff039cccdb33332cb332b2daa0000000fffffff3f03fff3fdff000ffff00000003cf00003cec0fff039cccdb33fffffffff2daafff039cccdb3000000000000000000000000003fff03fff000000000000ffdbfc03c0003c3ccce
  | 0, 7 => 0xff03ffc0003c003f00c0000000ff03ffc3f000003f0f00000000ff03fc03c0003c3c0cc000fffffffffc000000003ffff0000000ffd803fc003fc03fd0e000ffff000003ffffc00000000000fffffffffffc30ffc33ffff0000000ffdbfffc003fc03fd0e
  | 0, 8 => 0x39c000003ffffc0003fdf00000000000003fc003fc000000fff039cccdb3003cf003cf0c8a000ffff00000003cf000000000ffffffffffffffc003fc03ff0f000e000fcf800000000003ce0ffffffff002400000fc000c02010000000ff03fc000000003c00c
  | 0, 9 => 0xfc00fffffc03c0003c3cecffff0000fffffffffffffffffff000ffff0000000000000000000000e000fff800000000003ce0ffff039cffdbfc0000000000000fff000000000003cf0000000000000000ffd803f0003f003fd0e0000000ffd803f0003f003fd0e
  | 0, 10 => 0xffffffffffffc03cf003cc0000000039c000003f3ff80003fdf0ff8039cffdbfc03cf003cc0000fffffff3327fccfffccffcd2f5fffffff00240003ffc03fcd2f5000ffff000000000000003ce00fff039cccdb300000000030c0afffffff3327fc03ffc03fcd2f5
  | 0, 11 => 0xfc00fffc03fc003fc0000000000000000003ffffc00000000000fc00000003fc003fc03ff00fc00000f003c003cf003cfc0cc0000000ff03ffc3f03c3f000000000000ffc3fc0000000030c0affffffffffffffc003fc032d0a03f1c1f0f1c3ffc30ffc303130
  | 0, 12 => 0xfffffff000003ffffffffffff0fc0e3e0f0e3c003cf003cc0000fffffff00fc00000f0000c0e030000000000003c3f03c3f3f0f00000000ff03ffc3f0003c3f0fc000039c000003f3fc80003fdf0000ffff000003ffcf00003ffc0000fc633324cffc30ffc30f375
  | 0, 13 => 0xfffffff000003ffffffffc00000000000000003fc003fc000000ffffffffffffc03cf003cf0c8afff03ff0003fc03cf003cc00c0e38039cffdbfc03cc003cbcccefff039cfffffc0000000000000000039c000003ffffc00032da0e38039cccdb33fffff332b2daa
  | 0, 14 => 0xfc633324cccc104cc10d255fffffffffffffffffc0003fff0fffffffccdb300000000000000000ffff000003ffffffffffffffff03ffccdbff33fff33ff2dfafc0039cc0c30003cf003cf0c8afc0ffff00000003cf003cc00000000000000003ffffffc000000
  | 0, 15 => 0xff03ffc3f03c3f320a8fff0000000003ffffc03cc00000000000ff03fffffffffffffff000ffff000003ffffc00032da0fffe3fcfffbfc03cf003cfcecf00003ff0003fffc003fc0000f00000000000003fc30ffc303130000fc00f0e000000000003ce0f
  | 1, 0 => 0x39c0000000000000000000fff0000000003c3ff3c3fc0000e38039cccdb33ff3cfff3b3dba0000000ff03ffc3f03c3f3c0ccfff039cffdbffffffffffffdfe0000000ff03ffc3ff3c3f3f0fcfc0e3e000000003cf003cfcec0fff0000fffffc0000003cc000f
  | 1, 1 => 0xff03fc03c0003c3c0ccfffe000f0e000000000003ce0f0000000ffdbfffff03fff3ffff0000000ff03ffffffffff3f0fcfff0000ff03ffffffffffff0fc0000000ff03fffff03fff3f0fc0000000ff03ffc3c03c3c3f0cc000fc00fffc000000000030c0a
  | 1, 2 => 0xfffffffffffffffffffffc0000000ffff00000000003fffc000f000ffff000003fc00000032d00fff039c0000000000000000000000000000000003cf003cfcecffff039cccdb3003cf003cc0000000ffff000003c3f000003f0f0000ffff000003fc0000003ff00
  | 1, 3 => 0xfff039cccdb33332cb332b2daae38039cccdb33ffffffffffffffc0fc633324cc03cf003ccd255fffe3e0f0e3c003cf003cfcecffffe3fcfcfbf003cf003cfcecffff0000fffffc0000000000000fff0000000003ffffc00000000000039c000003ffffc00000000
  | 1, 4 => 0xfc00fffc03fc0000003ff0f000039c000003c3f000003f0f0fff0000000003ffffffffc31300000000000003fc003fc000000ffffc00fffc0000000000000000000000fffc03fc003fc032d0ffff039cffdbfff3ffbf3fffdfefff0000fffffc03cf003cfcecf
  | 1, 5 => 0xe38039cccdb3003cf003cfcecf000fffffffffffffffffffffff000ffffffffffffffffffc00000000000000003ffffffffc31f0ffffffffffffc0000000000000000ffffff03fc00000000000000000000ff03fc03cf003cfcecffffffff00fc000000000000000
  | 1, 6 => 0xe38039cccdb33332cb332b2daa000ffff00000003cf003cfcecffff039cffdbfc03cf003cfcccefffffff00000000003fffffff0fff0000ff03fc0000000000000fc0e3e000000003cf003cc0000fff039c000003ffffffffffdf0000fc00000003fc003fc000000
  | 1, 7 => 0xfffffffffc000000003cecf000fc00fffc00000000003ff0f000ffff000003c3ff00003fef0000fc00ffffffc3f03c3f3f0fcfff039cffffff332cbffff2daffff03ff000000000fc000c0000fc0fffff0e3c003cf003cfcecf000fc00f0fc00000000003ce0f
  | 1, 8 => 0xff03ffc3f03c3f3f0fcffffc00fffc03ffcf3ffcfff0f00000000000000000000000000fc0fffffffffc03cf003cfffff000fc63002403fffffffffffff000039c000003f3fc80003fdf00000000cc0333c3f03c3f3f0f8fff0000fffffffc30ffffc313f
  | 1, 9 => 0xfc633324cc000000000d255fffffff00000003cf003cfcec00000000ffffffffffc0000000f000ffff000003ffffffc03fff00000000ff03ffc0003c0032008fffffff000003ffffc03cffff0000000000000003cf000000000000ffff000003ffffc0003cec0
  | 1, 10 => 0xffffc00fffc0003cf003cfce0f000fffffffc03ffffffc03ffff000fc00000003fc0000003ff00fff039cccdb33ffffc00032da0fff039cffdbffffffffffc0000000039c00000333ef800032da0000ffff00000003cf00003cec0e38039cffdbfc0000000000000
  | 1, 11 => 0xfc00fffc03fc30ffc33ff3f000fc633324cfffffffffffffffc00380f0c3c003cf003cfccce000fc00fffc03c0003c003fe0ffc0fffff0e3c00000000000000ffffc63fffffc00003fffc020f03f001c0c1833fc30ffc302120000fffffffc0003cf00003cecf
  | 1, 12 => 0xffffffffffffffc003fc000000000039c000003332c800032da00000000ff03fffff0ffff3f1fc00000000000000000000000000000fc00fffc0003ffc03fc00f0000ffff0000000000000000000000ffff000003fc003fc000000fc0ffe0ffffc003cf003cfcecf
  | 1, 13 => 0xff03fc00000000000000000000ff03fffff03fff3f0fc1c7fc630024000c0340c0402010000000ff03ffffffc00000000000fc00ffffffc3f03c3f3fefffff0000000003ffcf3ffcc0000000ffff000003ffffffc33fff00000000fffc03fc003fc03ff0f
  | 1, 14 => 0xfff0000000000000000003ffffffffffffffffc03cf00003cecf0000000ff03ffc3f03c3f3f0fc03f0000000003fc30ffc300000000fffff0e000000000003ce0f0000000ffdbfc00000000000000000000ff03fffc30ffc303130000fc00fffc03fc003fc03ce0f
  | 1, 15 => 0xccdb33fff03fff32daae38039cccdb3333efb332b2daae38039cccdb33ff2cbff2b2daa000ffff0000000000000000000ffffc000003fffc00003ffff00000ffff000003ffffc0003fff0000fc00000003fc0000003ff00e38039cffdbfff0003f003fd0e
  | 2, 0 => 0xfc0000000000003cf003cc00000000000000003fc30ffc33ffff000ffff000003fc30ffc3031300000000fffc0330003fc032d0f0000000000003c3f0003c3f0f0fff0000ffffffffffc0003fff00000000ccd803fc003fc03ff0ffc0039cccdb3003cf003cf2daa
  | 2, 1 => 0x39c0000000000000000000fff0000fffffc0000003fc000f000039c000003ffffc0003fff0fc0e3e0f0e3c0000000003ce0fe380000000003f3fcbf3f80000000ffffccd803ffffffc03fffafff039cfffffff3fcbfffffdfffc0ffe3f3e7cc03cf003cfdedf
  | 2, 2 => 0xfc00f0e000000000003ce0f03f1c1f000003fc30ffc303130e38039cccdb33ffffff3fb2daafff039cffdbfff3fcbf3fbfdfe0000000fffffffffffffffffffe38ffffffdbffffffff3fbfffeffffffff0e3c003cf003cfcecffffe3fff0e3fc03ffc03ffceff
  | 2, 3 => 0xffffffc3f03fff3f0ffe38039cffdbfff3fcbf3f80000ffffffffffffc03cf003cffffffc0fffff0e3c003cf003cfffff000e3e0f0e00003cf00003cecffc0e3e0f0e3c003cf003cfffff0000000000000000000003ce0fffffc00fffc03fffffffffff0f
  | 2, 4 => 0xe38039cffff33332cbff2b2daffc0e000f0e00003cf003cfce0f03f00000f1c3ffc30ffc303130000ffff000003ffffffffffff0000ffffff03fffffffc3f3fffcfc0fffff0e3c3ffffc03cfffffffffffffffffc000000000000fe3f039cccdb33ff3cfff3b2daa
  | 2, 5 => 0xfff039cccdb33ff2cbff2b2daa1c7fc630024000000000000000000ffff000000000000003fff0000fffffffc000000000000000fffffffffffffffffc00000000e38039c000003f3fcbf3fbfdf0fff0000000003c3f03c3f00000fffffff00fc003c0fc3c0c0000
  | 2, 6 => 0xfc0000000000000000000000000000000ff03fffffffc3f3fffcfff0000000003ffffffc000000000fffffffc03fc003fc03ff0fffffc63fffffc00003fffcd25f1c7fc63002403ffffffffffffffff03ffccdbff332cb332b2daafffffffff03fc0000000000000
  | 2, 7 => 0xe38039cffdbfffffcbfffbfdfe000ffff000003fc00000000000fc0e3e0c0c30003cf003cfcecae38039cccdb33fffffffff2daa0001c000f1c03fc003fc0031000000000f003c003cf003cfcecfe38039cccdb300000000000000e000380c0c30003cf003cfcecf
  | 2, 8 => 0x3ffc03fc00f0e38039cffdbfffffffffffffff000ffff000003f3fc80003fdf0fff0000ff03fc03cf003cfc0ccfffffff00fc003c0fc00000f00000ffff000003fff000003fff0ffffffffffffffc0000003ff00fffe3e0f0e3c3fffffffffcecf
  | 2, 9 => 0x3ffffc0003f0f0fff039cccdb3333fff33ff2daa000039c0000000000000000000fff039cffdbff332cb332b2daae3803ffccdb3333fff332b2dfafffffffccdb33ffffffffffffaffffffffffffffffffffffcecffffffffffffffffffc03cfffff
  | 2, 10 => 0xffffffffffffffc0003ffff000ffff000000000000003fff0e38039cccdb3333fff33ff2dfafffffffffffffc3f03c3f3f0fce38039cffdbfff3fc80003fdf0000fc00fffffffc003fc03ff0ffff039cccdb33c3f03c3f320a8fffffff0000003c0fc3c0c0f00
  | 2, 11 => 0xfff000000000000003fffc0000fc0e3fff0e3fc03cf003cfcefffff03ffccdbfc0000000000000000fc00000003ffffc0003fff0e38039cccdb33fffffff2b2daafff0000fffffffc003fffc000f000e000f0e3c003c0003c3cecffffe3e0fffffc03cf003cfcecf
  | 2, 12 => 0xfff039cccdb33f3fcbf3fb2daa000039c000003332c800032da0fff0000000003fffffffffffff0000000000003ffffffff00000fffe3fff0e3fc03cf003cfcecf000fc633324ccccd34ccd4d255000e3e0f0e000000000003ce0ffff0000ffffffffffffffc000f
  | 2, 13 => 0x39cccd803ffffffc032daafffffff00fc00000003c0c0f03000e3e000000003cf003cfcecffff039cffdbffc3f03c3f3f0fc000fffffffffc0000000000000000ffff000003ffffc0003f0f0fffff9cffff33fffffffffffaffff039cccdb33fffffffffffff
  | 2, 14 => 0xfff000000000003ffc03fc0000fc0e3e0ffe3ffc3ff3c3fffeffe38039cccdb33fffff332bfffa0000000000003c3f03c3f00000fffe3e0f0e3c003ffc03ffcecffff039cccff33332cb3f2f2dabfc00000f0e3c003cf003cc000f0001c1f0f1c03fc30ffc003130
  | 2, 15 => 0xfc0e000f0e3c00000003cfce0ffc0ffe0f0e3c003cf003cfcecf0000000ccd803fc003fc03ff0ffc00000f0e3c003cf003cfcecf000ffff000003ffffffc03fffffff039cfffffffffffffffffffe38039cccdb33332cb332b2daaffffffffffffffffffffff2daa
  | 3, 0 => 0x3ffff000ffff000003ffffc0003ff00fc0e3e0f0e3c003ffc03ffceffffffc00fffffffc003ffffff0f0000000fffc0000003fc00000f000e3e0f0e3c0000000003cecf0000000ff03fffff03fff3ffff0000000ff03ffffffffffff0fc
  | 3, 1 => 0xfc0e3e0f0e3c003cf003cf0c8afff039cccdbff332cb33ff2daaffffffffffffffc003fc003100fffffff00fc003c0003c000f03fff03ff0003fc0000000000000fff0000fffffc00003fc00000fe38039cccdb33332cbffff2daffffe3e0f0e3fc03cf003ffcecf
  | 3, 2 => 0xfff039cccdb33fc003fc032d0a000039cff03fffffffc3f3fdfc000039cffdbfc000000003fdfe03f1c1f0f1c3ffc003fc003100000fc00fffc03fffffffffffffe38039cccdb33fffcbfffb2daafc0ffe0ffffc3ffcf3ffcfffcf000fc630000000c03400000200
  | 3, 3 => 0xfffffffffc000000003fffffc0ffffffe3fc03cf003cfcecf000fc63fffccffc003fc03ff5ffc0ffe0fffffc03cf003cfcecf0000000000003ffffc0003fff0e38039cccdb33fffff332bfdfafff039cfffffffffffffff2daf000fc00fffc00000000003ff0f
  | 3, 4 => 0xff03fc0000000000000fc0e3fff0e3c003ffc03cfcefffc0e3e0f0e3c003cf003cfcecf000fc00fffc03fc003fc03ff0f000ffff000003ffffc3c0ffff3000ffff000003ffffc03fffff0fff03ffccdb33332ff332f2daa0000000ff03ffc3fffc3fff0fc
  | 3, 5 => 0x3fc30ffc300000fc0000000000003cf003cfcecffff039cffffff332cb332b2daafff0000fffffc00003ffffffff000ffff000003ffffffff3fff00000000ffffffc3f03c3f3f0ff000ffff000003ffffc0003ffff0000000000003ffffffffc0000
  | 3, 6 => 0xfc0039cc0c303ffffc03cf2daaffffffffffffc000000003ffff000fffffffc03ffffc0003ffff00003ff00000333ffc00032df0fff0000ffd803ffffffffffd0e000fffffffffc000000003ff0f03f1c000f1c03fc30ffc303100ffffc00fffffc0000000000000
  | 3, 7 => 0xe000fcf803fc003fc03ef0ffff039cccdb33332cbffff2daa000039ccc0333fffffc3f32da8ff8039cccdb33fffff33ef2daafffffff000003ffffc0003fff0fc0fffff0ffc003cf003cfcfcf000fc633324cc0000000000000fffffff00fc00000fc000c0f03
  | 3, 8 => 0xfffffffffc0000000000000e38039cccdb33ff2cbff2bffaf0000000000003fffffc3f00000fffffffffffffc3ff3c3fffeff000fc63000000000000000d250fff039c00033003ffc03fc00a0fff00000003fc0000003fc0000fff0000fffffc00003c3f0000c
  | 3, 9 => 0xe380000ffd803f3fcbf3fbfd0efc0ffffffffc003cf003cfcecf0000000ff03fffc003fc0000000000000000003fc003fc03ff0ffc0fffffffffc03cf003cfcecffffe3e0f0e3c00000000000000fff0000000003ffffffffc00f0fffffe0ffffc003cf003cfcecf
  | 3, 10 => 0xfff0000000003fff03fff00000e38039cffffff332cb332b2daf1c7fc633324cc00000ccd4d255000fc00fffc03fc003fc03ffff000e000f0e00003cf003cfcecf0000000ff03fc000000003f0fc000fc000000000000000000000
  | 3, 11 => 0xe38039cffdbffffffff3fbfdfefc0e3e0fffffc03cf003cfcecffffffffffffffffcf3ffcfffcf0000000ff03ffc3f03c3f3ffff00000000000000000000000000000039cffd803f3fcbf003fdfeffffc63002403ffffffffc0201ff8e3fcfffbfc03cf003cfcecf
  | 3, 12 => 0xffffc00fffc03fc003fc03ff0f000fc63ff27ffc3f03c3f3f2fdfff03ff00000003ffc03fc00f0fc0e380f0e30003cf003cfce8fffffffffffc000000000000000fff039cccdb33fffff332b2daae00039cf0c3c3f3fc803cbfdfe000fc630024000000000000201
  | 3, 13 => 0x3ff0003fc00000000000f0000fc00fffc03ffffffc03ff0ffffe3fcfcfbf3fffffffffefeffff0000fffffc03ffffffc00ffe38039cccdb33332cb332bffff0000000ff03ffc3f03fffff0ff03f1c1f0f1c3ffc30ffc300000ffffffffffffffc30ffc300000
  | 3, 14 => 0xe38ff9cfffffffffcbfffbffff0001c1f0f1c3ffc30ffc303130000fc00ff03fffff03c3f3fffcffffffffffffc00003fffffffffff0000fffffc3c0fffffc0f0f000000000000000003fffc000fe38039cccdb333f2ff3f2f2fabffffffff0ffc003cf003cfcecf
  | 3, 15 => 0xfc00ccd803fc003fc03ff0a0001c000f1c3ffc303fc303130ffffffff0e3c00000000000000fff0000fffffc00003fffc0000000000000000003cf003cc0000fff03ff0003fc03ffc03fc0000fffe3e0ffe3fc03cf003cfcecf0000000ff03fc00003c3f0000c
  | 4, 0 => 0xe3803ffccdbff332cb332b2dfa03f00000f003ffc30ffc303030000fffffffffffc003fc03ffff000fc00fffc00000000003ff0f000fffffffffc03ffc03ffffffffffc63fffffc0c037fffc020f0000000000003ffffffffffff0fffe3fff0e3c003cfc03cfcecf
  | 4, 1 => 0xffffc00fffc03fffffffffce0ffff0000ff03ffc3ff3c3fff0fcffffffffffffc00003fffc000fe3f039ccfdf3f332cbff3b2daafc0ffe0ffffc003cf003cfffcf0000000fffffc000000000000f000fc00fffc03fc003fc032d0affffffffffffff3fcbf3fbfdfe
  | 4, 2 => 0xffffc00000003fffffffffff00fff0000ffffffc3f03fffff0ff000ffff00fc000000000000f03fc0ffffffffc3fffffffcffffffc0e3e0f0e3c3ffffffffffffffc0ffe0ffffffffff3fffffffffff000000000003ffc03fc000003f00000f1c3c00003fc300000
  | 4, 3 => 0xfff0000ff03ffc3f03c3f3f0fcfffffe0ffffc3fffffffffffcfffffc00fffffffffffffffffff000fc00000003ffffc0003ff00fff000000fc00000003c0c000300000000000003c0fc3c0c0f030001c1f0f1c3c0000000003130fc0e3e0f0e3c3ffffc03cfcecf
  | 4, 4 => 0xffffc00fffc03ffffffffc0000fc0ffffffe3fffffffc3ffffff00003ff00000003ffc000000f0ffffffff0e3c3fffffffffffff000e3e0000003ffffc0003cec0fffe3e0fffffc03cf3ffffcecffffffffffffffffffffffff0fcffffffffffffffffffffffff0f
  | 4, 5 => 0xffffffffffc3f03c3f3ffff000ffffffffffffffffff3ffffffffffffffc03fffffffffffff000fffffffc03ffffc0003fff0ff8e3fcfffbfff3ffbf3ffffff000fc00000003fff000003fff0fc00000000003ffffc03cc0000000ffffff03ffc3f03c3f3f0fc
  | 4, 6 => 0xfffffffffffffffffffc03fffffffffffff03ffffffffffffffcfffe3e0ffe3ffffffffffffeffffffffffffffffff03fff3fffffffffffffffffffffffffffff0ffffffffffffffffffc3f3fffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dbfdadfffffeaab02aab2b9f06dbfdadfffffffff53fffffffffff9252aab6abffffffffd460f6dbfdadfffffffff53fffffffffff9252aab6abffffffffd460ffff9252aab6abffffffffd460f6dbfdadfffffffff53ffffffff924ffff554956aabac0002b9f0
  | 0, 1 => 0xe796fbdffdbfea2b8aa2b2b9f0ffffffffffffeaabaeaab2b9f0ffffffffffffffffffffffffffffffffffffffffffffffffffff6dbfdadfffffffff53ffffffff6dbfdadfffffffff53ffffffff6dbfdadfffffffff53ffffffff924ffff554957ffffc0003fff0
  | 0, 2 => 0xe796fbdffdbfff3fcbf3fbfdfe6dbfdadfffffeaab02aab2b9f024948a5ff03fe82b0282b2b0f0480e100f0e00155451554fce0f24948a5ff03ffc3f03c3f3f0fc492b508eefc03fd453fd4f6f0fffffffffffffffffffffffffff6dbfdadfffffffff53ffffffff
  | 0, 3 => 0x492fd08fffc03fd453fd4fff0ffffb7deeeffbbfffffffff6faffff9252aab6abffffffffd460ffc0e3e0f0e3c157cf157cfcecf492b508eefc03fd453fd4f6f0f480a100e0e00155451554f4e0f6dbfdadfffffffff53ffffffff492b508eefc03fd453fd4f6f0f
  | 0, 4 => 0xfc0a3c0e0e38157cf157cf4e8fb6ddaf7ff03fffffffc3f3f6fcfc08240a0a28157cf157cd460fffffffffffffeaabaeaab2b9f0492fd08fffc02a8002a802b900000000000000155451554d460f492fd08fffc03fd453fd4fff0fe38279cccdb33332cb332b2daa
  | 0, 5 => 0xb6d02f70003fc02bac02b000f06c0e1a0f0e3c157c5157cfcecf492fd08fffc03fd453fd4fff0f24948a5ff03ffc3f03c3f3f0fcfff9252aab6aaaabaeaab000006db0000aab6a800003fffc000fdb6b75a00fc003c0fc3c0c0f03b6d02f70003fc02bac02b000f0
  | 0, 6 => 0x6dad554954000000002b9f0fffb7deeeffbbfffffffff6faf6db6dadfffffff3f43fffffdff924ffff554957ffffc0003fff0fffb7deeeffbbfffffffff6faffffb7deeeffbaaabaeaab229a06db9000aab6abfff53fffd460f6dbfdadfffffffff53ffffffff
  | 0, 7 => 0x24948a5ff03ffc3f03c3f3f0fc24948a5ff03ffc3f0282b3f0f024948a5ff03ffc3f03c3f3f0fc0006dad554954000000002b9f0492fd08fffc03fd453fd4fff0f924ffff554957ffffc0003fff00006dad554954000000002b9f06dbfdadfffffffff53ffffffff
  | 0, 8 => 0x924ffff554957ffffc0003fff06db9000aab6abfff53fffd460ffffb7deeeffbbfffffffff6faf924ffff554957ffffc0003fff0ffffffffffffffffffffffffff492f508fefc03fd453fd4fef0f9240252000000000ac0000000024948a5ff03ffc3f03c3f3f0fc
  | 0, 9 => 0x6dbfdadfffffffff53ffffffff6db0000aab6a955453fffd460fda4fffff5e957ffffd554fffff492fd08fffc03fd453fd4fff0fffffffffffffeaabaeaab2b9f0fff9252aab6abffffffffd460f4106d08ffd803f1443f14bfd0e492fd08fffc03fd453fd4fff0f
  | 0, 10 => 0xffffffffffffffffffffffffff924ffff554957ffffc0003fff0ff9effdfffbfff7ffbf7ffffffb6d4af71103fc02bac02b090f09240252000000000ac00000000924ffff554957ffffc0003fff0fffb7deeeffbbfffffffff6fafb6d4af71103fc02bac02b090f0
  | 0, 11 => 0x492fd08fffc03fd453fd4fff0f9249252000003ffffc00014600492fd08fffc03fd453fd4fff0ffc0c2e0f0a3c157cf157cfc6cf24948a5ff03ffc3f03c3f3f0fc6c9e9a5ffe3ffd7f53d7fffeffffffffffffffffffffffffffff03f1c1f0f1c3ea830ea8303130
  | 0, 12 => 0xfffffffffffffffffffffffffffc0e3e0f0e3c157cf157cfcecfdb6b75a00fc003c0fc3c0c0f0324948a5ff03ffc3f03c3f3f0fc24948a5ff03ffc3f03c3f3f0fc8206fbd554957f3fc80003fdf0924ffff554957ffffc0003fff000048211100440000000009050
  | 0, 13 => 0xffffffffffffffffffffffffffdb69252aab403ffffffd4d460fffffffffffffffffffffffffffb6d02f70003fc02bac02b000f0e796fbdffdbfff3fcbf3fbfdfeefb279ceeffba2228aaab229a0924b7de444913ffffc00036fa0f3cb7deccdb33fffff332b6faa
  | 0, 14 => 0x48211100440000000009050fffffffffffffffffeaab3fff0ffffffffffffeaabaeaab2b9f0924ffff554957ffffd554ffffff7d27ffccdbff33bef33bb2dfafe4b7dee4eb93ffffd57cf6faffe4fffff5ebd7ffffd57cfffffdb69252aab403ffffffd4d460f
  | 0, 15 => 0x24948a5ff03ffc3f03c3f3f0fcfff9252aab6abffffffffd460f24948a5ff03ffd7f53d7fff6ff924ffff554957ffffc0003fff0ffffffffffffffffffffffffff49290a5aab557fd453fd4d46ff00000000000000000000000000492fd08fffc03fd453fd4fff0f
  | 1, 0 => 0x924ffff554956aabac0002b9f0fff9252aab6abffffffffd460fe38279cccdb33332cb332b2daa24948a5ff03ffc3f03c3f3f0fcffffffffffffffffffffffffffb6ddaf7ff03fffffffc3f3f6fcfc0e3e0f0e3c157cf157cfcecf6db0000aab6a800003fffc000f
  | 1, 1 => 0x6dbd8a5ffb7fffff53fffff6ffffff352faf6abfffffffffce0f6596dadffdbfff7f53f7fffffffffdaf7ffb7ffffffffffff6fffffdaf7ffb7ffffffffffff6fffffdaf7ffb7ffffffffffff6ff24948a5ff03ffc3f03c3f3f0fc492fd08fffc03fd453fd4fff0f
  | 1, 2 => 0xffffffffffffffffffffffffff924ffff554956aabad554eb9ff924ffff554957ffffc0003fff0ffffffffffffeaabaeaab2b9f0000000000000155451554d460ffffb7deeeffbbfffffffff6faf924ffff554957ebfac0003f9f0924ffff554957ffffc0003fff0
  | 1, 3 => 0xfffb7deeeffbbbbbefbbbb2daae38279cccdb33776db776f6faffc0ca61b1a2c557cf157cdd65fffff3f2faf7ebfffffffffcecfffff7fefefffbfffffffffefef6db0000aab6a800002aab00000fff9252aab6abffffeaab14600924ffff554957ffffc0003fff0
  | 1, 4 => 0x492fd08fffc03fd453fd4fff0f924ffff554957ebfac0003f9f0fff9252aab6abffffffffd460f4929000aab403fd453fd4d460ffffff5afffeaaaabaeaab2b900492b508eefc03fd453fd4f6f0fffffffffffffffffffffffffff6db0000aab6a955453fffd460f
  | 1, 5 => 0xe38279cccdb33776db776f6faf0006dad55495555451554fffff0006dad55495555451554fffff00000000000000000000000000ffffffffffffffffffffffffffb6dffffff4bfeaabae82b2b9f024948a5ff03ffd7f53d7fff6ffdb6b75a00fc00280ac28000900
  | 1, 6 => 0xebab79ceeff33ff6dbff6f6faf924ffff554957ffffd554fffffffffffffffffffffffffffffff6db6dadfffffc00003fffeb9fffffdaf7ffb7feaabaeaab2b0f0fc0e3e0f0e3c157cf157cfcecfffffffffffffffffffffffffff492fd08fffc03fd453fd4fff0f
  | 1, 7 => 0x6dad554954000000002b9f0492fd08fffc03fd453fd4fff0f924ffff554957ffffc0003fff06dbfdadffffffebf03ebf3f9fcefb279ceeffbb332cbffff2daf9240252000000000ac00000000fe4fffff5ebd7ffffd57cfffff492f508f0fc017d4517d4fcf0f
  | 1, 8 => 0xb6ddaf7ff03ffebfafc3f3f0fcfffff5afffeabfffffffffff0f4929000aab403fd453fd4d460ffc0efedf5ebd557cf157cfffff000000000000155451554d460f924ffff554957fbfec0003fdf024948a5ff03ffc3f03c3f3f0fc6db0000aab6a800003fffc000f
  | 1, 9 => 0x48211100440000000009050ffffffffffffffffffffffffff9249252000003ffffc00014600db6fffffffd57ffffffd4fffff24948a5ff03ffc3f03c3f3f0fcffffffffffffffffffffffffff9249252000003ffffc00014600924ffff554957ffffc0003fff0
  | 1, 10 => 0xfffff5afffeabfffffffffff0fdb6fffffffd57ffffffd4fffff000fd08554803fd4500003ff00fffb7deeeffbbffffeaab36fa0ffffffffffffffffffffffffff924b7de444913ffffc00036fa0db6fffffffd57ffffffd4ffffff7dffffffdbfeaabaea2b2b9f0
  | 1, 11 => 0x492fd08fffc03fd453fd4fff0f000482111004555451554dd65ffc0e3e0f0e3c157cf157cfcecf492fd08fffc03fd453fd4fff0ffe4fffff5ebd6aabac0282b9f06db0000aab6a800003fffc000f03f141e0e1c3aa830ea8302120db6fffffffd57ffffffd4fffff
  | 1, 12 => 0xffffffffffffffffffffffffff924ffff554957bbbec0003bdf024948a5ff03ffc3f03c3f3f0fc4808000a0a00155451554d460f492fd08fffc02a8002a802b900ffffffffffffeaabaeaab2b9f0db6fffffffd57ffffffd4ffffffd2ffe8ffffc3ffcf3ffcfffcf
  | 1, 13 => 0x6dbd8a5ffb7feaab02aab2b0f06dbd8a5ffb7fffff53fffff6ff18690420024000c0340c040201b6ddaf7ff03ffffffe82b3f6f06dbfdadfffffffff53fffffffffff9252aab6abffffffffd460f924ffff554957ffffc0003fff04922508eefc0375453fd4f6f0f
  | 1, 14 => 0xfff9252aab6aaaabaeaab00000ffffffffffffffffffffffffff6dbd8a5ffb7fffff53fffff6ff03f10120a142aa830ea8300000da4fffff5e957ffffd554fffff6596dadffdbfea2b02a2b2b9f024948a5ff03fe82b0282b2b0f0492fd08fffc03fd453fd4fff0f
  | 1, 15 => 0x6dbb58ceeffbbfff53ffff6faff3cb7deccdb33fffff332b6faaebab79ceeff33ff6dbff6f6fafdb6fffffffd56aabaea802b9f0249fd08554aabfd45002b3ff00db6fffffffd57ffffffd4fffff492fd08fffc03fd453fd4fff0fe796fbdffdbfff3fcbf3fbfdfe
  | 2, 0 => 0xfe49252a0a283ffffd57cd460f00000000000000000000000000924ffff554956aabac0002b9f04922508eefc0331043fd4f2d0f24948a5ff03ffc3f03c3f3f0fc6db0000aab6a955452aab14600492b508eefc03fd453fd4f6f0ffc0a7cce4eb9157cf157cf6faf
  | 2, 1 => 0x924b7de444912aabac000229a024900000002a80000002b00000820279c444913776d800036fa0fc0e3e0f0e3c157cf157cfcecfe790210aa92abf3fcbf3f9440edb6fffffffd57ffffffd4fffffefb6fbdfffffff3fcbfffffdfffc0ebe1f1e3c557cf157cfdedf
  | 2, 2 => 0x480fd08f5e803fd451554fff0f03f1c1f0f1c3ea830ea8303130f7db7deeedbbbffffff3fb6faeffffffffffffffbfeffbfbfdfe000000000000155451554d460ff7dffffffdbffffffff3fbfffefffffffffffffffffffffffffffede3f7f0e3fd57ffd57ffceff
  | 2, 3 => 0x6db48a5ffb7ffc3f03fffff0ffe796fbdffdbfff3fcbf3fbfdfefffffffffffffffffffffffffffc0efedf5ebd557cf157cfffffd80e3e0f0e14157cf1554fcecffc0e3e0f0e3c157cf157cfcecf000000000000155451554d460ffffff5afffeabfffffffffff0f
  | 2, 4 => 0xeba279ceeff33332cbff6f2daffc0e340f0e28157cf157cfce0f01b00000a142800002a8300000924ffff554957ffffd554fffffb6dffffff4bfffffffc3f3fffcfe4fffff5ebd7ffffd57cfffffffffffffffffeaabaeaab2b9f0e3f379ecedf3bbb3cfbb3b2daa
  | 2, 5 => 0xfffb7deeeffbbfffffffff6faf18690420024000802408000000924ffff554956aabac0002b9f0db6fffffffd56aabaea802b9f0fffffffffffffffffeaab3fff0e796fbdffdbfff3fcbf3fbfdfefff9252aab6abebfafebf1400cdb6b75a00fc003c0fc3c0c0f03
  | 2, 6 => 0xfc08240a0a28157cf157cd460f24948a5ff03ffd7f53c3f3f6fcfff9252aab6abffffffffd460fdb6fffffffd57ffffffd4fffff6db4821bbb6ec00003fffc905f18690420024015d4755d4d460ff7d27ffccdbff33bef33bb2dfaffffffffffffeaabaeaab2b9f0
  | 2, 7 => 0xefbffbdfffffffffdbffffffff924ffff554957ffffc0003fff0fc0e3e0f0e3c157cf157cfcecfe38279cccdb33776db776f6faf0121c080f1c02a8002a800310024040a0f003c157c5157cfc6cff3cb7deccdb32aabae222229a0e002380c0c301574d1574f4e8f
  | 2, 8 => 0xe796fbdffdbfff7fdbf7ffffff924ffff554957fbfec0003fdf0fffdaf7ffb7ffffffffffff6ffdb6b75a00fc003c0fc28000f00924ffff554957ffffc0003fff0fffffffffffffffffeaab3fff0ffff3f2faf7ebfffffffffcecf
  | 2, 9 => 0x924daf7550157ffffc0003f6f0f7d27deccdbbb33bef33bb2daa8206fbd554956a2b880002b9f0fffffffffffffbbbefbbbbbdfaf3c27ffccdb7733bef332b2dfaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 10 => 0x924ffff554957ffffc0003fff00006dad554954000000002b9f0e38279cccdb33332cb332b2daafffffffffffffebfafebf3f9fce796fbdffdbfff3fcaa2b3fdf0492fd08fffc03fd453fd4fff0ffffb7deeeffbbebfafebf369acdb6b75a00fc003c0fc3c0c0f03
  | 2, 11 => 0x6db0000aab6a800003fffc000ffc0e3e5f0e3d557cf157cfcefff7d27ffccdbfe22bae22b229f0924ffff554957ffffc0003fff0fbeb7deeeff33fffffff6f6faf6db9000aab6abfd453fffd460f6c0e1a0f0e3c157c5157cfcecffdbe3e0faf7e957cf3ffffcecf
  | 2, 12 => 0xfffb7deeeffbbfbfeffbfb6dae924b7de444913bbbec00032da0fff9252aab6abffffffffd460ffff9252aab6abffffffffd460ffede3f7f0e3fd57ffd57ffceff0004821110044444104444d255d80e3e0f0e14157cf1554fcecffff9252aab6abffffffffd460f
  | 2, 13 => 0xdb6b7deeefd13ffffffd4f6faf492250800fc00000003c0c0903900e3e050414157cf1554fcecffffffffffffffebfafebf3f9fc0006dad554954000000002b9f0924ffff554957ffffc0003fff0fffffdeffffbbfffffffffffaffffb7deeeffbbfffffffff6faf
  | 2, 14 => 0xfed8252a0a2a957ffd57fd460ffc9ebe5ffe3ffd7ff3d7fffeffe38279cccdb33776db332b6faa24948a5ff03ffc3f03c3f3f0fcfede3f2f0e3e957ffd57ffcecfeba279cccff33332cb3f2f2dabfc08240a0a28157cf157cd460f0361c1f0f1c16a830ea8003130
  | 2, 15 => 0x6c0e100f0e2815545157cfce0ffc0ffe8f5ebc3ffcf157cfffcf4102508ccd80375453754f6f0f6c00000a0a2815545157cd460f924ffff554957ffffd554fffffefb279ceeffbb776dbffff6faff3cb7deccdb33bbbef332b2daaffffffffffffffffffffffffff
  | 3, 0 => 0x924ffff554957ffffc0003fff0fc0e3e0f0e3c157cf157cfcecf6dbfd08fffeabfd453ffffff0f4920000aab40000003fd4c000f480e1a0f0e14155451554fcecf24948a5ff03ffd7f53d7fff6ff24948a5ff03ffd7f53d7fff6ff
  | 3, 1 => 0xfc0e3e0f0e3c157cf157cfcecfe79279cccdbbb332cb33bb2daaffffffffffffeaabaeaab2b9f0db6b75a00fc003c0fc3c0c0f03b6d02f70003fc02bac02b000f06db0000aab6a800003fffc000fe38279cccdb33332cb776f2daffc9e3e0f0e3e957cf157ffcecf
  | 3, 2 => 0xfffb7deeeffbbfffffffff6fafb6dffffff4bfffffffc3f3fffc0006dad554954000000002b9f003f1c1f0f1c3ea830ea8303130492fd08fffc03fd453fd4fff0fefbb79ceeffbbfffdbffff6faffd2ffe8ffffc3ffcf3ffcfffcf10490420000000c03400000200
  | 3, 3 => 0x480edadf5e95555451554ffffffedffffffebfffffffd7ffffff492fd29fffc47fd453fd4fff5ffdbffedffffffffff3ffffffff00000000000015545000014600f3cffffdddb77fffff332bfffafffb7deeeffbbfffffffff6faf480ed08f5e80155451554fff0f
  | 3, 4 => 0xb6ddaf7ff03feaabae82b2b0f0fe4e3f7f0e3d557ffd57cfcefffe4f3f2f0e3c3ffffd57cfcecfdb6ff5afffc03ffffffd4fff0f924ffff554957ffffc140ffff3924ffff554957ffffc0003fff0f3c27deccdb33332ef332b2daa24948a5ff03ffc3f03c3f3f0fc
  | 3, 5 => 0xfc08240a0a28157cf157cd460fefb279ceeffbb332cbbbbb2daa6db0000aab6a800003fffc000fffffffffffffffffffffffffff24948a5ff03ffc3f03c3f3f0fc924ffff554957ffffc0003fff0000000000000155451554d460f
  | 3, 6 => 0xfe4b7dee4eb93ffffd57cf6fafffffffffffffeaabaeaab2b9f0db6fffffffd57ffffffd4fffff92427ff44495733bec00032df0fffff5afffeabfffffffffff0f0006dad554954000000002b9f003f1c1a0f1c2aa830ea8303100ffffffffffffeaabaeaab2b9f0
  | 3, 7 => 0x492f508fefc03fd453fd4fef0fefb279ceeffbb332cbffff2dafb6db7deee4bbbfffffc3f36facffcb7deecfbb3fffff77ef6faffffffffffffffffffeaab3fff0fc0e7e8f0ebc157cf157cfcfcf00048211100440000000009050924275a004800000ac00000900
  | 3, 8 => 0xffffffffffffeaabaeaab2b9f0e38279cccdb33776db776f6fafb6d9252aa02abfffffc3f1460cffffffffffffffffffffffffff00048211100440000000009050b6d02d60003b802bac02b000a024900000002a80000002b000006db0000aab6a800003ebf0000c
  | 3, 9 => 0xe796f18ffdaabf3fcbf3fbfd0eff6ffffffffd7fffffffcfffff6dbd8a5ffb7fffff53fffff6ff000000000000155451554d460ffc0efedf5ebd557cf157cfffffffff3f2faf7eaaabaeaab288c0fff9252aab6abffffffffd460fffffffaffffebfffffffffffcf
  | 3, 10 => 0x9249252000002aabac00000000fff9252aab6abffffffffd460fe38279cccdb33332cb332b2daa0c348213324cc00000ccd49055492fd08fffc03fd453fd4fff0f480e100f0e00155451554fce0f24948a5ff03fe82b0282b2b0f0000fd08554802a80000002b900
  | 3, 11 => 0xf7dffffffdbffffffff3fbfffefc0e3e0f0e3c157cf157cfcecfffffffffffffffffffffffffff24948a5ff03ffc3f03c3f3f0fc24948a5ff03fe82b0282b2b0f0c306fbdffd957f3fcbf14bfdfefff9252aab6abffffffffd460fff9effdfffbfff7ffbf7ffffff
  | 3, 12 => 0xfffff5afffeabfffffffffff0f24948a5ff03ffc3f03c3f3f0fcb6d02f70003fc02bac02b000f0fc0e3c0f0e38157cf157cfce8fffffffffffffeaabaeaab2b9f0fffb7deeeffbbfffffbbbb6faae606fbdf5cbd7f3fc953cbfdfe00000000000000000000000000
  | 3, 13 => 0xa500015400000000000f0db6ff5afffc03ffffffd4fff0fffff7fefefffbfffffffffefef6db0000aab6a800003fffc000fe38279cccdb33332cb332b2daa24948a5ff03ffc3f03d7fff0ff03f1c1f0f1c3ea830ea8303130ffffffffffffeaabaeaab2b9f0
  | 3, 14 => 0xefbffbdfffffffffdbffffffff0000c0d0508140000000003130249fdadff4bfffff53c3f3fffc6db6dadfffffc00003fffeb9ff6db0000aab6a814053fffc060f000000000000000001554c000fe38279cccdb33372db372f2fabff6f7faf0ffc17fcfd7fcfcfcf
  | 3, 15 => 0x492fd08fffc03fd453fd4fff0f01b1c0d0f1c3ea8302a8303130ffffffffffffeaabaeaab2b9f06db0000aab6a800003fffc000f000000000000155451554d460fb6d02f70003fc02bac02b000f0ffffbf7fff7ffffffffffffeff24948a5ff03fe82b03c3f2b0fc
  | 4, 0 => 0xe3827bdccdb77332cb332b2dfa03f18170f143ea830ea8303030492fdadfffd57fd453fd4fffff0006d08554800000000002b9000006dad554954000000002b9f07df9042aab6a80c037fffc020f000000000000155451554d460ffe4e3f2f0e3c157cfd57cfcecf
  | 4, 1 => 0xfffff5afffeabfffffffffff0ffffdaf7ffb7ffffffffffff6ffffffffffffffeaabaffffeb9ffe3b279ccedf3b332cbbb3b2daafc0efe8f5ebc157cf157cfffcf00000000000000000000000000492fd08fffc03fd453fd4fff0fffffffffffffffbfeffbfbfdfe
  | 4, 2 => 0xfffff5afffeabfffffffffff0f6db48a5ffb7ffc3f03fffff0ff00025080048000000000000900ff6ffffffffd7fffffffcffffffc0e3e0f0e3c157cf157cfcecffdbffedffffffffff3ffffffffb6d02520002a802bac02b0000001b00000a142800002a8300000
  | 4, 3 => 0xfffdaf7ffb7ffebfafebf3f0fcffffffaffffebfffffffffffcfffffffffffffffffffffffffff924ff5a554803ffffc0003ff00492000000b400000003c0c0003000000000000014050140c06030000c0d0508140000000003130fe4f3f2f0e3c3ffffd57cfcecf
  | 4, 4 => 0xfffff5afffeabfffffffffff0ffedffffffebfffffffd7ffffff92402f700015402bac000000f0ffffffffffffffffffffffffff924f3f2504143ffffc0003cec0fdbe3e0faf7e957cf3ffffcecfffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 5 => 0x2496dadff4bffc3f03c3f3f9fcffffffffffffffffffffffffffffffffffffffffffffffffffffdb6fffffffd57ffffea803fff0ff9effdfffbfff7ffbf7ffffff000fdad554957fff500003fff0fe49252a0a283ffffd57cd460fb6dffffff4bffebfafc3f3f9fc
  | 4, 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fff7ffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebf3fffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 566 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 566 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 566 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 566 then wireAt i else 0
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
  | 5 => 57
  | 6 => 443
  | 7 => 1442
  | 8 => 756
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb810055fa0b38b2f920ab01ef4e6c7deae3e730e5eafe53dbbfeb26cf095e14cd34d196cad47c42c4914bbfc13df60bc04d2618bf798740bde1e7e3bc97b871b773ef76b66dd3bfb5139a22b356b467addbcdecad73bc679ad7f78a98387bd69797528b9200f759912d58818bed3a7188c62774842f70cc827b70207fcf96f47b6c766178728eba769ec3f47538067c6c23d5fd63dccac25da10bb25d26007d5a79f8b544b9169541faba4240fe3dc8402682563e18499135909c0332c23fd82ed9d1be2bb6f5de285c20812689564d1648fcb413ae8b8312a795540fcc1ad20097d23e
  | 6, 0 => 0x28eb16c028682b0e2805420927e7fc8427c9dacf276f014c275d566226cd1c38267c851f25b2dcc52506bd7c241c2fcb23aab2d322bfe61321ef744821735bec20df12ea203a5e3120020a771fc67da81fbe22791f198d261e02d54b1d0d360c1c5ab04c1b2bc1c81aa026e11a2b673d19e8657319c87e38183fd18d181b4e4117c7785a1755425215df6bfa13ba53d5120c5798114000a2113cbed110ccefa80fd13aff0f7adde20f74c6e30f67dc600ed2668f0ebb94940e943d880c5b3f400be045820b92563209cfad7009791963093d9a5608f7037c08c692790528fa0b04bec3ef03a05b5301f9d0e401c3407e01c2c9700164b52c0138ac9900cd74a4
  | 6, 1 => 0x4a855725487795fc486797c7483b61494734ee68460eaa5945dde895446364a84407a5e843ac4158437d6c7243177fb642d40d4a42bda47141ca0d2340e917f340a8f6543eb0b1da3eaa104d3e88c29f3de641e43dc0f5a23d7357763d1483b33d093e9e3d02861c3ce9bce53b91ec243b82b2803b2df99e3ac79f9c3ab1e57939fe9d7839de84f139299cc438ff12d938cda44a38cd2699380b6bdb37e13b5d37df90b13789c91535c20f51343574fc3183c3f23182a9c73131c4353122b2b530c9565630794167304bfece301dc0012fb8e4912f84db582f45aa872f40cafe2d54167b2c9d0ce02c873b842bcb138e2adaa16e2ac880622a90e0792a65975d
  | 6, 2 => 0x6dfb31fe6df823236df55bd16d6dc3f66d5fc99e6cfce0996cf63f0c6cee43cb6cd4f15e6ca0db456bf9c2926b872e0c69de1ae3698d6d19697a285d6913ce5b67d3090c67c48342676024b9674b41986719d30966f8971d66454117662e749264d0272a64866405644dd36c627e735a616ef8685fd910b55f7df2f45e982d8d5dc6a3485d37701d5d08d1955bc59b8e5a76565959d556885965463a5914af2158dd0f385865888d584f8e385725933f56b56a4356b459cd567b01ba564034155588c8f9541aac665357a54b521615f65152ddd050365cdf4e85b5004e7db20b4e70b7f34e4e39364dfed65a4da0abbb4b62a6b44a9bb69d4a9bab1e4a936069
  | 6, 3 => 0x9563bd0994c8d79a94b43e0694916fd69452ae9f940fea7893e9c75193be97b993a0698392e3889f92d292c492bce3589169d3779115708a90faf0399081eb35905c8e048f00fe1c8de69aa98d32ffd98d1e74938cbfa31e8b8645558b18f6d189c79990895e8fbd88b44727889c907c8821854785757d7f8571c1fe854b8efa852beb308501990284c7307984961446848c62d48380612f82eb176c8266db258243325481a7b38b814d5f15800194d27ef885c97dc542da7d4981847cf42be77cce2bea7becda7a7aa07603789ab80a776124737658298975e68433742a1754741a191f7398f4a372d9cccd71c99b3171bc8b5e7148f67f6fb49b5f6f3546b2
  | 6, 4 => 0xbb69af3ebb15a429b9d36a64b85df3d1b80da781b7aabe7cb6e8bf3bb6e375cfb51b6280b498433eb443fe9eb4189bbbb3ca546cb3c1ac3eb2f7810ab25cdc71b1cc8feeb1a863b3b02d3181aff3e24aaf6bcc58ae54992bace461afac40b6c5ac117199ab9d5028ab782b5cab261322aa378908aa04b25fa990af0ea95e806ea89f4905a85758f1a7e54e00a734c0d5a671b500a623f830a5c30588a43d82a8a2c5ab50a1dd2d54a19a48bea13dc0a3a125fb8ca0c845a3a008ba1d9e85ec6f9e5ce4ca9e5013359d54ae659c4451e29c25971b9c00bbb39bb6fab09babf85d9b401eb89a018687991e95d699124af69872dbd298168c4e967649b995c8a7cb
  | 6, 5 => 0xe3f37830e3ea001fe3c028d9e38292ace2902d5de28da70de26f7440e243f253e2006013e131d703e11d35abe0a90b30e0568d4ae05251a3e00f1eecde75b8aeddc84783dc775de9db07f0b9da7a63bad9f9597fd7e0ddbcd7b1e144d751cfc0d6ddd330d6274f41d5b6b45fd5a41b0bd5542c94d4bde3bfd44dcf11d2266174d1c38146d07de3e5d05875c8cfecd867cf8b83b2cf147462cf07ec7bce2e3f12ccd397c1ccc80bf3cbc3e93ecacf9974c9d01e6dc985f115c8fb0cf6c8e8dc92c883443fc87320bdc7f9a7b6c75e79b5c69da9a5c69ab7a2c66fa402c1add0d1c1a430b3c19b1eb9c0e00fc6c094f760bfb60236bea8bcc3bde02c0cbd4b0b7b
  | 6, 6 => 0xffee4f8ffe7fa538fe1e7b6ffdedf51cfde4b463fc7a6dd1fc19689efbb77e2efb7cac70fa09fe97fa04e2def9b9134af9931ca2f8305660f7be7622f77d402ff7473bb5f6bf4f7cf65b6556f645d675f5f1b3f2f5d3f105f5d0010cf5688225f4e6e661f42767d3f30b7c66f26aa2adf13e3b36f12c9683f12b7a0df05f9828eff05f72eec1074dee46e8e8edc8251aed149cf3ecea2346ebfa8e0ceb9c36b4eb973a3aeb7c4f79eafb0c20e98abb04e962050ae90ac2ade8b04986e7d6062be7933d3be6d4cbe4e6aa2290e659d640e653cd84e62d6938e60d6ff8e58f2ec2e5723185e56e2516e54fe9e0
  | 7, 0 => 0x962ca5208ff991c08ff05a508facc2e08756717085d631f0854b334083dc174081f8119080ed280079c6dbe07778738076ca8b507689f950752c67506d5952e06c574c40693111506702c4b062a64c906037583060034db05fab79005d5497305cb050505b5f86d05a9839f05936841053fd13904f27c6e04c274a204bc7839047e33be046c56c7046b93280451b725044f8bc203b6601303a05b53039fdf87034829b80313303702dc628602b1e7b602af72fa02862a770285c8da023088800210f54d020c792f01dfd2d501dd0ad401d9bbc601c0a2e7019d61e4014b17eb0144628200e7463600e3454100ddacaa00a4a32e006f467400053e4100026d3f
  | 7, 1 => 0x1524509814a271321406477713fbf5b413b7452f13b644a213a5768b137d159a13525e141336bf781320e2ab130fd46b12f79db512d65d861288ee5b12468c381238006812373fbc12344f22122a5076121d9b95120d0f3e11cfb3ee119b4df511523d8b1145213711427efe111ba5e110b7f35f1067e67b104b6eaa0fe8f2f00f944e600f7379040f1f23940ed0b87e0e413e380e1556d90d634f9d0ca660d80c7978070c56ccd00c51f0e90c33e2950c18ba750c0893570bb538790bab3c220b4694160b20eeb60a91bd830a6775ad0a606dbb0a5779500a448bfe0a3ba75e0a3ab76a0a3627780a33c40309fcc31209c6d57d0998f6710975d7d209717e68
  | 7, 2 => 0x20c57e8d20a24590208cfc252086e9f0205b4efb202c095d2014f6c6200b511020020a771ff1dfb51fd811c61f989a2d1f732c101f5c86281f13ed181e9c7e4d1e89ccb61e2f2aaa1e106b711d1043301cbc460c1caf01861cadccc41c8d0fad1c58d3871c1b4f211bf684ce1bf5e1041b8667f21b71347e1b6db82a1b5e1ca21acd78dd1abab8251a8ed1bd1a6f1cbb1a5d35391a5bc94b1a4307a91a42a17d19f6988819edad7f19796659196f8b131967a0ba1931313f1910df2a190d62d6180d0108178e88c91784a5ec175808f017294bbb16792ffd166030cc165ad6cc163044fe1625dedb162304d015ad69bc158a5a4a1581e159152e33751525436f
  | 7, 3 => 0x2be83dee2bbb7e322b92157d2aee3edf2ae9ebb22a01efe629f3164c29b979b4293a71f92931c029291bb89a28fb3b4428a985ec2891e9e228727a44283e3326283e12892822d25f27c49a3a27b7cc6d279ef90527848d53277ca5ed274343c8273ffb7f27240e7a26dda5a626cf67d3268b5817265d765725de2d2b25c807b925ba81a22592bbe8256d331d251bbce724dbb8c024bed15324b64aa324a7126b23f4142323daf1f323d89a0723bd7fd6239b7b1523622185231f235d231151c22303c0fb22ee679722a62f7222a1d944228314d122776461226f29782238671a222e29c821f97daf21811b9d2141864721377e6e20e5525020d7c66920cc7845
  | 7, 4 => 0x36e9b4de36e2e5b536b5cd0b367e9fd23652973f3636526735d2ac5935c4d8d835ad2d643582d56735748c883521c3ed3506e00b34fe19b334d458c734b1ebf23482b84e33b070ed338ca333336bcf1032efd1de32b0d2f132958d943269850132607e9c31fa49f931cb1f3231b1172131aae3a531a30c973188b390316ec9ce30fdd95130e893b330cc821c30be63353065364c3043c96530166e862ff316df2fc3c1782f9746aa2f4d873b2f30353c2efe3e0c2eecde952e516d002e44bd4a2e30869a2e2d98992df55b692dd1e7c02dcabd7e2dc2b55f2d8598e42d62ead42d4a41062d3c4e342d3b36c72cd3970b2cb24ee02c46766c2c3c23272c0e6a0c
  | 7, 5 => 0x4434ab20440e2e5c44019ca943dd4b3943c02be143865724431e0f9143154169425cbab8421ddd71420439e541aeb76041add9084128b85840d9683a40bdba3d40615e6b403f446240251c1e402224163ff50f153fe2f8b73fbe81843fbaa9753f61959f3f0ca2f23f0b15ba3e5784fc3e4366243e22b2093e0109173dc4c6ca3daeaf7e3d9317b13d7f4eaa3d76b57e3d53b7463d536e2e3c7613233c6ac7813bc25cb53b8dcaae3b801cbc3b4e5a2a3abf5c353ab7ab1b3ab1f0823a6e72be3a15bdcf3a13611739e2f53039c351b3397b149c3971f2543969f3d6393070e13927368d38d6b086388b9820386bca8c37ed4d1737e13b5d37970a7e36ee0238
  | 7, 6 => 0x51638126513ee1765116a8f650ffbcde50d842ac50bff38b50a89573508fbf73505c8c794fda814b4f30de944ec40e8a4ea8df604e4e39364e47505d4e062f8e4deb8f024dd2f6ac4d3931b74cdeec904cd089404cafc42b4c940c4e4c39fd774becba3f4bdc2bbb4bda97b44b9524194b5a72b04b1d24574af7ca634a80849f4a6d35bf4a50ca294a1ccfee4a182dc14a1511f04966a7df49485ef249372780492d725748977e174884a17c482c689d47bc7a9a47b7d86d46ef871d46d36b8c46c0e4b8468e74ce4661f1fd463da08d4634331745da05c44563981445608cbd453a480944cc1fc544a83e89449cab7f449610f044731638446036eb444e344d
  | 7, 7 => 0x5d2467545cbea7345c5e381e5c19f3645c16ec3d5bf958ca5be9bf4c5bc1c96e5b75f5885b4549cd5b4330bb5b2601d15ae63bb05a82492a5a518d535a3f1ea55a25d2055a257fa25a1f30785a1bef2859fde2ca59e5781759c5b10e59990376597b1e44594ce2995913de895886daca5821f3d65810bbf357e148c1578522c357655bba575a5a2e5756bf3657542c31571ac8f057070c4f56f9ffcb56c6985856bbf29756b3e7e056b3893556a319c9564e7ebe563cbfc75633a51755e5f96d55cf124055c1e828554d3e5655440f995476faa35463fdb55442c475543b8d5a5422d80d53f4d42853877f18533c5098532048df531d9966529eb81251bceae6
  | 7, 8 => 0x6861f1276834609768196025681828b067d1b34a67c7435b67be2113679e92206770f194675cdf69671ae2506706b16a66c92d04669d7bca66991e536600e707652db796650b3db36501af0364fa224264e4a61b64cfb0566401096263e0daa363bab28b637fdd1c637b8abd633cdcc762f1ace062ef82f362d50a1d62d1bbfe62ccf2c46279d816626fbeda616f5571615a5d3761270de0611354e8610e0eaf6105ed1760a4d64560a14ba5603d677f5fe26b085fd8ab745faad75a5f57bf115f2c42f95ef28c9d5ee1b02f5e861e9a5e7a48b85e3f459e5e2af37d5e087dba5e0501665dfe5fd95dfd2e695ddd122b5dd64adc5d8215b45d36fb8c5d2738d7
  | 7, 9 => 0x7497e3b5746f70fc743ee0ce73c3faf373a2ad457390494973631c917336e6137318b350731551ac72bd462072bce2ca729ab36a72378e61722a8a6e7219f05b72186c6171d1ec5d719f9432718f5416717cb6c0716b0ae770dfdc7e70abd6ca70833a4e7075e59c705cf0cc7047e4446fe36aab6fe18a426fd187b46fb99b076f8996a36ed607c66eccc5766ea0082d6e843f0f6e295eb96de78ef06db19ede6da50fba6d25bd346d069cc06cb71cf26c85ab036c543ca86c27ec546bfb4b7e6bb3172d6bb2c60b6b72a6146b5988376a94b5eb6a4678106a2f348069d17f0b6938c57869031bbb68e3348068e1c6ae68ca457668c920746889e073687ffb5a
  | 7, 10 => 0x7e36f1407e17f8337e0913087e0543c57ddef6827d86fec27d6c15fc7d3b79e17caee35a7c8e66227c6316e47c1ca7b17ba056887b8560767b7562417b4e4f277b4e07a07b3c6fc47b303ff87b2246947b0f8c157afdcd527ada59fa7a9af9cf7a94adbc7a33cbf27a2e16c279fe75a079a807f879804da579751757793121c77929a61478cfeaa478af36c17897571878860f82787a04a678645c8077e914aa77d7ebe677805b8c775bb9297756b3d0771ff8517713c9a176bc47ef769aab27768628ac7679e2cb7671f94a765476527609b9cf7604072c7603029975fda0f175ab53c275973b67759330d2758df98c7567283f754a76b37514684f7498330c
  | 7, 11 => 0x88eb1ddf88ddddb188d4e9c988816c4988718ff187e642ab875bf53f86c1205886b9a16186a5779886a4b7d686a47f5d869ed60b8698f62586916997868ac88b867d885d867a875886721e1085b558cd85082156846c584a8460cb04846045eb8428696b8422344c841b59318411c8bc83fff40483e2b03383bdb7d783b60a8a8395fa128386b1e2836a57f8833ce7a0832734518322bf5c82f8a7a782bc655a829bc4ac821fca3381eb685c81c22b9281ae02be8168d1ec816145a28159c9f080c26a0880b9fb458090baef804fcc118045f8ba7fd73f5e7f6653577f16c98d7f0d5c5f7f0181c57eeebb767ed6bbf57ecb9a337ec36c387e9f91a07e498793
  | 7, 12 => 0x95b7921b9506cb2f94b4569094916fd694596daa9387512693455bfa933652cc92bce3589254013c91c827d0919a97cf91890b8691607a009144f39b913ddb9f9126fbd29113a2ba9110daea90faa97290cb44529091e7ae9063591e905c8e048fe4f7088fcf258e8f561c6c8f212ce38f203fe48f1371988f0e14ce8eef412e8eec82708ee289038eb62a0d8e8552348e6aeefe8dc6d0338d4c72af8d31ab898d2a907c8cdbabea8cd24d598cb4192a8caf76fd8c3f7de58c27b2438c22799b8befe1b18bd8affb8bcf54e98b7232308b4205528b05909f8afb01f28ac96ee18aa2b39f8a6c67b389c2244789a81592898c180c896d434e896ab4c888f93b39
  | 7, 13 => 0xa0649b20a0349ecaa01da0619ff4d8319fd19a899fd0e7a39fcf93c09fc07b8f9fa80ac89f5aee8e9f28fb8b9f1a58fd9f0120089ef6fc089ef5815a9ee8b0019ee8402f9eaa30019e90a2069e40d3f99e3579fd9e103f359de5a7b69dd551979dbfc3e49d693aad9d2c109c9d1cd3b69d1992669d16fe069cec36ec9c96a6b49c7cc1539c5cfa4a9c5871cf9c5450049c1267809beccdd89bab27c59b8fb2109b875ffd9b4c6b099b454a889b11dea19b0e5f319a3a2cdd99ffa31e99eba47299d39a8b993a6305991a769d98f6b6c898ede3119852573a980bffed97acbdb1979656a297924c449741ea31970a5a1796e4dc7b96cc2a1995ce3a6395bc18de
  | 7, 14 => 0xacf5c393acde8e7dac2ccb35ac2c6002ac1dc4f6ac124d99aba21d90aba17a17ab951a5aab8d39dcab122ea8aa7b3ef3aa1d5a1ca9ec8547a9cc75e1a9c19100a9430d46a93de178a8cdcb30a8b65b9da8b2df49a8b0567ea888b471a84c7657a83e9595a82f6569a7f7c580a7f0e008a78f31a8a76ef207a7466edca6daaecca6d67604a6b39975a651fbc7a637c91aa616e4bfa5cf1015a5b7b460a52edc54a4f402a5a4d3afe8a4c9cd0ba411b0a7a3d65963a3c6529da3a292e9a3120dc9a2ed63c6a2d4b0bba2b7fc6fa279b444a27312b7a208601ca1d88848a1ca1c46a1af4b50a189e56fa17419bfa108de05a0fc0317a0ea9daaa0b572eaa06d9418
  | 7, 15 => 0xb8d73c9cb89a4bd5b894dea5b893aa48b88be143b82e84a3b7a1f54db777c4cfb7599c14b754e947b739b4d9b72f2cf1b720a7b5b71603e4b6c19e31b6bd53e4b6a35d6db665f7e0b6348951b5ece8e1b5ae0107b5a4d64fb599ab0eb57f6ee2b57b861fb55e57c8b5582c3eb5548f5cb5179399b50b2473b4ed7f16b4b13997b4acccbbb47ea17ab40e8a33b3e0c6e7b3a760c3b3a34628b398956eb350a29bb2df2d80b2b73e45b2ab3aa7b28623cfb1935d20b0e010e0b0b93c27b06bf8f2b05e22f7b00e470fafd7ac95af7d8e39aedc33f9ae9c7476ae98a93cae30b330ae0157b3ade8777fadc0bf04adb2e3d5adadf1bbada54cd5ad7283fcad6fa7bb
  | 7, 16 => 0xc219e298c1ef4465c1e937a1c1e6d52bc1ae50e5c18604b2c1816788c1609695c15ab574c15413e7c148890ac132c639c1091217c1031900c0e45179c0b8bcd5c0ad224fc066b090c047c27ec03e47a5c03691f8bfa849dfbf9eb5febf88e24dbf40bc43bede166dbebb03bdbea8bcc3be4ffcfabe3befbebddf0d69bdd7fd38bdc78934bdb67b22bdb64b1ebdab94d2bda6d551bd9e58f2bd816734bd71a336bd67066dbd5c6637bd492427bd34167abd0f724abc9c0c5fbc1796e1bc10f554bbf0c0d5bbefa7a6bb907953bb8dba61bb77a7e4bafba5bcbaee95a9ba8f6825ba83340eba1b9cc9b9b1511cb9a197a3b951cb63b908a40ab9042b79b8f8d12b
  | 7, 17 => 0xcdf549fdcdd1fc9ccdbe22e3cda6858acd955fcccd888398cd6bcaf0cd6a433dcd679067cd413f46cd3d5fe9cd34dec0cd27f3c5ccff47ddcc6437cccc218056cbc5e90bcbc0b069cb82671bcb7526edcb67d928cb6777e5cb1388dccb0790c2caf3d69dcae3e5e9c9dbe0cfc9bb3a42c9b7449fc99c7949c9911ba5c9817139c9586994c9544dabc909674cc8975fb4c871f6cbc861f688c7f433a2c7211be5c6db6c58c6ac3bd8c6658210c627700cc61e73d1c5ce7ccec5ce5269c5c6048cc5ba0898c57678aac4f17584c4a1cf13c4a11116c4552337c3d181d7c3931b8dc3636e54c344cd9cc3418c63c3376a2fc2cd0c77c2a30e25c295c503c24e5a2f
  | 7, 18 => 0xd7b762f6d79fc674d786c149d761f70dd76134f7d75d54e0d74b9fccd744fe3fd73c3b8fd72631afd723b091d6cee20ad69cffafd6724d8dd633f60ad61e9a62d601a8e5d5858dc8d582a74bd5542c94d4f9c91cd4be3b28d4a2d4acd48c7846d42cda16d41c4f4ad41892abd40fa247d3e1e6c1d3c8e790d3c5372bd3bef083d3a72901d3a7191cd39c40ead3984e2ad3885ee8d382c7acd3628d8ed3176751d2f411f7d2efae00d1c1258dd1b12bfdd181916dd168923cd153557bd10f2d3ad0e5cc5ed0be8a52d09f043ed091563ad06336b0d02833bacfcce651cfb91ec9cfb0dcf9cf7262f4cf1008b0cebd5b67ceb9c2d7ce85770ace143b7dcdf784ae
  | 7, 19 => 0xe19c86b9e18e4544e0f8803fe0d2f4d5e0d06929e0c3e70de06c77bfe0656ffee02ea024e0277a65e01c9ac7e0183b01dff0c459dfe41a30dfe207a3dfcc4edcdfc005fcdf857193df6f9a27df6a9961dedefa8ade8b973fde6f68a2de635fcdde5a3219de23db54de1a2cf5de0c226bdda7b50cdd1950dedd191330dd0150f1dc9f5b07dc7f5a22dc7605b3dc71d6f2dc3ecb7bdc2f9540dc1e7956dc185a64dc16dd87dbef145fdb8b9fa6db57c61adb322c43db126aabdae8fa02daa0fb9dda925f1dda17b84ad9cf96d9d9c529f5d9c18a4bd9bea2ced98405e5d95f6dddd9521e35d94878acd9434aa5d8c02ba6d888c4b4d8211faad818a4a0d7b8170d
  | 7, 20 => 0xeba62559eb8657afeb5f082aeb5b6847eb345697eb1b71fbeacb7e44eac6aea5eab87239eaa3ed8bea267ae4ea010cc7e9e0f332e9a35f3de97720d0e95de944e93e7fe9e8d49d57e8bdf12de8b96856e8a59ddce89db55be8439837e835be74e7f9ecdfe7e1bd1ee7c77049e776c717e7583973e735b29ae72a9f36e716cb7ce70ad82de6d02b6de6c04563e69350a7e685ffaae65905a8e5ffc96de5eb0704e5e8cc9de5d309aae574d706e570b5f5e4d7559fe49fa958e48cc53ee47c4251e3e840e8e3dca0a4e3d9d697e3d48edae3c85480e3ac261ee38db4d9e36e83d1e330be7de2446f84e2443485e22c6feae2269ec9e1ed490ce1d7d1d1e1a96f2d
  | 7, 21 => 0xf7cbc771f7aedcd5f766e720f6be1b59f6ba9977f6a7960af6819ca5f679b8b1f64e45d9f642f83df6371d7cf5fd26dcf5ef83e5f5ef30d3f5cfbdb3f4bd442bf4b1b0cff494a606f478abacf4668ef8f43e127df41d8411f3cf99bdf3bfb546f350e6d7f2d5091bf2a5904bf287106df270447af264f621f25616d1f180fe26f1710cb0f1558e16f0ffd9aaf0a226bdf040b1d4f009cd38efc08131ef55f99cef505835ef4cb20aef237065eefdf988eed78092eec41471ee9f484bee667abeee5ea42fee587d50ee23b6ebee0f2c2aed828e9eed279227ed145c1aed0991efecc76811ec84cd3dec772b3eec6592e6ec007132ebf2933debea2dceebbf6fd7
  | 7, 22 => 0xffdf9f6affb09ff9ff68985bff5f177aff3d0c90ff0e9892feff169ffe6a0aaffde618fefde20363fd8d0b63fd59e7fcfd3b8b21fcef2995fcbd0637fca4dc33fc64b55cfc38c45cfc16a82bfc09642efbec77adfb914d86fb44f4a7fb3647f0fb2c27e1faa06856fa6b6002fa51a22ff9fde3c6f9ceb346f9b23920f8b10098f86e9ce7f84907b6
  | 8, 0 => 0x10fb98ac1023c85f0fd78a7a0f8b0a810f597a970f3fa5900f3ad1d20f0eb80d0e5a47ce0e1ba54d0e0815b50df8ccb50dc84fe20dc3730b0d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830bb540450abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a6775ad0a4627ff0a2c15650a165c040958a757091c8009089092cb088e2d480833f08107db97c8074f518406f8520306eb5efe069910f8068a0226068504fc05dedabf053879fc05133d1404d92638048b09aa0449746d03c5ab72034fb32f030b9f2e02b2e7c002b1b26b029f3d0302364b0c02211b0c01dbcf08019e5401011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2629e4ba2592bbe8254a64ef252c39f924ebbc022406283b23c8f7f12386ef39237cdf752337f35b22e2f89f22cbe4a522a83ace2272cfa3224ab55921bca9592192b39b21462e59209f6777207f553120413c611f6c42e51f598dcd1f521a9e1f233dd11f150aab1e4a28f41dedaf2f1d48f2521c4f9d401c4f95081c21cf931bfa5e071b7a5e6c1b3c369e1b23c1681afe2ed51aea0a4d194af0fa18f6971718d249fc18668b02182316f117beeb921795e897165c071915ecdf7b15c9f8f41566e6f21526407d1472a59a143b447a13a0aeff1398ef5013741cbf133beb4813172ba71306919e127e0843121250461207000811f56dd811aa665d11337061
  | 8, 2 => 0x3a9b4ae03a5d6d8d3a4ff2593a3de66b39b58883391d2efe38066d9637db8c59378e462f37839df3375cae6736703f8936650291360b2631357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f32c6f1313281b02f327bf05332624d2e3242a89b321af598316d48f4315b8c3831579351313616a9304d10ac2efb36e42ee480802e5ad0f42e1d54c32dc2dfc42d85324f2d3e919c2c6412602c07c3d52b7606152b6edaf12b57d14a2b44983c2adb030f2a709c152a4383fa2a2e847a2a03bd0c29c146902993b03c298a64c92946da27292cd5a028f77bf628c93b4a28c7ba9327b71d742788a41f2770017727335ae826516308
  | 8, 3 => 0x4f3dc68f4f23b3f54ee79c974eca5aec4ddd2f934d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934b8bd0864afeb5044ad6c4c94982a83a490f85aa48729a874824f9f147fa03ff47e83f4847aa86504732c7a14719203d460f732745c4a49d455186bb451304ac44cc331244bce07c449bf73f43cc671743007ac44273a13c423154884223348341a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f565a033f236fb03ef803273ebff62d3e95daab3dd234a33dc259163d79f0be3d5b38783d4653de3d421e443cecc7523cd658e83cc3a4413c82caf53bef7fd43bec44403b772aa23b6203c23b26574a3ac24054
  | 8, 4 => 0x649c97a1640b0b2163e0daa363ce40ab638c7ff9637cf86f632cf89862e4a824623d59bb61ba2ea6611f4c956119ebcc60e283725f0070025efb95e65ec4e5225e39d9dc5dfdfb1f5df314645d9313835d2be6265d2251fb5c99a7b05c8529465c84385a5bc117205b642e405b4549cd5abc8ed05ab1743c5a07587a5a04d7e259ae26245985c23758d9d4175843cc1457fe302e57273c375709eed657071c3856f6dacc56d70d6f563eb4525628883b561f193b55802c59551bf51d54faa4b654c439e7547a381d5459f5dc53af9a6d530624a652d9dbb352bb119b5288adbf5169f3c25148bef55146eedb5132e2df50a4bc874fd261444fb656414f47666b
  | 8, 5 => 0x79925e63796de2c778e8b0d5789c2ad677666fac775fe21d7703944876f5200b769239d876808453767fbeac7610422375a338447583527675799391755088bc749a9120744b2fc67433b9e77432ac4a74202eff73f2d57473c806ee731551ac723112c2722f1a6071d9b716709f29e06ff842d26fe334a96fc605806fc23a426fbcfbd86efb5b9c6def1a866dc9ac696ce1db266ccba2d86c3fb0cc6c2af9786c21c35c6be59fe46a9e97986a2305c369f7689d698745fb696c7d4d687be4eb686b79bd67f6d03567c38335679d2e7c670c27f966a83bea668492776673a3f3661c891c65ac0cb865a9e55465a07173658d4dec657e3cb165141a55650d0185
  | 8, 6 => 0x8d6ad0bf8d6196138d217f1f8cf9d90f8c564a1f8c2c63ac8c11d1b58bd5dd3d8af104c38addefd28abc432d89e55ab8897f98c8891d8b73890870db88d6de54887d9a7e8870e3ea87d44ae6878f7c00878bfb77866a8faf85618e7785096e75847d64f584515c62843c7a3583cb0ce182af41db8245fc6c81c436db81825f16817a4a4980f8674380bf2f29808328c38059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677eb1fcf27e6dab6a7e66cd0b7e22d36f7e1a41d17d7af2fe7d6c23487cd1c3137cc8d37b7c5cd0ed7c5b23ec7c35fc257bf5a68f7b4906297b34b1e67b0410d47a7d51517a73dcc57a72d5957a11fe8b79eed83c79eac4a4
  | 8, 7 => 0xa7b45779a787170ba7325707a637c91aa51d260fa4df6420a493f4f9a34944c9a2bcd0bba2ac0e11a2801d8da1f93924a1b7ccb99f7083209f665d639eb0b8559e6b37349e57715f9d99e6009d7dd3be9d68ef7e9d5b9bb69c2db8489be8037b9af4a6149a6fb1559a6434249a24df759a1f044199eba47299e605dd99d191d899b0d3c2992597cc98a02c33980b9786975a855b971576b396f806e596bfd52d969dce76960e6f8095f6170295a5e4029575775e94ba15be9430861d93ed392e93bc1949936e5d7d92e0a5cc92b76c1d92586433920cf37f9193bfe8916cbbed90bdf752904481bd8fac9e2b8ebcff4e8e9eb3de8dbb17a38d8d8c8c8d705020
  | 8, 8 => 0xbeaa9bedbea0b357be46a967be3cff8dbe28080dbde04f65bda79e73bd919daabd29a123bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebb314856bac7e909ba84f501ba7e6cadba6412eaba5dd02cba193071ba0d321fb9a9397fb9797ea2b94a71c2b917cd8fb91526ddb89cf869b77b7096b7304f88b6e1f9a3b6d8d75bb6b87180b5f3d32ab359fd8cb2fefee4b2716118b21132e4b12b8a76b0ba412eafe6373aafb0dd90aec60e88ae42d19aae320383ae0204a9ade1302bad59fbe6ac905a35ac6a2aeaac0707d9ac03c689abd1ae2fab8343f3ab80dad7ab31a285aae6729eaaa5def9a9dcb0daa8cdcb30a87d0737a873edcca854886da8249728
  | 8, 9 => 0xd56e1b5dd56a2110d4faffb6d4a43cbbd4950c5cd422d79ed4029aa7d3261dd9d2ef3c3dd2cc32a8d2239776d0a58c92d0a04b2cd0198869cfeaf2a6cfe6bf07cfa4cb5dcf2bfc21cf2a06eacf0f4546ce88a557cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccc2315bccb1442eccaea0ebcc48fdc4cb4cccc0cb0bf4d2cb078035caada87dca61dc07c9723d2ac88e04d1c8200e9bc7d6cdfec7b2b977c78ef939c77f12c8c6fce2b0c6baaf4ac6961c3bc665ab70c5abd254c57678aac520b378c51ebd74c4fea445c401c7bcc3edbbc0c3c94e1ec3951c46c35c2706c31a71ffc1c961a3c1a17268c18d666cc007f3c7bf932072bf604b5fbf344d4b
  | 8, 10 => 0xef56e089ee7ae469eda38237ed4cb68ced407379ed235708ec4d3744ec49cb77ec06ed34ec02065ceb5d2db6eb2abf7be9ece1f0e9dfcb52e9b0e5b2e98d012ee955a311e90c618ae8bfcb30e8b74285e857eb01e7b46f4be7919837e6dd75bfe646e807e5e6e061e5ca1755e5b9d19ce59bb07ae4f1973be48b24f7e39c45fae2b31bb3e2699555e1daa23be1b418c1e11b01c6e10884fde05891e7e052c65fe02ff8c6dfdc66f4df6958f2df3041e7dd4e61d9dcdb46dbdcae7700dbed03a1db22e5a3dab1a916da3e4308d9ce1a0cd965f631d96314cbd8a178c2d8a058a1d886ad6cd866e599d85153c2d72c1efbd702bf77d6069045d5e16ecbd5a17579
  | 8, 11 => 0xffdc5800ff86af3aff4ee851ff42f187fe4a5a22fe2600bafe02d276fdcbb131fdae81a5fd7c02acfc481500fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9e8ea12f9305a69f9073b8ff7e6f7f4f7cc7253f7c38884f6ba45b7f6b1a46cf685e5c2f65a6128f5fca222f5cfbdb3f589f083f50052a3f4ea3e47f4d53b27f4c26ffbf4a87c20f45aea18f42ebc7ef425906ef3481209f2d2750bf29d48ebf2806609f16dda4df110d2ecf0fa02bdf0ec9208f0cb414af0ca0198f0c94cbff0787967f02010b5efa22a00ef83ac5cef7f5168
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd4460553014605435015400000d426055301260543501540000000000000031511c654804000005d260153003511c654804000000000000003000d426055301001c562101302001084601530000098350553010011835055301000d42605530146054350154003511c65480400000d4260553013511c654804000000000000003150d42601540000118350553010009c460153000011835055301875083511440000118350553010000000000003001c5621013020011c154d430100000000000034605435015400001c562101302
  | 5, 1 => 0x35098150154003511c65480400150d426015400000000000000315098350154000009c460153000009c05485300150d4260154004605435015400460543501540000000000000030000000000003000d426055301150d426015400000000000000346054350154003511c654804000011c21480300481d5200d44000000000000003001c5621013020011c05485300001c56210130200000000000030000000000003
  | 6, 0 => 0x30000000000003000981501530000000260552010009836015300000000009410200000210d4200000000000000300000631012010000000000003000004605520100000154d42010000065101201001182601530000054350153000009846015300000000000000300118160153000000000000002001d52009430000118304153000000000000003000122601530000000000000030000004908200001d9200943000009d4601530000000621012020000000000003001182041530000115460153000000000000003
  | 6, 1 => 0xa46015300001183501530000016260153000009c655003000000000000003000000000000300000038842000005465480300000981501530000000000000030011c65480300000542601530000000000000030001e26015300000dd260153000000065101201000003511420000000000000030011c065143000000000000004001d5200d430000000450d42020000000000003000d42601530000000000000030001226015300001146550030000118350153000009926015300000980581530000114655003000000061508200
  | 6, 2 => 0x543501530000098160153000000062101201001183641530000118018153000000060085200000006210120200000621012010000000000003000c126015300000dd46015300000000000000300000621012020001e46015300000594601530000000000000030019d1510830000000000000030011c0540e3000000021480200001c5621013020011526015300000006210120200000621012010000000094102000d426015300000003650820000114351003000000005485200001183501530000118018153000001626015300
  | 6, 3 => 0x651012010009835015300000003511420200054350153000000062101202000000488520000118360153000011d260153000000065101201000000000000300118154153000009c6550030000000000000000000e2601530000000621012010011c0540e3000000000000003000164601530000000460552010011c0540e3000010835114300000002605520100000000000030000000000003000000000000000006260153000000000000003000c5460153000000000000003001180181530000118150153000000062101202
  | 6, 4 => 0x300114655003000000062101201001d5200d430000000000000010000046055201001d5200d4300000983501530000098018153000000021480200000983601530000118018153000011835015300000d42601530000118360153000011816015300001183201530000118360153000000046055201001d5460153000009846015300000000000000300000000000030000062101202001d520094300001d92009430000000000000030000046055201000000000000300054350153000000000000003001d526015300
  | 6, 5 => 0x450d4202001184241530000000000000030001e2601530000118350153000001626015300000002605520100000615082000000e2601530000000460552010011c65480300001d520094300000c52601530000100151143000009801815300000542601530000000000000030000000000003000006310120100098364153000000626015300000006310120100118260153000009c6550030000000000000030011836015300000000000000300114351003000001226015300000000000000300098164153000009c0540e300
  | 6, 6 => 0x62101201000d426015300000d826015300000000000000300098160153000011c0540e3000000065101201000983601530000000000000030000046055201000000000000300000000000030000000000003001180181530000098048153000005d260153000000062101202000002605520100000621012020000065101201000000000000300000621012020000000000003000983601530000000450d42020000a46015300001183505530100055260153000010d4601530000000631012010011c654803000009c0540e300
  | 6, 7 => 0x1d52009430000000420852000000062101201001d92009430000000000000030000000000003000000000000300000000000030001e4601530000000450d420200098360153000011c06514300001184641530000000154d4201000000000000300000000000030011c065143000000062101201000980481530000054350153000000000000003000000000000300012260153000009c4601530000000000000030001646015300000000000000300000460552010000026055201001181501530000006260153000000046085200
  | 6, 8 => 0x460552010000061508200001146550030000000001141020011821415300000006210120200000350552010001e4601530000000000000030001e4601530000000260552010000005908200000d426055301000d8460153000010d260153000011435100300001d5200d4300000000000000300000151082000009842415300001143510030000098460153000008046085300000d42601530000000214412020000000000003001d52009430000118360153000000000000003000000000000300000260552010000043508200
  | 6, 9 => 0x260552010000000000003000000000000300118160153000011835015300000162601530000000260552010000063101201000000000000300000000000030011825415300000004210020000000000000030005426015300000003505520100118324153000000e2601530000000000000030001e46015300000002605520100080460853000010846015300000000000000300000350552010000626015300000006210120100000000000030009c655003000000000000005000000000000300000460152000000000000003
  | 6, 10 => 0x621012010001226015300000002605520100000351082000001e260153000009836015300000000000000300118038153000000063101201000002140a20000000621012020009816015300000000000000300000000000030011816015300000000088520000000000000030011801815300000004605520100098360153000000000000003001181601530000012260153000001e460153000011c054d53000000062101201000002144120200000000000030009846415300001d92009430000000621012010000046055201
  | 6, 11 => 0xa460153000000010485202000d8460153000000042109200000982541530000000214162000011c6548030000098460153000000046055201000006510120100114351003000009832415300000000000000300000019082000011c6548030000000651012010001e26015300000000000000300000350552010011804815300001146550030000054350153000000062101201001c562101302000000000000300000000000030000a4601530000012260153000011c06514300000982141530000000000000030000000000003
  | 6, 12 => 0x118250153000000000000003000000000000300000000000030000000000003000d526015300001183501530000000151142000000000000003000000000000300000000000050000042115200001182641530000000260552010001646015300000004605520100000055082000000000000003000d4654803000000000000003000000011410200118150153000001e460153000009816015300000d426015300001180281530000000000000030000003908200000000000000300000631012010000046055201001d5200d4300
  | 6, 13 => 0x1d9420d430000000000000030009846015300000162601530000000000000040000e260153000001646015300000006210120200000000000030000000000003000542601530000118058153000000062101201001181501530000000260552010000000000003000981601530000006260153000000000000003000002605520100000000000030009c65500300001181501530000000400852000009816015300000006510120100118200c9300
  | 7, 0 => 0x3000000000000300000000000030000000084101000000000000300000000061020000026015200000006500e20000000038162000000000000003000001501520000000001001000000062101201000000000e1010000000000002000006210d2000000046002200000000000000300000000000000000006494200000000000000300000000000030000006514200000000011410200000064d4200000000540e200000000000610100000000000000000000000003000002000620000000460152000000035100200
  | 7, 1 => 0x5000000000000000000350d5200000004601520000000614162000000000000003000000081220000000621012020000015080200000000010410100000064d420000000000000020000061115200000000000000300000000d41010000046015200000000581520000000424122000000000006101000002000e2000000000055101000006500e200000003501220000000000d4101000000000000300000000000030000026015200000000000000500000001041010000000000000000000000a1010000000000000
  | 7, 2 => 0x48162000000000000003000002605520100000464152000000000054102000003500a20000000000000030000000094102000000010110100000000d41020000001812200000000480a200000004510020000000200162000000000000003000001501220000000000841010000035012200000004310d200000000005410000000000000030000043412200000000000a1000000036055200000003508520000000008d4200000006341620000000064d4200000000008410100000400d52000000000000001000000000e102
  | 7, 3 => 0x1500a200000006211520000000654802000000000000003000002600220000000000000050000015002200000004551420000000000161000000000041102000006210120200000421092000000000000000000000000000300000000d41020000000041102000006510d200000000000e1020000000000000000000001610200000420d4200000000280e2000000000000000000003601520000000000000030000015002200000000000000300000000801010000000000001000000190020000000654802000000000000003
  | 7, 4 => 0x200000048152000000000000005000000010810000000001011020000026015200000000009410200000000121010000000000003000000000000300000000000030000000000000000002601520000000000000010000065006200000000580a20000000254d42000000000816200000001500a2000000060115200000000000000300000360152000000001812200000000000e102000006311520000000350c9200000000390020000000000841010000006815200000002601520000000058022000000000000003
  | 7, 5 => 0xd41010000026015200000004540a2000000000000003000002140e200000000000000000000000161010000000085102000004601520000000150d42000000036015200000000481520000000000551010000000000005000000000000300000000000000000000000005000003601520000000150122000000026015200000000000610200000350d5200000000091520000000000000050000063416200000000480e2000000000000003000000000e1010000001812200000006500620000000028162000000062101201
  | 7, 6 => 0xa102000000000000100000350d520000000001011010000020012200000000481520000000000841010000000000005000000000000100000058d4200000002141520000000000000000000015094200000000000000000000000d4101000000000e101000000640a2000000000006102000000000a10200000000000030000001908200000000000e10200000049002000000036015200000000000000500000048162000000000000000000000480e2000000000012101000000000000000000000000010000061508200
  | 7, 7 => 0x4000a2000000042015200000004310d200000000641220000000150162000000020012200000000004110200000000c01010000000000003000004310d20000000200852000000062416200000000000e102000003040a2000000001895200000004200e200000000000000000000000121020000000000003000000000000200000000d4102000000589420000000000000030000000085100000002641220000000614162000000000000003000000000000000000018c9200000000001610100000000000010000006412200
  | 7, 8 => 0x300000000121020000000000002000000480a200000000000a1020000036015200000000000000200000001141020000032415200000000009410200000064d420000000000121000000000000003000000000000000000260152000000000000001000006510d200000002540e20000000324c8200000000000000300000001141020000000000000000000681520000000001041010000015016200000000000000200000068d420000000000000030000000000002000003240e20000000350062000000035114200
  | 7, 9 => 0x5000003510020000000204162000000005915200000002601520000000018d520000000160152000000000101101000006210d2000000035015200000002601520000000200c9200000000000000200000049002000000000000003000000005410200000000000050000000000003000006211520000000001041010000000016101000001508120000000151152000000000000002000000000a1000000060085200000000000a1000000025415200000000640a20000000000d41020000065500200
  | 7, 10 => 0x2008520000000621012010000000085102000000000a1010000000000000000000641220000000460952000000000000003000000681520000000038d520000000000161020000020085200000000000000100000200d4200000000005510100000150c1200000004609520000000000000000000000000003000000000000100000460152000000046015200000000640a2000000000000000000006540e2000000000041102000000000000300000000161020000036095200000000010810000000000541020000020095200
  | 7, 11 => 0x65142000000040016200000001601520000000008d42000000000000002000000000000200000634162000000000085102000000180e2000000000000003000000000000100000001011010000005900200000000001210200000000d41020000063416200000006150c20000000000541000000015100200000000010810000000000841010000000094102000000000000300000000061000000045514200000000488520000000054d5200000003041620000000350122000000006815200000006150c2000000015100200
  | 7, 12 => 0x3000000010110200000028d4200000004601520000000001141020000000000003000004601520000000000d41010000045500200000006500e20000000634162000000000101101000003500a20000000460152000000042012200000002601520000000000000050000000000005000001601520000000008d42000000000000003000000181520000000064122000000000055101000000000000000000001011010000046002200000000000000000000000000030000026015200000000080a20000000200d5200
  | 7, 13 => 0x20085200000000000610200000651052000000016412200000002000e20000000365082000000035012200000000000000300000001011020000000000003000006510d20000000000d4101000000181220000000260152000000000080101000000000a1010000000000003000006311520000000460152000000025412200000006510d200000000000e10200000064d420000000000000030000026015200000000000000500000001141000000003815200000000000a10200000200062000000032412200000000000e100
  | 7, 14 => 0x60016200000000000000100000000000020000000000003000003605520000000008c5200000000000e1020000045100200000004605520100000000000050000036095200000000080620000000200c9200000001500220000000350942000000000012101000006010d20000000064d4200000004210920000000000000050000000000003000000480e20000000008062000000000000003000006210d2000000000000000000000000000200000000161010000036508200000000540a20000000254942000000000000003
  | 7, 15 => 0x200122000000000000001000000080e2000000000000000000000009410200000150d4200000000000000300000000161020000046015200000000000000200000000000050000020094200000003140a200000000180a200000000000000300000048d5200000000081620000000000d41020000000006101000001500a200000000080e2000000046015200000006001620000000150d42000000036055200000000000000300000360952000000000000003000000180a200000000000000500000048152000000046015200
  | 7, 16 => 0x300000000000020000000084101000000540a200000003601520000000000000030000001812200000004210920000000621012020000000000003000000280e20000000058d420000000000000030000026015200000000000e1010000000016102000000085520000000000d4101000004601520000000000000000000000094102000004551420000000650062000000002816200000000000a1010000046095200000000280e200000004601520000000058d420000000000541020000000000000
  | 7, 17 => 0x551010000046085200000000010110100000000841010000000000003000002601520000000260152000000000000001000000000000200000350d520000000000d41020000063416200000000480e200000002000a200000000189420000000064d42000000035081200000000000000300000454d42000000015015200000000000e1010000036015200000000005410200000000000000000002815200000000000000300000000000030000046015200000004605520100000018d42000000000055101000001540a200
  | 7, 18 => 0x200122000000000041102000000000610100000460552010000000000003000004310d2000000005806200000000640a2000000000084101000000000000200000350c120000000000c01010000000000000000002500e20000000350152000000000000002000000000000300000264d4200000000000000200000000000030000046085200000000481520000000000d4102000000000000300000064d4200000002641520000000058152000000042114200000000004110200000324c820000000000000000000000114102
  | 7, 19 => 0x6494200000000000000300000000000030000000016101000000580e200000006341620000000001141020000015015200000000000e1010000000012100000003510020000000000d41020000000806200000000649420000000008d4200000001500e2000000046015200000006141620000000000000000000000000003000000000000000000200d4200000004000a20000000314162000000000000003000000641220000000351002000000001816200000006211520000000150162000000025015200000001500e200
  | 7, 20 => 0xa10100000614162000000000812200000000585520000000064122000000015080200000002601520000000068d420000000264d4200000000000610200000600c920000000000d4102000000581520000000000000030000035114200000000640a2000000025494200000000180a20000000631052000000000084101000003500a2000000026015200000000580e200000002601220000000000121020000015015200000000188120000000000000030000001915200000000000610100000000000030000000000003
  | 7, 21 => 0x100000621012020000000012101000004600a2000000000101102000004601520000000018c1200000000000e1020000000016100000000480a20000000200162000000065500200000004605520100000260152000000000114102000002040e200000000000a10200000000000000000061416200000004540e2000000000812200000000005510100000150802000000036095200000000000610200000000000030000000016102000000000000300000000000030000005815200000000000a1010000000000000
  | 7, 22 => 0x1210100000315002000000042109200000000001410100000038c12000000001900200000006150c20000000151002000000000000002000004601520000000000d41010000000000002000000000000100000000000030000000000003000000000a102000000190020000000068152000000062101201000000000e102000002008520000000000000030000000000003000000000000200000460952000000000000002000000281220000000000000030000020415200000002001620000000454152000000046085200
  | 7, 23 => 0x63115200000004000e20000000008d42000000000000003000000001610100000150d42000000035012200000006548020000000150c82000000040016200000000010110200000304152000000000104101000000000000300000000000050000063115200000004000e200000000000000000000260022000000063416200000002605520100000000000010000065480200000000000000000000000841010000000000000000001601520000000260022000000000000003000002011520000000610952000000000006100
  | 7, 24 => 0x651420000000000000030000065101201000001501220000000420852000000002909200000000090d200000000005410200000000551010000026015200000003500a20000000460152000000001816200000000000000200000260152000000000000002000000000000200000058d4200000001550020000000000000000000004894200000000000000000000324c820000000320162000000000000000000002601520000000000000000000000000005000000090920000000260152000000016015200
  | 7, 25 => 0x3650820000000000000030000004816200000002601520000000000000030000061508200000006500e200000000005410200000460152000000005812200000006510d2000000000016100000002601520000000000000000000000080101000002605520100000615082000000000016102000004340a20000000000121010000015012200000004601520000000001011010000046015200000000000000100000000d4102000004600220000000610d520000000000000030000000000000000000080a2000000000016101
  | 7, 26 => 0x4601520000000600162000000000041102000000000e10000000360552000000000012102000003609520000000460152000000000000003000000010410100000200852000000000055101000000000000500000000000000000004881200000000000e10000000454122000000000806200000006210d200000000011410200000000000030000000054102000000000e10100000000000000000025494200000003501520000000064d420000000000000030000000101102000000009410200000001011020000000000003
  | 7, 27 => 0x260152000000000006102000002009420000000000d41010000065012200000000000000300000260d4200000000000000300000064d420000000350c520000000151092000000001900200000000001210200000018d4200000000080e20000000460152000000000000000000003510020000000150d42000000000000005000000000000500000350d5200000000000000300000460552010000000000003000000000000000000000000020000000006101000000180a2000000000101102000002605520100000018d4200
  | 7, 28 => 0x434162000000000000001000000540a2000000000000000000000000000300000350152000000000000003000000490020000000000000000000000816200000001500a200000000000610100000000d4102000006211520000000000000030000042416200000001510d200000000280e200000000000000100000058d420000000000d410100000064d420000000048c1200000000010410100000000941020000000000002000000540a2000000062101202000000000a101000001500220000000000000000000046015200
  | 7, 29 => 0x121020000026015200000004601520000000000d41010000000000003000000000e10000000001011010000000000003000002000a200000000000000300000200d4200000000000000200000000000030000026055201000004601520000000000941020000000000002000006110d200000000000000200000650062000000002816200000000000000100000000841010000000000002000000000000300000350152000000001815200000000000a101000000490020000000064d420000000154d42000000000000002
  | 7, 30 => 0x2549420000000151142000000000000003000000000000200000000000000000000000003000000080a20000000150152000000001816200000000180e2000000000000002000000000000300000001141020000000000002000000000000300000260152000000063101201000000641220000000460152000000036015200000000000a10200000068d4200000001641520000000655002000000026015200000000000000300000324c8200000000540e2000000006412200000000000000200000200d42000000035114200
  | 7, 31 => 0x4310d200000000580e2000000001815200000000000e10100000000000000000015015200000000000a102000000480a200000000000000000000000000050000005815200000000649420000000000d41010000000012102000000001610100000000121010000000000003000003641520000000018152000000042500200000000011410200000000000030000065006200000000008410000000038c5200000000004110200000000000050000035100200000000180e20000000000000030000000104101000001500e200
  | 7, 32 => 0x61416200000000001610100000000000000000000108100000000081220000000000d410100000000061010000015080200000001540e20000000351142020000000000005000002009420000000000000000000000012100000000581520000000000551010000046055201000000540e2000000000041102000004000a2000000020006200000002601520000000018d42000000015016200000006210120200000000000020000043500200000000000000100000350c82000000000000003000000000000000000054c5200
  | 7, 33 => 0x2000000000a10100000460c920000000008852000000000101102000000480a2000000000000000000000000a10100000200162000000000084101000000640a200000002000e2000000026015200000003501220000000154152000000000054102000000641220000000365082000000000000003000000000000300000000000000000000105100000000000000000000460c92000000000101101000002601520000000000000010000026015200000000540e20000000200c520000000001141020000020006200
  | 7, 34 => 0x654802000000000000001000002600220000000000000030000060109200000004210920000000000d410200000451002000000036412200000000480a20000000460152000000020055200000000001210200000000d410200000164d420000000028852000000001900200000000001610000000001011020000000016102000000001210200000000d41010000065105200000002000e20000000350122000000036015200000000001610100000000000050000000812200000000001410100000000000050000000000003
  | 7, 35 => 0x64d420000000008c92000000006494200000006150c20000000000000030000062101202000000000000200000151002000000000016102000000000e101000000481620000000260152000000000000000000000000000300000048152000000026055201000000000000300000000000000000063115200000004000e2000000006815200000000010110200000000c01010000000055101000002008520000000350062000000026015200000004609520000000018c8200000000010410100000001011010000045100200
  | 7, 36 => 0x264d420000000160152000000000000003000002540a200000000000000200000008d4200000001501220000000000411020000000000000000003201520000000424d420000000028c9200000003601520000000018122000000040016200000000180e20000000455142000000000055101000003500e200000000010410100000634162000000000006102000000000000300000008952000000062101202000003200e2000000000000001000003601220000000260152000000045514200000000000a1020000000000000
  | 7, 37 => 0x350d52000000000000003000006510d200000003500a200000006341620000000460152000000004816200000000001210100000000551010000000016101000000480e200000000000000300000000000030000000000001000000000610200000615082000000000084101000003510d2000000000114102000004601520000000000000000000000000003000000010c100000000181520000000048c5200000003501520000000260152000000000000000000003601520000000018122000000000101101000000000e101
  | 7, 38 => 0xa1010000000084101000006510d200000000481620000000000000000000000000002000000000000000000154122000000000000003000000000e102000002141620000000000000030000000000001000000000000000000000000030000004815200000000000000100000350d52000000020006200000000001610100000634162000000000054102000000480e20000000200d420000000001011010000036015200000000010810000000000061010000015012200000000000000300000260152000000062101201
  | 7, 39 => 0x9410200000018d420000000028d5200000004605520100000064122000000000000000000000640a2000000036508200000000001210200000000000030000000016102000004000a2000000000054102000002001220000000650c520000000000000000000000012101000001510820000000000000030000000000001000000001610200000000d41020000000000001000000000000000000001141020000026015200000000000a100000000640a200000000001610200000008d5200000002640e2000000004815200
  | 7, 40 => 0x60016200000000000000000000360552000000000114102000000000000300000360952000000000016102000000190d20000000350152000000000000003000001509520000000000d4101000000000000500000064d4200000006141620000000000000030000000806200000000000000300000000161020000000000005000006210d200000002601520000000150c9200000004201620000000064122000000020012200000002549420000000614162000000001909200000003601520000000000000050000000000005
  | 7, 41 => 0x4340e2000000000084101000004241520000000000000000000000000003000004601520000000200942000000035015200000000000000200000068d4200000000490020000000001041010000000041102000000080e2000000035114200000000589520000000150d42000000000000001000006211520000000000000050000000000003000000000000300000068d420000000000000000000000000005000004240e200000000180a20000000324162000000000000003000004601520000000460152000000035114200
  | 7, 42 => 0xd41010000000000001000000540a2000000020109200000003505520100000200d420000000018122000000000000005000003501220000000049002000000043415200000000000000100000655002000000046015200000000000000300000215002000000065412200000000000000300000320122000000000000005000000380a20000000058d42000000000000005000002641220000000000000030000000000003000006550020000000000d410100000464d4200000000001210100000000000030000000000000
  | 7, 43 => 0x6412200000000180e200000006311520000000058d520000000000000030000000000003000000000000100000621012010000001815200000002000a200000003605520000000000000030000000812200000000000000300000000000020000000101102000002601520000000000121020000000016102000002010d200000000000000200000264122000000000000000000000000000300000000d410200000150d52000000006412200000006210120100000000121010000000016101000004601520000000000d4102
  | 7, 44 => 0x80a200000001500e200000000651420000000000551010000000000003000006510520000000000000000000000000002000000181620000000214412020000060095200000000000000000000000021010000026055201000000000a102000002550020000000000d4102000000540e20000000000d4102000000000e1010000000000003000000000000000000018152000000000012102000000008510200000325002000000000000000000000480a2000000000000001000000000e10000000324c82000000063416200
  | 7, 45 => 0x161000000046002200
  | 8, 0 => 0x1011020000000000002000000005410000000000000020000000000001000000000000000000000551000000000006100000000000e100000000000a10000000000541000000000000001000000000000000000000d5100000000000000200000000061000000000000002000000010d100000000000000100000000c810000000000d510000000000d4100000000010110000000000000020000000000002000000000e10000000000d4101000000001210200000000000000000000006100000000010c100000000000a101
  | 8, 1 => 0x3000000001510000000001011000000000054102000000008010000000000000020000000000000000000000e10000000001001000000000041102000000000000100000000151000000000041100000000001510000000000c8100000000000e10000000001091000000000085100000000001610000000000000020000000012102000000005410000000000c810000000000121000000000000002000000000e10000000000161000000000000001000000000e100000000008510000000000151000000000055100
  | 8, 2 => 0xd410000000000021000000000055101000000000000100000000c1100000000000000000000000000030000000015100000000000e10000000000541000000000016100000000000e1010000000000002000000000000100000000161010000000000003000000008010000000000000020000000114100000000001210100000000d4100000000011510000000000161020000000080100000000000610000000000801000000000095100000000011410000000001001000000000000002000000000a1000000000000002
  | 8, 3 => 0xa1000000000000001000000001210000000000c9100000000000000000000000061000000000000003000000005410000000000000020000000000002000000000610000000000c9100000000000000100000000000000000000002100000000000000100000000801000000000000000000000000a102000000008410100000000851000000000012100000000000a100000000010010000000000000030000000000001000000010110200000000000010000000100100000000001610000000000151000000000101102
  | 8, 4 => 0x100000001091000000000105100000000000000100000000000030000000000002000000000000200000000151000000000094100000000000000300000000c910000000000000030000000012100000000000000100000000d51000000000012100000000001510000000000d41000000000094100000000000e100000000001510000000000000000000000000001000000001210000000000121000000000000005000000010410100000000000020000000000002000000001610000000000151000000000101101
  | 8, 5 => 0x41102000000000000100000000000030000000012100000000000000000000000d41000000000054100000000000a100000000000000200000000121000000000000000000000001210100000000161020000000016101000000000a10000000000000000000000000000000000001610000000000121000000000000001000000001610000000000d510000000000000010000000080100000000005410200000001151000000000000002000000000e1000000000108100000000010910000000000000030000000054100
  | 8, 6 => 0x1510000000000000010000000108100000000008010000000000d4102000000000000200000000000020000000000001000000000e10000000000000020000000000001000000000a100000000000000200000000000000000000000002000000000000100000000541020000000081100000000000000000000000000010000000000002000000000a1000000000000002000000000000200000000411020000000000001000000001610000000000411020000000002100000000008110000000000d41000000000081100
  | 8, 7 => 0xe100000000008510000000000c1100000000010010000000000000000000000000003000000000000100000000000030000000101100000000000a102000000000e10100000000411000000000055100000000000610000000000d4100000000010c10000000000061000000000080100000000001210000000000c51000000000100100000000000000300000000d510000000000000020000000006102000000005510000000000c51000000000000001000000010110100000000c9100000000000000000000000d4101
  | 8, 8 => 0x100000000000020000000000003000000000e1020000000080100000000000000100000001141000000000002100000000000000100000001011020000000000001000000000000300000000d4100000000010d100000000001610000000000000030000000015100000000000a1000000000000001000000000e100000000000000100000000000030000000015100000000000610200000000000010000000101101000000000e10000000000541000000000000002000000000000100000000c8100000000000a102
  | 8, 9 => 0x151000000000000002000000000000000000000d4100000000000000100000000841010000000002100000000001610200000000000030000000101102000000000e1000000000000001000000000000000000000121000000000054102000000010d100000000005510100000000000030000000000005000000000000000000000951000000000000002000000010c10000000000851020000000000002000000000000200000000061000000000000002000000000e101000000000000300000000801000000000000002
  | 8, 10 => 0x1510000000000941000000000012100000000000000100000000000030000000000003000000000e10000000000151000000000108100000000000000100000000d4100000000008510000000001011010000000000001000000000a10000000000000000000000000001000000010010000000000c91000000000000001000000000a10000000000d410000000000061000000000000000000000000000300000000c1100000000000000300000000000010000000002100000000000000300000000d41020000000016102
  | 8, 11 => 0x10510000000000121010000000054100000000001610200000000000010000000000003000000010510000000000121020000000000002000000010d1000000000000002000000000a10100000000951000000000000000000000000610200000000411020000000000002000000000000200000000061000000000000001000000010d1000000000109100000000000000100000000121000000000006101000000000000000000000d410000000000000020000000012100000000000000100000000000020000000000001
  | 8, 12 => 0x3000000000e102000000000e100000000004110000000000811000000000041102000000000000000000000121000000000012100000000001610000000000000020000000000002000000000610100000000411000000000000000000000000000200000000151000000000016100000000000e10000000000941020000000000002000000000000200000000000030000000054100000000000e102000000000610000000000000020000000000001000000000a1000000000108100000000000e1000000000109100
  | 8, 13 => 0x200000000000000000000108100000000000000300000000000000000000101101000000009410000000000161010000000012100000000001610000000000c51000000000000002000000008010000000000c5100000000000000100000000d410100000000161000000000000001000000000a1020000000115100000000000000200000001001000000000000003000000000000100000000000000000000000000000000001510000000000d41000000000080100000000000a10100000000801000000000000003
  | 8, 14 => 0x5410200000000000030000000012100000000001610100000000d4102000000000610100000000000020000000000003000000005510000000000d410000000000000030000000000002000000000a10000000000000020000000006100000000000000200000000d410200000000000030000000000002000000000a10200000000d5100000000010010000000000d4102000000000a10000000000021000000000016100000000010010000000000000030000000000001000000000000200000000021000000000000005
  | 8, 15 => 0xe1020000000000001000000001610000000000000000000000115100000000000000100000000541020000000054100000000011510000000000801000000000000002000000000610200000001141000000000012100000000000000100000001041010000000000001000000000000100000000161020000000012101000000001510000000000d410000000000000020000000054100000000000a101000000000000300000000c810000000000000010000000000001000000000e10000000000121020000000085100
  | 8, 16 => 0x100000000061000000000000003000000000000100000000c9100000000000a10000000000000010000000016101000000000a100000000000a100000000000000000000000000020000000002100000000000000300000000d41000000000000002000000000610000000000811000000000002100000000000a1000000000002100000000000000300000000d4100000000000000200000001041010000000000001000000000e10200000000000020000000016102000000000000100000000161000000000002100
  | 8, 17 => 0x1091000000000006100000000000a100000000000000000000000541000000000101100000000010c100000000000a10100000000000010000000000003000000000000300000000061000000000000003000000010c100000000000000300000000d410100000000d41000000000000001000000000210000000000551000000000100100000000009410000000000000030000000006101000000010d100000000000000300000000121000000000000003000000000000100000000151000000000015100
  | 8, 18 => 0x81100000000001610000000000801000000000000003000000001210200000000000020000000016100000000000000200000000000010000000015100000000000000100000000d41010000000000000000000001210200000000161000000000016100000000000a10000000000151000000000000002000000000e10000000000541000000000000001000000010410100000000c110000000000411000000000016100000000000e10000000000541000000000101100000000000000200000000000020000000000003
  | 8, 19 => 0x1210200000000c5100000000000000000000001001000000000000005000000005510100000000161000000000094100000000001610100000000000020000000000002000000000e1010000000000001000000005410000000000c810000000000951000000000000001000000000a1000000000101101000000000000200000000000030000000095100000000001610000000000000000000000002100000000000000000000000801000000000101102000000000000100000000d410200000000021000000000114100
  | 8, 20 => 0x12100000000000e1020000000002100000000000000300000000000020000000054100000000005510100000000121000000000000003000000000000300000000d410100000000000030000000000002000000000e10100000000061020000000015100000000000a102000000010010000000000061000000000000000000000008410100000000d41000000000000000000000000a101000000010010000000000c1100000000010010000000000d410200000000d410000000000c110000000000d41000000000000002
  | 8, 21 => 0x1210100000000000020000000000001000000000e1020000000000002000000000e100000000010510000000000121000000000055101000000000e1000000000000001000000004110200000001051000000000000001000000000000300000000000030000000085100000000000a100000000010810100000000000030000000114102000000011510000000000061020000000100100000000000610000000000000020000000104101000000000a1000000000084101000000001610000000000000010000000000005
  | 8, 22 => 0x20000000000003000000000a10000000000d4100000000000000300000000000010000000000002000000000e1010000000000002000000000e10000000000000000000000080100000000000a10000000000d4100000000000000300000000d410000000000000020000000002100000000000000200000000121000000000095100000000000000000000000c5100000000000000200000000000010000000000002000000000210000000000d410000000000121000000000101102000000000e1000000000015100
  | 8, 23 => 0x1081000000000015100000000000000200000000000030000000084101000000000000200000000d41000000000000002000000000a10200000001081000000000006101000000001210100000000161000000000000002000000000000200000000000030000000000003000000005510100000000121000000000100100
  | 9, 0 => 0x20000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000100000000000020000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000002000000000000000000000000020000000000001000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 154 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 154 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_736 : ∀ i, 736 ≤ i → i < 744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 736 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 744 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736))))))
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
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1650 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1648 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1650 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)))))) (range_split (range_split (range_split (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))))) (range_split (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split z7_1504 (range_split z7_1520 z7_1536))) (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648)))))))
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
private theorem z8_624 : ∀ i, 624 ≤ i → i < 638 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 624 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 638 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282365730949257901888957602299117568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105145__k11_aux

theorem PEqualNP.Outside.V_meta_105145__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730949257901888957602299117568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365730949257901888957602299117568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105145__k11_aux.upper, PEqualNP.Outside.V_meta_105145__k11_aux.lower⟩
