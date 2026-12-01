import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105065__k11_aux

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
def goal_110 : Nat := 0xffccffccff00ff00f000f00000000000ffccffccff00ff00f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffccccffff88888888000000000000ffffccccffff88888888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccffff0000f0f0000000000000ffffccccffff0000f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffccffccff88ff88f000f00000000000ffccffccff88ff88f000f00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffccccffff8888f8f8000000000000ffffccccffff8888f8f8000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffffff888888000000000000ffffffccffffff888888000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffffff00f0f0f00000000000ffffffccffffff00f0f0f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccffffff88f8f8f00000000000ffffffccffffff88f8f8f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (64, 72), (66, 74), (66, 98), (68, 76), (70, 78), (70, 102), (96, 98), (96, 104), (100, 102), (100, 108)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 34, 36, 38, 38, 40, 40, 42, 42, 64, 66, 66, 68, 70, 70, 96, 96, 100, 100]
def r2sG : List Nat := [72, 74, 44, 76, 46, 78, 98, 44, 46, 102, 44, 104, 46, 106, 72, 74, 98, 76, 78, 102, 98, 104, 102, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77026587454536, 41842752243756, 77129260484706]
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
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_115
def pairsG : List (Nat × Nat) := [(3, 67), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (34, 98), (35, 51), (35, 99), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (64, 80), (65, 67), (65, 81), (66, 67), (66, 82), (66, 98), (96, 98), (96, 112), (97, 99), (97, 113)]
def r1sG : List Nat := [3, 16, 17, 18, 19, 19, 34, 35, 35, 48, 49, 49, 50, 50, 64, 65, 65, 66, 66, 66, 96, 96, 97, 97]
def r2sG : List Nat := [67, 80, 81, 82, 51, 83, 98, 51, 99, 112, 51, 113, 51, 114, 80, 67, 81, 67, 82, 98, 98, 112, 99, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [106734822835024]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003e3e0e31f9c18db5ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fd0a57ebe5eb5f9c39db5ffeb6f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

def isoMv_118 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 66, 67)] (by decide +kernel) (by decide +kernel) low_110

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 67), (7, 71), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (34, 98), (35, 51), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (50, 51), (50, 54), (50, 114), (64, 80), (65, 67), (65, 81), (66, 67), (66, 82), (66, 98), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (70, 102), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 117)]
def r1sG : List Nat := [3, 7, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 34, 35, 35, 36, 37, 38, 38, 39, 39, 48, 48, 49, 49, 49, 50, 50, 50, 64, 65, 65, 66, 66, 66, 68, 69, 69, 70, 70, 70, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [67, 71, 80, 81, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 98, 51, 99, 52, 53, 54, 102, 55, 103, 52, 112, 51, 53, 113, 51, 54, 114, 80, 67, 81, 67, 82, 98, 84, 71, 85, 71, 86, 102, 98, 112, 99, 113, 102, 116, 103, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [55144263929907, 111150284099651, 77133707949154, 77065440420419, 54045272395827, 106734891250768, 111150639501364, 42980918842420, 55410198532194]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 85
  | 7 => 36
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2541ee7a
  | 5, 0 => 0xebb376ddd183432a925919908bd0eea15518ac7a524780ce
  | 6, 0 => 0xcbef90f1cb219187cabab761c9410d48c722e95dc6ff8b21c1245bdec077cac1bed76bf8b91d70d1b0f551a8ac8561aca5a28c60a4fc1e0e9e8b45489b456af09b19da8394540e1f88454de285c3903d818005377f844d417eb636dd79e044d47993b5806fafaeeb6f50da296bfe2a8468a04e1867c37bdf67ad14a566920f0a64980b296485197a646755625fce0b355abe33c854e35e65507a9e874edae85f4cd1fa774c026c324bd1b66b49d7b28a41af93613c934b9c38124351361938e72ce6a1692919f46a26fae95e25a9f8f61d7f123814344ad1135bf421123a46f0115071e20d79006a097f52130861fe9d073f4e3b056d267901d9d3ae01739f52
  | 6, 1 => 0xfcb86c3df9a4a7f9f7d5cc85f78b0c29f65dfc8df4caeefbf17c88d0eda32f29ed727962eb787581e422cd46e18f2df9df952a18d52f0985d3ddc970d3ad13a9d2e2d68ad20785f6d1b30fc8d103df31ced92589
  | 7, 0 => 0xfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970c5580fd0ae8b23179c3a8c3992f883ab8a70078a87baa2dc8381e5777fb5030879675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d166920f0a64980b2963548af55fbc4a4a5b2202474c026c3243da4d09292c55cc1465009814543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800880088008800880088ff00ff0000000000ff00ff00000000f8008800f8008800f8008800f80088cc00cc00cc00cc00cc00cc00cc00ccff000000ff000000ff000000ff0000f800f80088008800f800f800880088cc00cc0000000000cc00cc00000000ff00ff00ff00ff0000000000000000
  | 0, 1 => 0x550055005500550055005500550055ff00ff00f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aacc00cc008800880088008800880088ff00cc00ff00cc0000000000000000f000f00000000000f000f000000000ff00cc0000000000ff00cc00000000f000f000f000f000f000f000f000f0
  | 0, 2 => 0xfc00fc0000000000fc00fc00000000ff00ff00ff00ff00f000f000f000f0ff00ff00ff00ff00ff000000ff0000ff000000ff000000000000000000000000ff000000ff000000ff000000ff00000000ff00ff0000000000ff00ffff00ff0000000000f000f000000000fc00fc00fc00fc00f000f000f000f0
  | 0, 3 => 0xf0000000f0000000f0000000f000000000000000000000f000f000f000fff00ff00ff00ff00f0000000f00000f0000000f0000000f0000000f00000330033003300330033003300330033ff00ff00ff000000ff00ff000000000000000000000000ff00ff00ff00ff0000000000000000f000f000f000f0
  | 0, 4 => 0xff00aa00ff00aa00aa00aa00aa00aa0f000f00000000000f000f00000000cc00cc00cc00cc0000000000000000ff00ff00cc00cc00ff00ff00cc00ccff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc0000ff00ff00aa00aa00aa00aa00aa00aa440044004400440044004400440044
  | 0, 5 => 0xcc00cc0088008800cc00cc00880088ff00ff00ff00ff00ff00ff00000000ff00ff000000000000000000000000ff00000000000000ff000000000000f000f000ff00ff00f000f000ff00ffbb00bb00bb00bb00bb00bb00bb00bbcc00cc00cc00cc00cc000000cc00000f000f000f000f000f000f000f000f
  | 0, 6 => 0xf000ff00f000ff00f000ff00f000ffcc00cc00cc00cc0088008800880088cc00cc00cc00cc00cc00cc00000000ff00cc00ff00cc00cc00cc00cc00ccff00ff0000000000ff000000000000ff000000ff000000ff000000000000ff00ff00ff00ff00f000f000000000ff00f000ff00f000f000f000f000f0
  | 0, 7 => 0xff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00aa00aa00aa00aaee00ee00ee00ee00ee00ee00ee00eeff00ff00f000f000ff00ff00f000f0ff00ff00aa00aa00ff00ff00aa00aaff000000ff000000f0000000f00000ff00ff00ff00ff00cc00cc00cc00ccff00ff00ff000000ff00ff00ff0000
  | 0, 8 => 0xfa00fa00fa00fa00fa00fa00fa00faff00aa00ff00aa00ff00aa00ff00aafc00fc00fc00fc00fc00fc00fc00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x30310300286060820050c0c40716a0c5010e014483101c028606142005
  | 6, 0, 0 => 0x1819d083403000c0ce0d3601801a062020d00c00c86066020d6000cb88083403000c0cb040e0180062a2020d28c00308081c9806000c5041a4803000c0c4010e018006064420d00c00303101068b60018190083403000c0c5041e018003141008d00c003031c106806
  | 6, 0, 1 => 0x184041a4c03000c0c407009580062c1069300c01203100468060064188083493000c8c4221a018006062022100c00c86062020f60018188088003000c0c40d36018006065869b00c003081a6c98060018e041a4c03000c0c20d3e018006062820700c003030834f006
  | 6, 0, 2 => 0xb818808356b000c0c40454018006141069300c001841aa09006006430310103b0606b0b041a01c003561069200c00303083d40060018188546c03000c0c50d36018006062148d00c00c8606106a86000c4041e4803000c0c4044e01800606106a600c003032c106806
  | 6, 0, 3 => 0x181881ad80300120c4041a018003381069200c0030310d468060018188683403000c0c40f36018003662020d00c0033210106806001819c083c030032181881a6d80190c0ce041ac00303081d400600181b1083403000c0d8041a018006062178d00c00188081c9006
  | 6, 0, 4 => 0x19183101c03000c0ce040e018003101069200c0019608349006002020d264803000c0c69b50018006065820f00c00308083c9806001818872352b003218188083580190c0cb041ac001881a6c900600e16080834030032184041a4d800606dc20d00c0033708349806
  | 6, 0, 5 => 0x3041aa0980600181880e6c03000c0d5841a0180190c0c5041ac0030374106806
  | 7, 0, 0 => 0xc0c43d08340386460c4041a01c303101069300e00303101068060018196083403000c2020d26019c06062020d00e18188721068070c54188083403800c0c40d36018006067020d00cf0303101068070018188081c033b0c0c4041a01c30310106805ae9030310106807
  | 7, 0, 1 => 0xc4041a4803000c0c4041e018303802020d00e1818808340257006430310106b067e0c4041a01cc86062020d00e1818808f868070c0c4041a4803800c0c5041a0183032c2020d00e18188080468070c0d6080834038606202221a01d706062020d00e181880834d807
  | 7, 0, 2 => 0x181841aa00306062020d0051c303842020d00e1a08310106807
  | 8, 0, 0 => 0x30310106806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc36063ff000ffff80000000000c37fe300e38e0f3f87300000ff007ffcf000000ff606300000e0f38000fffff00000000
  | 0, 1 => 0x33e79e3349994fffc000fc7f82cc1861ccb666b0000000c3606300e3800000000f000000fc000000000fff38000f0fc000fc7f82
  | 0, 2 => 0xf0000e0ff8000fffff00fc7f82fffffff007ffc0000000000000fffff00ff800300fff00007fffff00000fc0000f0ff800fc7f82
  | 0, 3 => 0xff00007c00000ff03807dfffff00007f800000000007f80ff1c71f0c078cff000ffff800000000ffffffff0000000fc7f82
  | 0, 4 => 0xcc1861ccb666b0f000ff03800000e3800000000ffe38fffff87300e38fff3ffff00000e0007870ff1861ccb666b00e38e0309810
  | 0, 5 => 0xe0f3e063fffffffff8000ff0000000000000000ff000000f0fff00fc7fffff1c71fcf67ef00e38e00078700f03fff03807d
  | 0, 6 => 0xfffff00ffff8300e3800c3606300e38e0f3800000e38e0f3f873ff000ff00000000000ff000000fffff00fc0000f0fc000fc7f82
  | 0, 7 => 0xf0fc0fffc7ffefffff1ccb666bccfbefcfbfe7bfffc0ffffff82ff186ffffe66b0000000007f80fffffe0f3f873ff000fffffffc
  | 0, 8 => 0xfcfc61cff7febcc186ffcb7ffff0ff8e0fffff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4428a24c36063ff820ffffaaa0e47ca6ddf7fe355ebae4f3f873aa555ff5d7ffcf4a8a6dff6ae355820e4f3a820fffff92a2d55f
  | 0, 1 => 0x33c71c3349994fffe0dbfeff82cc38e3ccb666b55aaaa4e3e063fffff92a2d55ff080049fc2a80ff820ffffaaa0f0fc049fc7f82
  | 0, 2 => 0xf5820edffaaa0fffffdbfeffdffffffffffffffaa5559200555c55aaa00a28003007df0000555fff820dbfeaa80f5ffac9feffd3
  | 0, 3 => 0xa015b601007c0000024010020fffffdbfeffdfa0540495c7f80aa1451b0c078cffd75fffffffc000006d5d2aa000000495c2a80
  | 0, 4 => 0xee7dfbecb777f0f020b603802055eba80a2d053ffebafffffaf3fffffffffffff00410e4517870ffbaebeebe66b11c30c0309810
  | 0, 5 => 0x55aaae4f3e863fffffffffffffff82092a28000aa000ff5d2aa0f0fdf49fc7fdfee3cf3fcf67ef55ebae4f3f8730f03fb603807d
  | 0, 6 => 0xf5fea49feff8355ebaa4e3f07355ebae4f3f873ffffff6f3fd7fff820ffffaaa0aa555ff5d7ffcfffffdbfeffdffafd5dbfc7fde
  | 0, 7 => 0xfafd5fffd7ffefffffbeebf77fddfbefcfbfe7bfffe0ffffffa2ffbaeffffeeebaa555db5c7fdcffffff6f3fd7fffd75fffffffc
  | 0, 8 => 0xfcfce7dff7febee7dfffdf7ffff5ffaedfffff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 67 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 67 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 67 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 67 then wireAt i else 0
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
  | 6 => 38
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5fc433193fa3cc45cf610c9ebf3c517bbedbd8510ec4a942ee31f2659e1d11418e1bfe3c0dd49ed18d1f4249dc88860fec3c3a895b88ef457b73a2bf3b726badda7844403a26530749d85a9549854dde99076bd548a70078a7cddf38b7af90c4c79d7db957763797b66c2c4d14582e7c343da4d093b0fcc942be1f46e23558415178a9df5164fe456146500981001225c07820470
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e6ab989b5c85e85c637ec2570e6502e0db200bb9b715eddc02
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x49b5f3cb
  | 6, 1 => 0x32
  | 7, 0 => 0x37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 85 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 85 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 36 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 67), (8, 72), (9, 73), (10, 74), (11, 75), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (24, 88), (25, 89), (26, 90), (27, 59), (27, 91), (34, 98), (35, 51), (35, 99), (40, 104), (41, 105), (42, 106), (43, 59), (43, 107), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (64, 72), (64, 80), (65, 67), (65, 73), (65, 81), (66, 67), (66, 74), (66, 82), (66, 98), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [3, 8, 9, 10, 11, 16, 17, 18, 19, 19, 24, 25, 26, 27, 27, 34, 35, 35, 40, 41, 42, 43, 43, 48, 49, 49, 50, 50, 56, 57, 57, 58, 58, 64, 64, 65, 65, 65, 66, 66, 66, 66, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [67, 72, 73, 74, 75, 80, 81, 82, 51, 83, 88, 89, 90, 59, 91, 98, 51, 99, 104, 105, 106, 59, 107, 112, 51, 113, 51, 114, 120, 59, 121, 59, 122, 72, 80, 67, 73, 81, 67, 74, 82, 98, 98, 104, 112, 99, 105, 113]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [72684707996227, 106734822835024, 106838271150178, 55058299503411, 106838271152195, 47396077850675, 106837633618018, 106902326559568, 62858478178355, 106769316792401, 106769417457731]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 5
  | 5 => 30
  | 6 => 83
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8f2f4d146924637a5b8ed7f5386c474f11c72b0b
  | 5, 0 => 0xd8cb6a2ec8693b3ac69f1842b5bcfcd9b214e6a3a978fc12a65c7e209ce7f6779b72afcc9b17602090f486ab90233f6a7eac53a97c99d87f7b55bba27340c33d73057b96624f156c5824fec75763c155471ade093eabe44634ae18e330a0d26e1b0fafb51939ce1114278a9d12c652020fb4de720f3708c4
  | 6, 0 => 0xb1f9aa30ae29c769ac2eb2d4ab968d31ab0d4977a4247e88a28cf180a22e638ca198c1ce9e900be8968965f69662dc61927b31d38c6510fe87f63b4c85343f6083a6438a8217c16e7ea2a6287de1286578a339c57373bd036f06bc746cafc9f96be599d1636f88f55ddb1655569c0c2d509199534819b5bd435caf9d427f0cbd3abcca7a384e4b0237abcd0535c4b8893598b8a03553e425348f4f1333e042152e0ebae82c3c2ef52b1ac76a279bff6e25f99cd321b5bff22046bcea202033551ff75add1bdd5a8a1af4975a1a67279418b9e7a615e7169a12817d8710695c310bdf69080b30a18d0aea78f00a6c3d74072cb82606381e0503306a8e012ff42d
  | 6, 1 => 0xfe13763bf49eee92f40360d2e2e9ba36dedcc2c7de82192ddd4895a6d717d1f4d0d834fdcd1a0691ccdeb539c8693b3ac2e0e9d6bad819c4b82792ccb71ac66cb5a7f833b50b14dab486ad7c
  | 7, 0 => 0xe388f41bda6193ead717d1f4ce6c705ecd1a0691c8bc1351a4247e88a097e20390717f2f8048d7967d4e94aa60d528e85f6186d85ae762a9569c0c2d41e4e9c0418bafcc3f074be33ec86bce3a0d165439f6e6713553e42534901c96344d270623b408a92020335511d9147d0d8d18330d6fd83d05e26ce301e41728
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f000f0f0f000f0f00000f0f0000c0c0c0c000000000c0c0c0c000000008080808080808080808080808080808f0f0f0f000000000f0f0f0f00000000f0f0f000f0f0f000f0f0f000f0f0f00c0c0c0c0c0c0c0c0c0c000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf080f080f080f080f080f080f080f08c0c0c0c0c0c0c0c0c0c00000c0c0000f0f0f000f0f0f000000000000000000f0f00000f0f00000f0f00000f0f0000f080f080f080f080808080808080808f0f0f0c0f0f0f000f0f0f0c0f0f0f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cc0c0000000000000c0c000000000000
  | 0, 2 => 0xf0c0f0c0f000f000c0c0c0c000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fa0a00000a0a00000a0a00000a0a00007070707070707070707070707070707f000f000f000f000f000f000f000f00e0e0e0e000000000e0e0e0e00000000f0f0000000000000f0f000000000000
  | 0, 3 => 0x3030303030303030303030303030303f0c0f0c0f000f000f0c0f0c0f000f00000000f0000000f00000f0f00000f0ff0f0f080f0f0f080f0f0f080f0f0f08a0a0a0a0a0a0a0a0a0a00000a0a0000c0c0c0c080808080c0c0c0c00000000c0c0c0c080808080c0c0c0c08080808a0a0a0a000000000a0a0a0a00000000
  | 0, 4 => 0xc0c0c0c0c0c0c0c0000000000000000f0f0c0c000000000f0f0c0c0000000000000000f0f0f0f000000000f0f0f0ff0f0f0f0f0f0f0f0f0f00000f0f0000a080a080a080a080a080a080a080a0800f000f000f000f000f000f000f000ff000f000f000f000000000000000000f0f0f0f0f0f0f0f0f0f000000000000
  | 0, 5 => 0x4040404040404040404040404040404f000f000f000f000f0f0f0f0f0f0f0ff0f0f0f0f0f00000f0f0f0f0f0f0000f0c0f000f0c0f000f0c0f000f0c0f00a0a0a0a080808080a0a0a0a08080808f0f00000f0f00000a0a00000a0a0000000000f0000000f0000000f0000000f30303030f0f0f0f030303030f0f0f0f
  | 0, 6 => 0xf0000000f0000000f0000000f00f0f0f0f030303030f0f0f0f03030303c0c00000c0c00000c0c00000c0c0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f000000000a0a0a0a00000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 0, 7 => 0xc0c0c0c0c0c0c0c0c0c0c0c00000000f0f00000f0f00000c0c00000c0c0000f0c0f0c000000000f0c0f0c00000000f0f0f0f000000000c0c0c0c00000000f0f0f000f0f0f000f000f000f000f00f0a0f000f0a0f000f0a0f000f0a0f005050505050505050505050505050505f0f0f0f0a0a0a0a0f0f0f0f00000000
  | 0, 8 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00f000f000f000f0000000000000000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f000000000000000000000000
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f0f0f000f000f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x83808d4003030b00828488020140070c14020406080805
  | 5, 0, 0 => 0x8706090a0180040624d805003091a0201400c2464c005080c6060a01800c125c08050058207120540161848305500483052a0141890c04a00600309062601400c24442805001c48602014210120400d600307860a01400406380805
  | 5, 0, 1 => 0x986120a01400c24182805001c4814a014004482408d500309064601400c0c15100500303050085400318182805080d0090201820312200806001061e0a0140040e04f8051878488020180041204e805
  | 6, 0, 0 => 0xb48121204030008316090201800418484ab00c00b0c24243016001090902a80300184809f4a01800418240801ac009090c04a80618409090c04038008304815201800c24240a800c006120c040276001060f1214030008309093601800c242430500c0020c027d1006
  | 6, 0, 1 => 0x3090902c80300081c6090201800c120512500c0020348240806001019012040300080c6090201800c120528042c1018c1218080708309091004038062309060201800318240a500c106102424280700c06121260030008309095e01802e083048100c0020c2404f806
  | 6, 0, 2 => 0x106120c14030018243010085800418e848100c0020c24640806000c6090c04030018484b94a018038184848100c0020c3c24080600104812adc030018483013e018036184809f00c006121205280600101896a0403000830934029d801608484812ac0063324180806
  | 6, 0, 3 => 0x106127e04030008240a22a0180042425f0100c00b040630481600104812a010b0018484860201800c7a4848100c0020c243808060010189025403006c309090201802e2c1060902c00b04184809f6003090978040300084809f2a01800418ec48100c006090c051006
  | 6, 0, 4 => 0x1086120c04030008309450201800418484c400c0022424240c36005820c24240b00001038902014004242409500c00b0c24240a5600006120c14028024240954a0180048449a8100c00b0418240a2601046121206030018484854a018016083048142c0130c24240806
  | 6, 0, 5 => 0x83009f00858004063009f00c0020c12040466
  | 7, 0, 0 => 0x106090288033008309090201c20c24d048100e0020c12040216083090902021b8418cc9090201c004063048100c106121204a8072c10612120403b108309090201c004184809f00c1061212052807080c6121204038419209090201c20c8e4848100e1061212040277
  | 7, 0, 1 => 0x418484b50201c242184848100e00b041848481608309090260038008484812a018224184848100e006121218080608309099404038492309090201c20c242409400e106121204040700106121204030418484860201c20c242409f00e0061212052806
  | 8, 0, 0 => 0x20c24240806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ff807fe000018c738000000000636311fc01ffff80000001fffc7ffe03c18c000000e038636b6b55fffe00000000
  | 0, 1 => 0x1f07f7f1f03c18c0073800000000000000001ff807fe00000006363110001fffffffe03c18c73f39900018c000000
  | 0, 2 => 0x18c7380000001fffffffffffe007f801f000063006b40ffffff9c9cee0001f07c7c1ee001ef7b80000001ff800000
  | 0, 3 => 0xfc3e738c0c660001fc7ffc1efffe007f801f0001ffff7fffe03863006b4000018c73800000018c73e311e000636b0000
  | 0, 4 => 0x3c0000000000001fff3800003fe00007fffffffff807fe00000606b6b15fffe0f8383e1000000000000ffffff800000
  | 0, 5 => 0x3c18c1090880001fffffffffc01ffffffe00001fc7c7f9ee000636b6311000063006b40fffe00038001fffe738c7fff
  | 0, 6 => 0x7c001efc3fffff8c6600018c007380ffff8c73f39903c1fc7fff9ffc00636b0000ffc1fffff399fc39ffffeb55
  | 0, 7 => 0x3c18c73800000018c0073800001fc7f8000fc018c7380000001f07c7c1e0001f37c7f5e1fc79c9494aafc39ffff8000
  | 0, 8 => 0xe039f37f7f5ffffe0000000003c18c73f399e038636b6b5500000000000003c1fff3fff9ffffffff8000fc0000000000
  | 0, 9 => 0xfffe636b6b55e039ffeb7ff5fffff07c7c1e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd9b7fffd7ffe2601ad73a1002048a5636311fe01ffffa100d9b7fffd7ffe27c9ad73f399e078e76b6b55ffff5adedeff
  | 0, 1 => 0x68dbf57f7f1f27c9ad73f399d9b75adc5efe9125ffa17fe068dbf57f7f1fffb7fffffffe27c9ad73f3990001ad212100
  | 0, 2 => 0x6e93fd7ffd1e0000a52121006eda005e801f8020e7216b40dfb75a9c9cee4893f07c7c1ee601ef7ba1009001ffa12100
  | 0, 3 => 0xd836528c0c666e93fd7ffd1e264800028001f9ffffff7fffe078e76b6b552649ad73e3112649ad73e311e000e76b2100
  | 0, 4 => 0x27c90852d299b601fff3a10001fe00005effffffffffffff6058e56b6b15b76c0f8383e14893505c5c1effffffffffff
  | 0, 5 => 0x781081090884893f57d7d1eff25ffffffe04993fd7d7f9ee048e76b63119125ffa17fe0264800028001d9fe528c5eff
  | 0, 6 => 0x4892005c001efe37ffffad660101ad217380ffffffffffff6fdbfd7fff9ffe01ffffa100ffc9fffff399fe79ffffeb55
  | 0, 7 => 0x27c9ad73f3999125ffa17fe06e01fd7fa100fe01ffffa100d9b7fafc7efec8b3f77d7f5e1f87189494aafe79ffffeb55
  | 0, 8 => 0xe8fbf77f7f5fb76c0a8282e1b7edfff3fff9f17dffeb7ff591255a805ee0b7edfff3fff9fffffffffffffe015ade8000
  | 0, 9 => 0xfffffffffffff17dffeb7ff5fffffafefeff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 75 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 75 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 75 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 75 then wireAt i else 0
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
  | 5 => 1
  | 6 => 16
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd0d834fd
  | 6, 0 => 0xffa0bc28cd32cbf3c4e710989edcd3238e2dc6118704abf16dc9294062b20a1860d528e84d73d59541e4e9c03ec86bce3c110095263001381f4c9cc91395782e
  | 7, 0 => 0x9c90aff131d42deb2748436a1a1e1dce17019fdc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 83 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 83 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 36, 44)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 67), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 51), (35, 99), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 59), (43, 107), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (50, 51), (50, 54), (50, 114), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (58, 59), (58, 62), (58, 122), (64, 72), (64, 80), (65, 67), (65, 73), (65, 81), (66, 67), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (70, 86), (70, 102), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [3, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 56, 56, 57, 57, 57, 58, 58, 58, 64, 64, 65, 65, 65, 66, 66, 66, 66, 68, 68, 69, 69, 69, 70, 70, 70, 70, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [67, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 51, 99, 44, 52, 45, 53, 46, 54, 102, 47, 55, 103, 44, 104, 45, 105, 46, 106, 47, 59, 107, 52, 112, 51, 53, 113, 51, 54, 114, 60, 120, 59, 61, 121, 59, 62, 122, 72, 80, 67, 73, 81, 67, 74, 82, 98, 76, 84, 71, 77, 85, 71, 78, 86, 102, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [75931387571272, 63905999242035, 42031274732852, 111184643838019, 41911471983660, 106898100006472, 77099934376519, 111300607955042, 111184477105224, 62841365418035, 77133842164838, 77134294114883, 111484990604104, 75991513719368, 43015278317620]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 7
  | 6 => 95
  | 7 => 571
  | 8 => 406
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xca39f9beaad98e3e967f7c8589280a42746a0c636bead9362cf45273
  | 6, 0 => 0xb8498768b7581828b3357debb2fbe96eb1c02771afd1ac64ae7782f7ae6a42a8ac38a0b2ab7fb110ab619034a3ca4d559f93aae9954cc2f68f69427f8d0ca76f8cdb9e198c80ca178b72df2381e0d4c4814137727aa5eb03789afcba70a7d5e76a658b6f69c0f394634b91c961fc952461a7f48b5e0cd01e5d216920594311d4568c11c854c8841c547bdc1a51f681f04ebe5d564a00797b46e18f2a4498516a440f29c643d0aace4331cb7d400b2ce53b23b9a13701c3712e63183629c67162277942a124e5d51b24a72f9a234495ed22ce98c71cb978b01997c7b2165fa3a01635d0fb1397b5710ed4665c0e24adbf0d26d29b0a6605e20863b3ff01090629
  | 6, 1 => 0xfe0824b9fd67b42cfc7e140cf60bf429f22af6a8ef12bf16eb3d5a0ae91ee014e8b481e6e792e30ce4c75281e4b1e521e45a75e5df4548b4d7151d3dd14f9288cfc38aebcc161607cb7750dacabad823c8b5fe6cc869808dc405e489c2cec4fac1114cecc067cfb8c001035dbf118c15bdee188fbb94bef9b9387564
  | 7, 0 => 0x1cadccc41c9b82401c71e4881c1b4f211be5404a1bb123a61abab8251a034a5018c4ed08182d10ee17bf34b4179f56e0175808f0174963751733f61516d9da46168de15f150e0c8d14415da413ecef1313b0aa6913a9910b1385109f137d159a1320877212d756ab12c1f58f12b5d2ba1264e6ce1234443f121b1c3311ed677b11ea91c511b19f26115f040c113ef7131116a9fd109ecf340facef040f8dc2d60e3a65150dfa83430c7697f70bc518560b9faaee0b37ca880af567840a43a2c80988679109761ccc095cedef09380fd4091fd95e09085715078f1ee8069ee05905d95f520451a13e039d8bc802dd7276024686fe012a1b3800bd3370003b2ab0
  | 7, 1 => 0x3da1925e3d3266ce3d1c2b093d0073ef3c94d2bd3b989cbb3b4aeb913af7f12a3a6dfa2b39c157c7399419c33862d51738087fa737fee34e366f70bd3652973f35d2f73e3561c05434169700325712c731d1db6931b0e48b318aa15330d69b6b308d71052f3ec9ee2f3605002ed162632ea2529b2e7661542df7d7e62d6bd8602ba28dab2b6f5f9a2b6264c42abb74782a994cca29984ed2295b615628f20b2728c575b728a985ec2879c9202795100726c4124826bde4b6267a268c2604191425fb628a25a38dd32514b8ac24ee0a3e24b2ba8123d66c0123becfb823bd4c1022324d6c20ae5540209dc4901fd22f9c1f951b0b1e509fbc1e066d8b1cd19f96
  | 7, 2 => 0x580c7d5757d9bb07577cac4656cf2e8f56be6d8f569133995675fb8a566cd1dc55ef7daf55e266ec54f180ab54adaf95549842355455a115530a146a51c743a151b27c0b51477d6051326014512b010a50ec22da50dcddce508cb8124ff417044fdbf01e4dd8066a4d5727714d2bcbe84cafc42b4c8d340f4b55af064b4f885c4b4d97c54a3fadf24a323b8049fd1e3348eba98648a6ca1648471d1647ee4a90474ad452471f5ab046fa7c9545f9c48845553f884546a41044d4169444acb68144614d1a44376a15442f4407441d79e9436d60a64286ca78426a40324234e40241e1cfe040d937ca4062af3140383abf3f61959f3f6084283e5784fc3e466f02
  | 7, 3 => 0x76f2570576a18abe761b003273803e2a73242d1571bb686171b92228717e858270ba53237063380a6fd435046f94482a6f8b23cd6ed9b0ba6eaa77906e93a4626e0351376d9b5d6c6d6ce8176cf2899a6c895a616c64bf5c6c30ddd46b93c19d6b68de716af397156abb534b6a9942516a81a8496937a9b768d7f7bc66b477e866028f3c64c9de6564be03cd63f7f80763e67dd563686534630f39996107235260ebb02f60b4ef9f60156c6f5ff4ba2d5ddcb2805d949c5d5d0fdc235c6f06355bc1c96e5b956cea5b4b4ee95b2f385c5b2597be5a940c575a3f1ea55a25d20559df87b459ddbbe259c2aa37594daf655915e22058ce122c58a4eb68587d24e6
  | 7, 4 => 0x91d10b01918b686a9113a2ba90dbaed09066cae38fdda2ae8f9a66c78f7be49c8e6680e88e3c77c48d32f1478d01ff228d003f0a8c6299ca8c3720288c1c911a8b1613538b1477518aaa19238a5f1d9e8a45159489e0e4fd897912928978ff7f887a3a6287f8a5468750cffc861c2e0f860989d785966c7e857a69d7851d46a4847892e48469c0f984601dc6842ce84782c1fb18826f234282649a2081e0d4c481425c1e810d294c80b06233804e4356803e2e717f6643967f20a91b7d3d40027d16a8c67d0d2faf7c45f0547c0960437b694c667b63ff1f7b3f20127b205a2c7b10c1fe7aa8ef9379f6d08478bfda43788f0fd9788ca928783066ec7759e183
  | 7, 5 => 0xb25f9167b2507e3cb0e93b56b0c05a58b0040d53af95d99eaf78afc3aed6b252ae999dc1ae42d19aadb33eccad9779afacb2ec70ac65e7a8ac5bd2c7ac5b9d1faaea9c93aac1d3c5aa9420a4aa4bc722aa2adcf2a6a2b598a6076445a5eb437ea5dbeaa3a5b70c88a5b4ef13a50c7fa5a4baddcea4917b8da4878db6a3ca4d55a385af78a31ddd0da2ac61d5a257c8cfa1d88848a11bae679fabd1cf9f73db939f2e7a269ef5815a9ebda5b29e1e2fe69d94ea5e9cd489b09cc9803f9b50bca19b0f7f179a9a9c9d9a552cae99f0740999d39a8b98f1a51d9845fb4398018b6697258909971b8fdd96bb7341965f42d893fd4e34932af3019248a4349204f332
  | 7, 6 => 0xcc57ed5fcbcd89eecbbc089fcb987c6bcb214f4fcaef98cfcad6874bca4f3315ca3f3f93c9f1bfadc89a8419c8445d73c8078255c715877cc6db6c58c6bcdc0bc61e73d1c579d2b2c57107dbc4eac06cc4c43004c4a68e92c3246cf4c219e298c1dcdf04c15db5ccc120a13bc0e71469c0c99b53c0ad224fc07bc497bfa908e1bf76e934bf6b2baebeb14a20bda6d551bd482c64bd3a3532bd3559e1bd28b057bc512c50bbe8989fbb8d5eefbb64e91dbb0ba955bae43d59b9509c4ab9000e94b8e2c6edb8e23f5db8b6c5bbb89a4bd5b83bf28db7f2f586b7ae08a2b739b4d9b61d94e1b532e75fb4ac0da2b463f77fb35e8c40b2de4f3db2b322e4b288bb04
  | 7, 7 => 0xe8555ecde7ed8c62e7e12112e79ea438e7216365e6d22a40e62ddff3e604c103e5fdd998e5d3c32de5c5779be3d9d697e3adb03fe20e9720e1a61f3ee12bb335e0ec539ce093699be08e32fbe03b31cce0316550e02ea024e01c9ac7df9af509de50faa1de096a95dd23b78ddd1950dedc40dd8fdc198727dbef145fdb2135bedb028047dac56bb6da208f12d8b3a6c1d82da074d8020741d7b2e0cad796074cd74b9fccd73c26e0d7377236d6ecf6dfd6e6c563d52267b9d4ff88ced4a27a0dd44b26c6d411b917d3154b76d2c617f7d202a09cd1e0bd08d1e01d20d131eed1d0faed4ed0298d22cfd213a5ce02ab95cd2dcdf1cd12eb77cccb1e18cc88d239
  | 7, 8 => 0xffd5c65fffba6adbff20228dff17005dfea3eab2fe8fa683fe7a9e70fe4f24cefe204b9ffd2de56dfce2295cfc792c06fc6db308fc67ec09fc5978d2fc3f7a1bfb9fd784fb694212faba4ebdfaa06856fa3c768df9df5379f97bbcf7f8d869e2f87651b8f8718d19f7ae3510f78595cbf7497687f72cb833f6be1b59f66daf89f60b4519f5aa601df4959a9af494a606f38df48bf37052d0f2fc3cbbf2cf0fadf25253aef0b3f493efb97255ef2a6966ede020eaecfa02cbec991f13ec1e805eebf8487beb75ab8deb7388ebeb6bfed6eb477ce2ead19e9beab87239ea1e3f88e9d2a346e9c7d1f7e98a8d23
  | 8, 0 => 0x20e76f152073dbac201c7a391f6c42e51eb50f501e1533201cf51ab41cca14431cad04911c4f9d401b7a5e6c1b0398801afe2ed519adf71318f69717179e925316bebe4f1526407d1519c45213e03d4013b9b29913b0aa69139e092c1398ef50137a925a13741cbf12afea6011f56dd81134d98b10cf47f70fd78a7a0fc3b1df0f6354fd0f3fa5900e24f7b50df015170dcb36fc0dadfa5a0d3268a60c773f860bfe0a830b0609310ab35a530a6e173a0a39349c0a332f5109b19a35089092cb083761580822003c07c4f17b074f616d0706b2c406561d7e0637c2e4042818310335e21d02c61e3b02aad2c5029f3d030286ed47020738450125230301203cb5
  | 8, 1 => 0x467d24f3465f838144a1f91243193243431145a4423aaae841f8ce1441a5e6104129e34b41270551404bf1993e70b6583d4653de3caadeff3c7f655d3c5a87423bef7fd43b5e58883ab903833a6fbaaa3a292a3239c157c7399a377a394fb8b438ce8fc036ba1cb136b8da2f36650291351f28e73517af45340a2dc333fa8a6f3380ffa730f8a76830ef0df92f2a78582ecb0af82e8161812e4d59812de250752dc2dfc42d85324f2d5eedfb2c54b4db2b61d0852b1fd4852adb030f2a709c152a4383fa2a23fcd82a134ad929cf964b28d33cda27fb74ab27b71d74277001772603f20d254a64ef24792cd823d66c012337f35b224ab559213adaef21029858
  | 8, 2 => 0x6def1a866db13d6a6d9071996c5d9de16c3fb0cc6c3d4dd16c2af9786be756ea6a49ed7c6990f250688437c26633c4bb64f452d764bf7039632cf898630cd1b062fb681962e4a82461ea5a3f61c4ca0961437d3a60de9ed75ffebdc45ec4e5225e46c38d5d2578a05d220a4f5cf92bd15cd9d4965c1482955ad63cb15ac0cf515a7855765a3189ca5a04d7e258afec955709eed657071c3855ca6f1f5554c4da52f4a70a52eae3c050af687a4ff417044f3dc68f4ee79c974ddd2f934ca88dbe4c5ed48b4b6166cb4b4f885c49c07744493fdda948c49ed04875c71448729a8748262bfc47aa8650479eb2bf4763d5124747e7a84732c7a14729fcca46a7880d
  | 8, 3 => 0x99e605dd99563c299953801d98a02c339856c76d973ed5bb971a6f7595a5e40293ed392e924c0e44913f15cc90bdf7528fd5b8278f9deae28f76f72b8ed83cbc8e51afca8d8d8c8c8d6196138bf9ac1f8af104c388e39233878f7c00869920c386870b91863507488335bccb8319792380f8674380bf2f2980761e00805cdfa1800819bd7fd0a08c7f07cb617ebd698d7eb1fcf27cd1c3137c5139427b6994847b34b1e67b0689127a915ed17a7d515179026b7678bbf1df789c2ad677cf2def7761408c76f5200b75846a727546e97a74c2d76b74b531aa73d65445739aba4d72f0848b71a5fb017168e67070c409cc709f29e06ff842d26fe72bac6fe1d9f3
  | 8, 4 => 0xc6b13515c665ab70c5b466f5c4fea445c4c3a943c35c2706c2935bcdc23db30dc2054b3fc1c961a3c1c7c6d9c15eef32be388ac1bd930d4dbd678d02bd501a59bcceae0abca76cc7bb57e24fb91bb9acb917cd8fb8a6039ab779d1a4b73e5207b6c6f64cb523ad4db4b78cccb3a73663b288bb04b1902a73b1835a13afb0ccd5af6867c2aedf1bd4ae42d19aadbaaf93abb18747aba72f48ab623f55ab5143c1aaab0016a9c4022ca8be96eda87d0737a854886da8249728a7b45779a787a77ba7325707a707e295a6cdad9ba6132c8fa5b90342a4dddfcfa2856c09a230c1ed9fabd1cf9f7083209e2ebeaa9d88b8ae9d74f3089c702a6a9ae477109a1ae87b
  | 8, 5 => 0xed407379ec49cb77ec02065ceb6b4fc6e9699c09e86d6cd7e7b46f4be6c9add1e6b6c017e682d354e5439b84e4f1973be3e7eb29e1f929c0e0d5b63ae052c65fdffc3c88df995cf2df7e4a35deea97d0de2301cddd4e61d9dd32efe1dd2676c2db1011a3d90dbaecd80310c6d7dd553cd7a8729ed7575791d70629ebd6d774dfd66298f4d64c5e49d58cc4afd56e1b5dd4faffb6d4f48d21d3803890d2cc32a8d136118ed134612bd12c1989d00e7b05cf1e1ca8cee4c0d7ce2f4783cdfdc547cd9824e8cd75390ecd12eb77ccf611f9cbf8a2e1cb9ed109cb4cccc0cb0bf4d2cacc134fcaada87dca6f605dc9a9074bc8b37184c8755623c8056c20c7b2b977
  | 8, 6 => 0xff8a339afefb13fdfcfd74c7fc959272fbd7cab9fb615ed6fb443382fa3b72c5f9cf5244f886cad6f8213c27f52ca743f4e5aef1f4802d3af3f7ad9df2d2750bf11ca230f0ca0198f0c94cbfef602a22ee43f5cfed4cb68c
  | 9, 0 => 0xfb97cd91f98822def7e6f7f4f4ea3e47dec9a6b6ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa83b7faaa179779a4c8726fa31aba40a11191f4904481bd7be7163e7b9511f56e80cff6586cdc5d3f2081f13dd5d1c130be63352efa422719d9378513753dcd120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000f0f0f0f000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffff00000000ffffffff00000000ffffff00ffffff00f0f0f000f0f0f000cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f088888888888888888888888888888888ccccccccccccccccccccc0c0ccccc0c0ffffffff00000000fffff0f000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000
  | 0, 2 => 0xffffffccffffffcc0000000000000000cccccccc00000000cccccccc000000000000000000000000ffffffffffffffffcccccccc888888888888888888888888fffffffffffffffff0f0f0f0f0f0f0f033333333cccccccc33333333cccccccccccccccc00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 3 => 0xaaaa0000aaaaaaaaaaaa0000aaaaaaaaffff0000ffff0000ffff000000000000ffffccccffffccccffff0000ffff000000000000ffffffff00000000ffffffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffffffffffffffff0000ffff0000cccc0000cccc0000cccc0000cccc0000
  | 0, 4 => 0xffffffff00000000fcfcfcfc00000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffaaaaaaaaffffffff00000000cccccccccccccccc888888888888888833333333333333333333333333333333ffff0000ffff00000000ffff0000ffffcccccccc88888888c8c8c8c888888888000000ff000000ff000000ff000000ff
  | 0, 5 => 0xffffffffffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffaaffffffaafafafaaafafafaaa0000ffff0000ffff0000ffff0000ffffffffff00ffffff00ffffff0000000000ffffccccffff0000ffff0000ffff0000cccccccccccccccccccccccc0000000088888888888888888888000088880000
  | 0, 6 => 0x33333333333333333333ffff3333ffffcccc3333cccc3333cccc3333cccc33338888cccc888888888888cccc88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000000000ff000000ff0f0f0fff0f0f0fffcccccccccccccccccccc000000000000aaaaaaaa55555555aaaaaaaa55555555cccccccccccccccc8888000088880000
  | 0, 7 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffffffccffffffccfcfcfcccfcfcfcccffff000000000000ffff000000000000ffffffffffff0000f0f0f0f0f0f00000cccccccccccc8888888888888888888855555555555555555555555555555555ffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555
  | 0, 8 => 0x33333333777777777777777777777777fffffffffffffffffffff0f0fffff0f03333333333333333cccccccccccccccc99999999999999999999999999999999cccccccc88888888cccccccc88888888cccccccccccccccc3333333333333333ffff3333ffff3333ffff3333ffff3333ffffffaaffffffaa0000000000000000
  | 0, 9 => 0xffffff00ffffff000000000000000000ffffffffffffffffcccc0000cccc0000cccccccccccccccc0000000000000000ffffffff00000000fafafafa00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccccccccccccccccccccccc0c0c0c0ffffff00ff00ff00f0f0f000f000f000cccccccc33333333cccccccc33333333
  | 0, 10 => 0xffffffffccccccccf0f0f0f0c0c0c0c0ffffffffaaaaaaaaf0f0f0f0a0a0a0a0aaaaaaaa00000000aaaaaaaa00000000ffffffffaaaaaaaa0000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000f0f00000ffffffff0000000000000000ffffffffffffffcc00000000ffffffcc00000000
  | 0, 11 => 0x4444444444444444444444444444444433333333333333332222222222222222f0f0f0fff0f0f0fff0f0f0fff0f0f0ffcccccccccccc8888cccccccccccc8888ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffaaaaaaaa00000000ffccffccff00ff00ff00ff00ff00ff00ffff0000ffff0000f0f00000f0f00000
  | 0, 12 => 0xccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa77777777777777777777777777777777eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8
  | 0, 13 => 0x333333333333333333333333ffffffffffff0000ffffffffffff0000ffffffffffffffaaffffffaaffffffaaffffffaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaa8888888888888888ffffffff00000000ffff000000000000ffffffffffffffffcccccccc00000000
  | 0, 14 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc000022222222222222222222222222222222ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffff0000000000ffffff0000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffffccccccccffffffffcccccccc
  | 0, 15 => 0xaaaa8888aaaa8888aaaa8888aaaa8888fcfcfcfc00000000f0f0f0f000000000ffaaff00ffaaff00ffaaff00ffaaff0000000000fffffffffffffffffffffffff3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffccccffffccccccccccccccccccccffffffffffffffffcccccccccccccccccccccccccccccccccccc8888cccc8888
  | 1, 0 => 0xccccccccddddddddccccccccddddddddffffccccffff0000ffffccccffff0000ffffccccffffcccc0000000000000000ffffccccffffccccffffccccffffccccffffff00ffffff00ff00ff00ff00ff0055554444555544445555444455554444ffccff00ffccff00ffccff00ffccff00fefefefefefefefef0f0f0f0f0f0f0f0
  | 1, 1 => 0xcccc0000cccc0000cccc0000ccccffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000000f0f0f0f0f0f0f0f11111111111111111111111111111111ffffaaaaffffaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 1, 2 => 0xffffffffffff0000ffffffffffff0000ccccccccccccccccccccffffccccffffaaaaaaaa88888888aaaaaaaa88888888ffffffff00000000aaaaaaaa00000000000000000000ffff00000000ffffffffffffff00ff00ff00ffffff00ff00ff00ff33ff00ff33ff00ff33ff00ff33ff00ffffffff88888888ffffffff88888888
  | 1, 3 => 0xccccccccccccccccc8c8c8c8c8c8c8c800000000ffff000000000000ffff0000f0f0f0f0fffffffff0f0f0f0ffffffffcccccccccccccccccccccc00cccccc00bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff8888888888888888ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 4 => 0xfffffffffffffffffafafafafafafafaffffffaaffffffaaaaaaaaaaaaaaaaaa3333333333333333ffffffffffffffffccccccccffffffffccccccccffffffff0000333300003333000033330000333300000000555555555555555555555555000000ff00ff00ff000000ff00ff00ff00000000000000005555555555555555
  | 1, 5 => 0x5050505050505050f0f0f0f0f0f0f0ff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcffffffffaaaaaaaafafafafaaaaaaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffffffffffffffaaaa0000aaaa0000ffff0000ffff0000fcfc0000fcfc0000ff00ff00ff00ff00ffffff00ffffff00cccccccccccccccccccccccc88888888
  | 1, 6 => 0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaaf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffffffafafafaf0f0f0f0f0f0f0f05555555555555555444444444444444433330000333300003333000033330000ffffffff00000000ffffff000000000000000000000000003333333333333333cccccccc000000000000000000000000
  | 1, 7 => 0x8888888888888888aaaaaaaaaaaaaaaaf0f0f0f0fffffffff0f0f0f0f0f0f0f0fafafafafafafafaf0f0f0f0f0f0f0f000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffffffff0000ffffffff00000000000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 1, 8 => 0xffff0000ffff000003030303030303030f0f0f0f0f0f0f0fffffccccffffccccfcfcccccfcfccccc0000333300003333333333333333333333333333333333337777777777777777ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333333000033330000
  | 1, 9 => 0x3300ff003300ff003300ff003300fff0f0f0f0fffff0f0f0f0f0f0fffff0f0eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffffccffffffccffffffccffffffcccccccc00cccccc00cccccc00cccccc00ffff0000ffff0000ffffffffffffffff
  | 1, 10 => 0xcccccccc88888888cccccccc0000000000000f0f00000f0f0f0f0f0f0f0f0f0ffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000fffffffff5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffffffff00ffffff00fff0ff00fff0ff00
  | 1, 11 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa33333333777777773333333377777777aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000000000000f0f0f0f00000000aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 1, 12 => 0x5555555500000000ffffffff00000000555555550000000055555555ccccccccccccccccddddddddddddddddffffffffffffff00ffffffff00000000fafafafa00000000f0f0f0f000000000fffffffffcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffff00ffffffffffffff0000000000ffffffff0f0f0f0fffffffff
  | 1, 13 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffff3333ffff33333333333333333333ff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaffffffffffffffffffffff00ffffff00cccccccccccccccc8888888800000000f0f0f0f0fafafafaf0f0f0f0fafafafa0000ffff000000000000ffff00000000
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000fffffff0fffffff0f0f0f0f0f0f0f0f0fffffcfcfffffcfcf0f0f0f0f0f0f0f0fffff0f000000000f0f0f0f000000000fffffffffffffffff0f0f0f0ffffffff00000000cccccccc00000000cccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 1, 15 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffff000000000000000000ff00ff00ff00ff00ff0fff0fff0fff0f8888888888888888888888880000000033333333222222223333333322222222ffffffffffff0000000000000000000055555555444444445555555544444444000000ff000000ff00ff00ff00ff00ff
  | 2, 0 => 0xaaaaaaaaffffffff00000000fffffffffcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffff0f0f0f0ffffffffccccccccffffffff00000000000000003333333300000000333333330000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000
  | 2, 1 => 0xffff0000ffff0000fafa0000fafa00003333333333333333000000000000000033333333ffffffff33333333fffffffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5eeeeeeeeeeeeeeee00000000000000000000ffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff00cccccccccccccccccccccccccccc0000
  | 2, 2 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000ffff0000ffffffff00000000ffffffffffffffffffffffff3333333333333333
  | 2, 3 => 0xffffccccccccccccffffccccccccccccffffffffcccccccccccccccccccccccc55555555555555550000000000000000ffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccffffffff888888888888888888888888ffffcccc00000000ffffcccc00000000ffffffccffffffcccccccccccccccccc
  | 2, 4 => 0xffff0000ffff0000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffffff00000000cccccccc00000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 2, 5 => 0xffffffffaaaa0000ffffffffaaaa0000eeeeeeeeeeeeeeeeccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee55555555000000005555555500000000eeeeeeeecccccccceeeeeeeecccccccc
  | 2, 6 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10060c00801416030300400a04018181400502020060600a824100703005408030301400a040180802005
  | 6, 0, 0 => 0x101c060508000c00048380c1f0e0018001e0781c0c010030003610078382800600010121d0703400c000800c0c010e0018000404838040d00300020080781c0c0160006c200f0705034c0002064060600801800040483830010bb000200f038581a0060005408100783828c000482c260600801800100783802120030002210078381a006
  | 6, 0, 1 => 0x401e07030b800c000a810120e0302980004080b40606003000080f0705058006000241c020087000c0415840260600801c00041503c1c0d003000200f038a40200600010120e010a000c000803c4e260080180004048401c0d0bb0004a10078384800600010120e0508c00c000203c1c0600889800040803c262100300008090983002006
  | 6, 0, 2 => 0xe41e0e0300400c0002024260200801800040803c1c061c30000809070080200600010200f0388400c00020241c011b80180004078386c01003000200f0705038006000542210078381ac000203c1c3516001800100781c0c340030000810030046600600010120e1900400c000803c1c0618801800040483802300030005e10078380c016
  | 6, 0, 3 => 0x241c060507000c00048f40e06008018000401818300100300008090710c7e00600010200f0700484c0002024820e0680180809070187e0020380008100784c28006000100606008fc00c00020407c03008018000404838040a003000081007838280060001020030088c00c001e83c780600801800040803c1c3b00300008100181874006
  | 6, 0, 4 => 0x10120e010049ec00020241c4e00935800041e80c0c010030000809098180a006000401e4c0312c00c000803c0e4a0080180004081240c01003000200f071200200600010200f0711c00c0002118060600801800040803c1c4500b0000810078388800600010120e010e800c0002038040110001800040803c1c350030002a040800c0c016
  | 6, 0, 5 => 0x200c0c011600180004081641c0d003000160f2c018020060001012130302800c000803cae160080180010079580c550030002a040483804016020241c061f800a8e0002024101303005800040800c0c0d00300008100794c280060001012100705000c002903c0e060080180010078380c0128b000a009080381a006
  | 7, 0, 0 => 0x401e0e031903800702024200e030040040800024200e0303438007000401e0e318343800700010200f310181a00700054081007838c223700010200f09818c0007000401e0e0317c3800700010200f07004bc00700010205d030044000700010200f070c80200700010200f071700200700010121003818020070016c200f07018b40070006c3c0f07018021a7000101219070181a007
  | 7, 0, 1 => 0x401e0703004aa00700024dc0e030043800700010da09070187e00700010200f360180200700010200f0380446007001ac200f070044600700010200f071a8004d700010126907018020070005408100794c0c0170001012100710c0200700010200f071a0024d7000101213030047e007000401e0e338043800700010200f071980200700010200f071942800700010200f0710c74007
  | 7, 0, 2 => 0x10121001818020070005408100784c0c3a7000401e77030043800700010200f071d81a00700010200f07018ca00700010200f07184ea007000401e0e031d0380070006c200f07018741a700054080f070181a2c702024e61009818020080001012130306002007000108c0f2c0180200700010200f09818e4717001c0200f070581a007000544a10078380c01700010200f07004de007
  | 7, 0, 3 => 0x10200f070d04600700010200f070046e007001f03610078380c0170003c1c061d0b038007000540810078380224700010200f3d81802007000401e0e031a83800700010200f099e8020070005408090804c0c017000401e0e0688c3800700010200f071e4d44d7000540810078385201700010200f070a4680070006c200f29818021a70006c121007018021a700010200f071e002007
  | 7, 0, 4 => 0x101e0e0b03458007000102081098180200700010200f098981a00700010200f400180200700010200f071fc4600700010200f07008020070016c0809070187e00700010200f3f0180200700040fa0e03004380070006c200f070a4021a70001012460981802007000241c06008b038007000101e62030045800700010200f09818ca00700010200e030e840007000401e0e0318438007
  | 7, 0, 5 => 0x10123d098180200700010200f4504c0c007002240810078380c8870005408100781c0c01700010200f0721c02007000110c10078381a00700010200f071e40285700210200f07034380070001020830700446007001c01e0e0b0045800700010121907008020070005408100784c02237000540810078381a4d70016c200f071544600700010200f07019040070006c200f07004461a7
  | 7, 0, 6 => 0x102091070044600700024320e030043800700240200f070580200700011080f098600200700054200f070181a1c7000101210070e846007000101241070180200700010120e030051e00700010200e0088c4000700010128e070180200700010320f07004468d700010200f03035180070003c1c01118b03800700010200f098080200700010200f070351600700010200f0710caa007
  | 7, 0, 7 => 0x2601e0e030fc38007000101c06008fc4000700010200f2b8180200700010200f099280200700010200f298181a0070025c7a0f098180200700010200f311e4024d700010200f0725802007000401e0e032543800700010200f07018be0070016c200f070192800700010200f099e4024d7000401e0e030052600700011241009818020070005408100783886017000540810078380c347
  | 7, 0, 8 => 0x10200f09818be007000401e9d030e838007000101c060c0044000702024200e0300400548000101210072700200700010200f0726c46007000540810418380c01700010200f030053400700010200f072641a4d70006c200f038180200700054b610078380c5570016c200f0710caa0070006c200f07018681a70001056100701802007000540810078380c7f7000401e620300438007
  | 7, 0, 9 => 0x10200f070194400700010200f070901a007000540810070180220700010200e030054200700010200f070194071700010200f09a7c02007000541e0e03004581c700024209d030043800700010200f09818c8007000101210098181a00700010200f0998c1a00700010200f070a41a007001b81e0e030053c007000101e0600a305800700010126e0701802007000401e0e0b03438007
  | 7, 0, 10 => 0x10200f072a00200700010200f09818e800700010200f07058fe00700010200f5381896007000101210070194c00700010120e008fc4600700294081007838f201700010200f07018c20070000008100181802006000101e0e3088c5800700010200f0700814007000401e0e5203438007000101e0e0c005460070006c200f0710c02007000540809080380c3a700010200f0703446007
  | 7, 0, 11 => 0x10200f5684c0c00700010120e0c0044600700010200f071c84671700010200f0701958007000401e9d0088c3800700010120e0300556007000101eaa098180200700010200f071c84871700010200f098344600700010200f2b0180200700010200f0710c7e00700010200f29818ca00700010121007018ca0070005408a9080380c017000101e530300458007000108210078381a007
  | 7, 0, 12 => 0x10200f07005624d700010200f0703400b0700010200f030055e007000781e0e030043800700010200f070042800700010200f09818c2007000401e0e03028380070005408100783874237000401eae0300438007000101e13030e85800700010200f07050001a7000407a0f038180200700010200f038181a007001401210070180200700010a40f098180200700010200f09818d4007
  | 7, 0, 13 => 0x10200f070196800700010200f0710c1a0070001012100700802007000401e0600a303800700010820f070056600700010200f0719446007000113010078384800700010200f07008740070002564100701802007000101e0e008905800700094200f07018e400700010207d098180200700054080908038022370001012130300458007000107a0e0300440007000101e0e1480458007
  | 7, 0, 14 => 0x6c200f070181a1a7002e8200f098180200700010200f098180a007000401e0e03005721a7000401e0e3088c38007000101e130088c5800700010200f0701970007000101e0e068b0004d700010200f3d8044600700010200f071e4744d7000102081070044600700010200f072dc4600700054080907018023f700010200f5b0180200700010200f5a818020070001108100784c1a007
  | 7, 0, 15 => 0x10200f07005800070003c1c06068b038007000540810078380cbf7000401ebe03004380070001012190981802007000401e53030043800700010200f07138024d7000540809070183001700010123d070044600700054200f4e818021c700010200f5e804460070005408100784c0c0d7000101e07030045800700010120e0300578007000101210071e4024d700010200f0701976007
  | 7, 1, 0 => 0x1124100700446007000540810078380c657000242013030043800700010200f070058800700010200f070058600700011300f098187e007000101e0e2180458007000401e0e14804380070001012104e8180200700010121007018be00700308200f070058200700054081007838f4017000401e13030e83800700010200e030344000700010200f098192a00700010200f4e81874007
  | 7, 1, 1 => 0x6c1e0e03004581a700010200f0710ce4007000540810408380c017001c0200f070592a00700044200f070180200700010200f098581a0070032008c7078380c0170000008090700802006000101241070044600700010200f07035460070025c7a0f070044600700010200f072901a00700010200f030058c007000401e0e0089038007000102059070180200700010200f6284c02007
  | 7, 1, 2 => 0x401e130088c38007020401e0e030fc005480001020080784c0c0170005408091e8380c017000401e0e06870004d700010200f4e8044600700010200f0717c4600700054081007af40c01700010200f073341a00700010200f073301a00700010200f07019960070006c200f07018ca1a700054080f09818022c700010200f071841a0070001194100732402007001c0200f0985802007
  | 7, 1, 3 => 0x11a60f0701802007000540809638380c017000540884078383001700010121007018c2007000103a0f0706002007000401e07030580200700010200f6901802007003440810078381a0070001020d00981802007000401e070300438007000540810078380401700010200f570180200700010200e030059e00700010200f07190460070001012100703446007000401ece0300438007
  | 7, 1, 4 => 0x10200f03005b4007000401e0e03365b0007000552e3d078380c017000401e0e2180438007000401e0e030d038007000103c0f098180200700010200f0735c0200700010200f098181400700010200f03005ac00700010200f3b80446007000540892080380c01700010200f071d04600700010200f6a818020070006c200f07018ca00700010200f6a018020070001012190701814007
  | 7, 1, 5 => 0x54081007a740c017000540810078380c5f700010120e0088c5800700010200f07005b8007000401e0e031fc38007000101208070180200700010200f071844600700010320f07008028d700010200f0703582007000101e0e1d08c58007000401e9d0303438007000401e0e0336c3800700010200f071a8460070001194090706002007000103283070180200700010120e0300802007
  | 7, 1, 6 => 0x10200f5681c0c00700010200f0709000717000101e0e033745800700010200f099844600700010200f07005324d700010200f5f01802007000540810078380c64700041060e0300438007000540809080380c0d700054081007838c60d7000101219070187400700010207d070044600700054200f09818021c700010320e030044000700010121d07018020070000008100783828006
  | 7, 1, 7 => 0x10200f073940200700010121031018020070039012100701802007000540810079dc0c017000540810078380c74700010200f718180200700010200f710180200700024200e030e83800700010200f310187400700010200f070a402007000401c06008803800700384e610070180200700010200f03005c0007000401e0e03005bede7000641e0e03004388d70002c200f0981802007
  | 7, 1, 8 => 0x10200f098a40200700010200f07058c8007000101210070581a00700054080f07018742c7000101219070044600700010121907018024f7001c0200f0705874007000540810078380c6a7000401e0e03005ce0070003d3a06008b038007000540810078381a237000101e13030345800700094200f0981802007000401e0e03155cc007002e8200f070044600700010200f0700448007
  | 7, 1, 9 => 0x11d61007018024f7000101e6c03004580070005408103e8380c017000401e0e1d08c3800700010200f072544600700010200f070182800700010200f07005d400700010200f098044800700054080907018022c700010200f072e04600700010200f070081a007001c012100705802007000401ee9030043800700010120e03005d0007000540810078380c61700010200f0703400857
  | 7, 1, 10 => 0x401e0e52005e200700010200f071e41a4d70005408840803c1c0d70001012100701802177000103a10078381a00700010200f073c01a00700010200f07019de00700010200f07005dc007000101e0e031945800700024200e0088c3800700010200f3100446007001ac200f07018020070001020ed0701802007000401e0e033b03800700011300f070fc460070006c200f0701802547
  | 7, 1, 11 => 0x557410078380c01700240200f070581a00700010200f09830020070001012107a8180200700054080f07004462c700010200f31034004d700010200f098185c00700010200f7a01802007000401e4c098180200700010120e0c004004d700010540f07018020070001012102e8180200700010200f09834004d700010200f7981802007000401e0e0307c38007000401ef20300438007
  | 7, 1, 12 => 0x10200f030e9180070006c200f0701802fa7000401e13030343800700010200f07019f2007000101e0e01004580070005408090c8380c01700010200f4e8181a007000119409080381a00700010120e031380200700010200e03005f0007000401e270981802007000241c06008fc3800700010200f7b8180200700010200f0710c0200700010200f690187400700010200f07019ec007
  | 7, 1, 13 => 0x54121007018021c7000540810079880c017000540898078380c3f7000103c0f070a40200702024200e0300400fe8000101210030051800700010200f0990c0200700010200f098186800700054200f07018741c70001020fd098180200700010200f070a5f8007000540810078380c95700010200f07005f60070016c08100783848007000241c060c00438007000401e0e031c838717
  | 7, 1, 14 => 0x6c200f09818021a70001012100718446007000401e0e031943800700010200f1e01802007002940810078381a007000401e0e0b006060070034408100783a0401700010200f09818fe00700010200f0701a02007000103c0f070044600700094200f0735c0200700010200f0702846007000401e0e3d0043800700010200f0700600007000101e0e3c804584d700010200f07019fe007
  | 7, 1, 15 => 0x101e9d0300458007000101e0e0317c5800700041020e0300438007000401e0e030060e00700010200f830180200700010200f0088d1800700414200f038180200700010200f070085000700410200f0705802007000101e0e03005788d7000101210298180200700054e010078382c017000102083098180200700010200f29818740070016c200f09818aa007000540810078382c0d7
  | 7, 2, 0 => 0x101210070a402007000247a0e0300438007000401ebd03004380070001012100981874007000542210078380c01700010200f07034010b7000102013030044000700010200f070a4740070000008090701814006000101e0e030061400700042120e030043800700010200f074200200700010320f09818028d700054200f07004461c700010200f070592a0070003c2606008b038007
  | 7, 2, 1 => 0x10200f07018e45470006c200f070581a00700010200f07006210e7000540810078380c0a7000101f0f09818020070d81012100981802008001c0200f070061a00700010200f2980446007002101e0e0c0043800700010200f07034010e7000101210070044800700010200f070361a00700010200f070193600700010200f8601802007000401e0e010043800700010200f0709074007
  | 7, 2, 2 => 0x45a2a10078380c01700010200f0701a2800700010200f07019ba007000f41e0e030062600702024200e0b004004d800010200f0701a2400700010200f098e8460070001020130181802007000401e0e3c804384d700248200e030043800700010200f7901802007000101e0e0688c58007003442a040803c1c0d700094200f0700446007000401e0e030062200700054081e078380c017
  | 7, 2, 3 => 0x1020fd030051800700010200f0701a34007000101210098044600700010200f0700460007000123210078381a00700010200f038187400700010200f07190004d700010121007034004d7000101e0e0318458007000101210074600200700010200f8b89802007
  | 8, 0, 0 => 0x2024e610070180200800010120e030600200700010200f07018e4717020401e0e0318402008000401e9d0300438007380101210070180200800010200f098181a007020401e130305802008020401e0e0300400548020401e0e0300546008020401e0e008344600838010200f0701874008020401e130300438008020401e0e520180200800010120e030047e007020401e0e03005be008
  | 8, 0, 1 => 0x10200f071e802007020401e0e0340802008000540809080380c01702024200e0300446008020401e0e3180446008020401e0e031a002008020401e0e8d818020080a810200f07018023f80803c1c0600870004d80203c1c06008b1d00082d8401e0e0300438008000540810078380c3a7020401e0e030e846008020401e0e6681802008020401e0e6601802008020401e0e03005e2008
  | 8, 0, 2 => 0x48010200f070181a00838010200f070044600802064200f09818020080a86c0810078380c018020401e0e030054000800010200f07018ca0074b810200f070181a0080d810200f070186800802024200e031c8020080a810200f0701830018020407a0f0700446008020401e0e00c404600868810200f0701802008020401e0e03005780088e010200f0701802008020401e0e031c874008
  | 8, 0, 3 => 0x20401e0e0300582008020401e0e8f0180200800010200f5e81802007020401e0e03364020080202508100701802008020401e1303004007180005408100783802237020401e0e030e8011d8000101e1303004580070a810200f07018020d802260200f0700446008000102081070180200702210200f0701874008020401e0e03005cc008020401e0e3c818d4008020401e0e0300400fa8
  | 8, 0, 4 => 0x20401e0e90018020085d010200f07018020084b8101e0e03004580080247c200f0701802008020401e0e3d018020080a810200f070181a00800011080f07060020070a810200f0718c0c0180a8122a10078380c0180803c1c06008e838008020401e1303004001a800010200f070080200702104200f0700446008020401e0e3900446008020401e0e390044800800010123d0701802007
  | 8, 0, 5 => 0xa81020c7078380c0180025c7a0f070180200782010200f0701802008020401e0e0b0041a0080a9c00810078380c018020401e0e0088c008d8020401e0e030e8be0088b010200f070180200800010200f071e4024d702210200f070044600800011241007018020070a810203d078380c018640540810078380c018020401e0e030060600802484200f07018020080803c1c0600871b0008
  | 8, 0, 6 => 0xa810200f07018e4018000401e130300438007020401e0e030040085802024200e030580200800010200f4e8180200700010200f07018be007020401e133c818020080803c1c06008713c00802024200e0300438008023ac12100701802008020401e0e03058740080a810200f07018022380a8113010078380c018020401e0e030e838008448540810078380c01802064200f0701814008
  | 8, 0, 7 => 0x2074200f0701802008020401e0e033c002008020401e0e0088c58008020401e0e032641a00802040100f07018020080d810200f070181a008020401e13030051800838010200f0705802008020401e0e0300572008022101e0e0306002008020401e0e0088d660080a8101e0e0300458008020401e0e030080200800010200f07018c8007000101210070181a00700010200f0718c1a007
  | 8, 0, 8 => 0x20401e132c01802008020243210070180200800010200f0703446007020401e1303004004d8020401e0e0b004460084b8401e0e03004380082d810200f09818020080803c1c0600954380080a810200f07018028d802064200f0701874008020401e0e0088c3800800010200f3b81802007020401e0e0300626008020401e0e3c818024d80a8110810078380c01800010200f07018e8007
  | 8, 0, 9 => 0x82810200f098180200802064200f070044600802210200f07058020080d8101e0e0300458008020401e0e030e8001a8020401e0e3080446008020401e0e318181a00800010207d070180200700010120e03004580070232812100701802008020401ea7098180200800010200f07018c2007000101e0e030e85800702210200f07018fe00800010200f07018d4007020401e6203004004d8
  | 8, 0, 10 => 0x2e8200f07018020070a810200f070182c01852810200f0701802008000101e0e0088c580070a810200f07018021c891810200f07018020083e010200f070180200891010200f07018020080a810200f07018022c838010200f070181a0080a8401e0e0300438008020401e0e0300562008020401e0e03005d0008000110810078381a007020401e5303004001a802024200e03004001a8
  | 8, 0, 11 => 0x401e0e030e838007020401e0e03004010b800010200f070192a007021b4121007018020080203c1c630300458008020401e130381802008020401e0e3c81874008020401e0e0c004004d8020401e0e031c81a008020401e0e0088c001a800010121907018020070803c1c060087000de8000540810078380c0d7020401e0e0303446008020401e0e0088c00718020401e130300474008
  | 8, 0, 12 => 0xd8401e0e03004380080803c1c060c0043800802210200f070181a008020401e0e03004010e8020401e0e00834004d8020401e0e030061a0080a8103210078380c018380101e0e0300458008020401e0e031380200800024200e030043800700010200f310180200700011300f070187e007020401e0e0088d820080803c1c06008fc3800812810200f070180200802024200e3c81802008
  | 8, 0, 13 => 0x2024200e03004004d80803c1c06008343800848010200f07018020082d81012100701802008020401e0e3c804460080a810200f0701802718020401e0e030e8004d800054080f07018022c70203c1c060088c580082d810200f0701874008688540810078380c018001c0200f07058020070d8401e0e0305802008020401e0e03490020080a810200f0701a0401800010200f070581a007
  | 8, 0, 14 => 0x103c0f07018020072d810200f070044600800010200f0701814007022101e0e03004580080803c1c630300438008020401f17098180200893010200f070180200802494200f07018020084b810200f0981802008020401e1303004aa0080a810200f07018021a802260200f07018e40080203c1c06008b11e0080203c1c063900458008000401e0e0088c3800702464200f0701802008
  | 8, 0, 15 => 0x803c1c060088c38008020401e0e0300400de80d8401e0e03004001a84c0401e0e03004380080a810200f071e40c0188b0540810078380c01800010200f0300518007020401e0e031d802008380401e0e0305802008380401e0e0300438008020401e0e030581a008020401e0e0088cea008080f41e0e0300438008020401e0e030343800802210200f071e402008020401e0e0088c004d8
  | 8, 1, 0 => 0xa96c0810078380c0182d810200f0710c02008020401e1303098020080203c1c06008b038008020401e0e03004b400800010200f2981802007020641e0e03004008d802064200f070181a00800010200f07184460070803c1c0639004380082d810200f07018aa00861010200f07018020080d810200f07018021a80203c1c06008b0012780a810200f098180200800054200f07018021c7
  | 8, 1, 1 => 0x1012100981802007020401e0e940180200800010200f070a402007020401e13030047e00800010200f09818740070803c1c0600870008d8020401e0e030053200802218200f0701802008420401e0e0300438008000101e0e030345800700094200f07018020070a810200f07018024d80a810200f0701802888020401e0e008e8460080203c1c060b0045800802024200e0300440008
  | 8, 1, 2 => 0x4b8101210070180200802454200f0701802008020401e0e0b004004d8020401e0e03184460084b810200f0701874008020641e0e030045800802024200e033240200802024200e03004004f8020401e0e03006520080d810200f0981802008020401e130306002008370401e0e030043800800010200f0700448007020401e0e03034001a802040d20f0701802008020401e0e0300516008
  | 8, 1, 3 => 0x20401e0e3c8181a0080803c1c060b004380082d810200f070187e008020401e0e0088c010e895810200f0701802008024a8200f070180200802118200f0981802008020401e0e030062000864010200f07018020080a810200f07018023a80803c1c06008b03800800010200f038180200700010200f0980446007020401e13030041a00800010200f07034004d72d86c200f0701802008
  | 8, 1, 4 => 0x20407a0f09818020080a810200f070187400800010200f0710c0200700010200f0701868007020401e0e03004480084b810200f0700446008020401e0e0095446008020401e0e0319402008020401e0e031c80071844810200f070180200802064200f0700802008020401e0e03194001a8020401e133181802008000401e0e03034380070203c1c06008b0001a8020401e0e030a402008
  | 8, 1, 5 => 0x2260200f09818020080006c200f07018021a72d810200f070181a0080803c1c0600871e200800010200f07018fe0070d8103c0f070180200802104200f0701802008020401e0e030051e008020401e13030049600802238200f07018020080a8101210070180200838010200f098180200838010200f070192a0080803c1ca40300438008020401e9d03004380080803c1c0600b7c38008
  | 8, 1, 6 => 0xa810200f0700446008020401e0e03004011d800010320f07018028d70003c1c06008b038007020401e0e0300528008020401e0e0300400b08020401e13031c8020080203c1c79030045800896010200f0701802008000102083070180200770810121007018020080005408100784c0c017020401e1303004460080c8401e0e03004380080016c200f07018aa007020401e0e03034004d8
  | 8, 1, 7 => 0x61010200f07004460080803c1c066c804380082d8101e0e03004580080d81012100701802008020401e1303004008d802210200f09818020080d810200f0701874008021b8200f07018020080803c1c0600870001a8020401e0e0310c020080aa5c0810078380c0180a810200f0701802558020401e0e03004012d8000101210070187400700010200e03004400070803c1c060087000718
  | 8, 1, 8 => 0x20401e0e31818740080d810200f0700446008020401e0e0c00446008020401e0e03005560084b8107a0f07018020082d810200f07018e40080d810200f070a4020080001012100700446007020401e0e030ea52008020401e0e008fc46008020401e0e03004be008020401e0e3c804004d800010200f070e846007020401e0e9701802008020401e0e03004012780203c1c06008b0004d8
  | 8, 1, 9 => 0x20401e13030045800802024200e318180200898010200f070180200897810200f07018020080803c1c7903004380084b86c200f0701802008
  | 9, 0, 0 => 0x1012100701802007020401e0e030047e00800010200f07018740070a810200f07018020084b810200f0701802008020401e0e03004aa00800010200f0981802007020401e0e0300474008020401e0e03004004d82d810200f0701802008000401e0e0300438007020401e0e3c81802008020401e0e03004001a8020401e0e0300400718000101e0e030045800702064200f0701802008
  | 9, 0, 1 => 0x20401e0e0305802008020401e0e0300438008020401e0e0300458008020401e0e03004008d802210200f0701802008020401e0e031c802008000540810078380c017020401e0e030044600802260200f070180200838010200f0701802008020407a0f0701802008020401e0e318180200800010200f0700446007020401e0e030041a0080d810200f0701802008020401e0e0306002008
  | 9, 0, 2 => 0x10200f070181a007
  | 10, 0, 0 => 0x10200f0701802007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xfff00000000001ff80000000000000f07838383e1f87f0e7873c33e380e070707001c60ccd666b302fff00003fffffffff000000000000000000000000000ff07f83fc0000f0783838000000f0e7870000e380e070707399c66ccd666b32bfffffffc0000000000000000000
  | 0, 1 => 0x3fc03fe000fff8003ffcfc0ff800000001ff8ff07f83fc200000000000381c06c0c6063023000f0783838001f80f0e7873c02fff00003fffc01ff80000000000e380e070707000000ccd666800000000003fffffe000fffffffffcfffffffffffc000000000000000
  | 0, 2 => 0xf07800000000000000000000000000038383e1f87000000000000000003fffffffffffffffffff00000000000381c06c0c6063023fffffffc000001ff8ff07f83fc2ffff07807c7c1e078f0e7873c3300000003fffffffff000000000000000003fffc00000ffffffc000
  | 0, 3 => 0xe070707000000ccd666b32b00000003fffc000000000000000000f0783fffc00000ffffffc000000ffffc000000000fffffffffffffffffffffffffff0000000000fff000000000000000000000000fffffffffffc00000ffffffc00000000003838000000f0e7870000
  | 0, 4 => 0xfff000038383e1fff0000000000000f0780000001f80f007803c02fff0e073fffffffff0000000000000f0780000381c06c0c6063023fff0f87c7c7c1e0780f1878c3cc000000000003fffff0000003fff00000000000381f86c0c6063023fffffffc000001fff0000000003
  | 0, 5 => 0xffffffffffffff0000000000e380e070707399c66cc06603302e380e070707399c66ffd7febfebfffffffc0003fffff0000003fff00000003fffffe000000000000000000003fffc00000ffffffc000000f07838383e1f87000000000000000000000000000c0c6060000
  | 0, 6 => 0xfff0f87c7c7ffffff0f1878fffffff0f87f83801e078f0e78703cc000000000003e1f87c0c6063023e380e070707399c660000000000fffffffffffffffff00f807c03f000f07838380000000000000000e38f1f8c707399c663329994cd4000f0780000000000c0c6060000
  | 0, 7 => 0x707000000ccd6668000000f07838383e1f87ffe7ff3ff300000003fffc000000000000000fff00000000001ff8ff07f8000000000000000381c06c0c60630231c7f1f8f8f8c663993329994cd4000ffffffffc000000000003fffe380e0738f8c663993329994cd4
  | 0, 8 => 0xfffffffffffc7e3f93f39f9cfdcfffffffffffc01ff8ffffffffc2fff0f87f8383e1f87f0e7873c331c70180c0c0f87c1ec3ce1e70e7000000038383e1f87c0c6063023000f07807c7c1e0780f1878c3ccfff0f87ffffc1e078ffffffc3cce380e0700000000000000000000
  | 0, 9 => 0xffffffff838000000f0e7870000000f07800000000000000000000fff00000707399ffe0000000000e380e070000001c60cc06603302000f07838383e1f87f007803c0200000000000000000ff00003fc00000f87f8383e1f870f1878c3cc
  | 0, 10 => 0xffff0780000001ff8f007803c02fff0e070000001ff8cc06603302e3800000707399c660000000000fff0e0700000000000000000000fffff800000001ff8ff07f83fc200000003fffc00000ff07f80000fff00000000000000ffffffffff00000003fffffff870000000000
  | 0, 11 => 0xf07838380603813021810c10fff0f87c7070180600c10608308fffffffc000001fffff07f83fc3000000038383e1f87f0e7873023fff0e073fffffffffccd666b32bfffffffc707399c66000000000000000003fc03fe000fff8003ffc00000000000000000ff07f80000
  | 0, 12 => 0xf07838383e1f87fffffffc33000f07838383e1f87fffffffffffff0e070707399c66ccd666b32bfffffffffffc7e3f93f39f9cfdce38fe7f3f3f3f9fe7fcf7e7bf3bfc0fff80000001ff8ff07f83fc2fff0f87c7c7f9fc7ecfde7ef3efe380e070000381c66ccc6663323
  | 0, 13 => 0xfff0f87c7c7c1e078ffffffffff000ffffffffc00000ffffffffffe380e073ffffffc66fffffffffffffffffc000001ff8ff07f83fc2fff0f87ffffffffff0000000000e380e070000381c06c0c6063023fff00003fffc000000000000000ffffffff8383e1f870000000000
  | 0, 14 => 0xfc0ff800000001ff8ff07f83fc2000000038383e1f87f0e7870000e380e0707070180600c10608308e380e070707399c66ccd666b32b00000003fffffe0000000000000fffffffc707399c66ccd666b32be380e0700000000000000000000ffff0783ffffffffff0e7873c33
  | 0, 15 => 0x707381c06ccd666b023fc000000000001ff8000000000000000003fc73fe000fffe66bffc000fffffffffffffffffffffffffffff87c000001ff8ff07f83fc2000f07838383e1f87f0e7873c33ffffffff8383e1f87f0e7873c33000f0783838381c06f0e7873023
  | 1, 0 => 0xf1f8f8383e1f87f3ef9f7cf700000003ffffe1f87ffffffc000000f07800000000000000000000000f0783ffffe1f87fffffffc3300000003fc03fe000fff8003ffc000f07838f8c603813329994c1000000003ff83fe000ffff873ffcff8ffff0000001ff8ff07f83fc2
  | 1, 1 => 0xf07800003e1f870000003c33fff00003fffc00000ffffffc00000000000000000000000000000000000003fffffe00700f807c03d1c70180c0c0c0601803081840c4e380e070707399c66ffd7feb32be380e073fffffffffffffffffff00000000707399c66ccd666b32b
  | 1, 2 => 0xfff00003fffffffffffffffc000000f07838383ffffff0e7873fffe3800000707399c66c0c6063023fff00000707399c660000000000000ffffc000000000ffffffffff00000003fffffe000fff8003ffc00000003fc7ffe000fff878fffcfff00003fffffffffc0c6063023
  | 1, 3 => 0xf0780000381f86f0c7863c2300000000000000000ffffffc000fc0ffffc000001ff8ffffffffff000f07838383e0000f0e7873c30fff0f87c707399c66ccd666b32b000007fffffffe00700f807c03dfffffffc000381c06c0c6063023e380e073ffff99c66fffffff32b
  | 1, 4 => 0xfffffffc707399ffeffd7febfebe380e070707399c66ccd666b32bfff0f87ffffffffffffffffffff000fffff8383e1f87fffffffffffff0f87c00001e07800000003cc000f1f8f8f8c663993329994cd4fffffffc000001fff0007ffc003000000038f8c663993329994cd4
  | 1, 5 => 0x70078ffffffe00700f807c03dfc0fff80000001ff8ffe7ff3ff3fff0e070707399ffeccd666b32be380f87c707399c66cfde7ef3effffffffc707000000ccd666800000000003838000000ffe7ff000000000003fffffe000fffffffffc000f07838383e1f87c0c6063023
  | 1, 6 => 0xe380e0707c7f99c66cfde7ef32bfc0ff87c000001ff8ff1ff8ffcefffff870000001ff8ff07f83fc21c7f1f8f8380603813021810c10000000007c7c000000f1878c000fff00003fffffe0000000000000000000007c7c1e0780f1878c3cc000000000000000000000000000
  | 1, 7 => 0x707399c66ccd666b32bfc0ffffc000001ff8ff07f83fc2ff8ff870000001ff8ff07f83fc2000000000003fffff0000003fffe380e0707073fffffccd666bffffff00003fffffffff000000000000000000000000000fffffffffffff0e0707c7f9fc7eccd666b32b
  | 1, 8 => 0x3fffc00000ffffffc00003f0007ffffffe00700f807c03d000f07838383e1f87ffe7ff3c33fff0f87c7c7c1e0780f1878c3ccfff0f87ffffc7e3f93f39f9cfdcfff0f87ffffffffff0f1878c3ccfff000007c7c1e0780000000000fff0f87c7c7c000000f1878c000
  | 1, 9 => 0xfffffffc007c01fff000078c003fc0ff800000001ff8ffffffffc2e380e073f3f3f9fe7ccd666b32be3800003f3f3f9fe70000000000e380e070707399c66ccd666b32b000f0783fffffff87ffffffffff000000038383e0000f0e7873c3000000003fffffffffffffffffff
  | 1, 10 => 0x38383e1f87000000000003f007fffffffe00700f807c03dfffff800000001ff8ff07f83fc2fc0ffffc000001ff8ff07f83fff00000003fffc00000fffffffffffc7fff8c000001ff8ff07f83fc2000f0783fffffffffffffffffff00000003fc03fe000fffff83ffc
  | 1, 11 => 0xfffffffc000000000ffffffffff000ffffc0000000000000000000fff0e0707073fffffccd666b32bfffffffc7c7c1e0783f39f9cfdce380e070707399c66fffffff32b00000003fffffe0070000000000e38ffffc707399c66ffffffffff0000e070000000000ccd666b32b
  | 1, 12 => 0xf1f8c000000000ffffffffff000f1f8c0000000003329994cd4000f07838f8fe7f9ff3ef9f7cf7fff00003fffffffff0000000000ff800000000001ff80000000000ffffff80000001ff8ff07f83fc2fff00003ffffffffffffffffffc000ffffffffffe007ffffffffff
  | 1, 13 => 0xe380e0707c7f9fc7ecfde7ef3effff0f87c7c7c1e0780f1878c3cc00000003fc03fe000ffffffffff0000e070000381c06ccd666b32bfffffffffffffe000fffffffffc000f0780000381c060000000000fc0ff870000001ff8ffd7febfebfff000000003fffff0000000000
  | 1, 14 => 0xfc0ff800000001ff8ffffffffff1c7f1f8f8f8c663990000000000fc0ff800000001ff8ff07f83fc2fc0fff80000001ff8ff07f83fc2fc000000000001ff80000000000fffffffc000001ff8ffffffffff000f0780000000000f0e7873c33e38fe7f0707399c66ccd666b32b
  | 1, 15 => 0xfff0e070707399c66ccd666b32bfff00000000000000000000000000000003fffffe007fff807fffd00000000000381c060000000000fff0e0707c7c1e0780c10608308fff0000000000000000000000001c7f07838f8c663993021810c10fffffffc03fc01fff0007ffc003
  | 2, 0 => 0xe38ffffc000000000fffffffffffc0ff800000001ff8ff07f83fc2fffffffffffffffffff07f83fc2ffff0783fffffffff00000000000000f87c0000000000f1878c3cc000000038383e1f87f0e7873c33e380e070707399c66fffffffffffff0f87c7c7c1e0780000000000
  | 2, 1 => 0x707000000ffd7fe8000fff0f87c0000000000000000000fffffffc7c7c1e078fffffffffffc0fff8c000001ff8ff2ff97fd6e38fe7f00000000000000000000fffffffc0003fffff000000000000000003fc03fe000fffffffffc000f07838383e1f87f0e7870000
  | 2, 2 => 0xffffffff8383e1fffffe7ff3ff3fff00003fffffffffffffffffff00000003fffffffff0000000000fff0f87c70739fc7eccd666b3ef000ffffc0000000000000003fff1c7f1f8f8f8c000003329994000000ffffc000000000fffffffffffffffffc7c7c1e0780f1878c3cc
  | 2, 3 => 0xf0783ffffe1f87f0e7873c33ffff07838383e1f87f0e7873c331c7f1f8c0000000000000000000ffffe7f3ffffffffffcf7e7bf3b000f0783f3f3e1f87fcf7e7bc33fff00000000381c06c0c606302300000003ffffe1f870000000000000f07838383e1f87f0e7873c33
  | 2, 4 => 0xfffffffc0000000000000000000fffffffffffffffffccd666b32bffffffffffffe1f87fffffffc33fff000038383e1f870000000000ffff0783ffffffffffffffffc33fff0e073ffffffffffffffff32bffffffffffff99c66fffffff32bfffffffff3f3f9fe7fcf7e7bf3b
  | 2, 5 => 0xfff00003fffffffffccd6668000e38fe7f38383e1f87f0e7873c33ffff07800000000000000000000fff00003ffffffffff0e7870000fffffffffffffffffffffffc000e38fe7f3fffff9fe7ffffffff3b1c7000038f8c663990000000000e38f0783f3f3f9fe7f0e7873c33
  | 2, 6 => 0xffffffffffffffffff0e7873c33
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff804036f6effffd5502a81540249f27939393e1f87f0e7873c33e381e0f0f0f399c66ccd666b32bfff80403fffffffff5542aa1540db66db6f6f6efedf8ffbffdfffc249f2793939341b07f0e7872833e381e0f0f0f399c66ccd666b32bfffffffe4a4a55205aabd55eabf
  | 0, 1 => 0x49224927fc03fe4a8fff8003ffcfc0ff8012524abff8ff07f83fc220812090909381c06c0c6063023249f27939393e1f87f0e7873c33fff80403fffffffff5542aa1540e381e0f0f0f311846ccd666a22bdb66db6ffffffedfafffffffffcffffffffffff55b57ffffffeabf
  | 0, 2 => 0xfffffffe4a4a55205aabd55eabf249804039393e1f87504282140000000001b5b5aadfa5542aa1540249924929293c1e07c0c6063023ffffffff6f6effffdffbffdffffdb6723906c6c1e078a5a52d297324980403b7b7ebfff5542aa15409244924bfffd00952ffffffc000
  | 0, 3 => 0x8201e0f0f0f100842ccd666a22b9244924bfffd00952ffffffc000b6dfb7dbffff41b57ffffffe8330007fbfc000000000aabd55eabfffffffffffffffffffffffffffffff804024a4a552050000000000ffffffffffff55b57ffffffeabf00040203939100902f0e7870000
  | 0, 4 => 0xfff80403fffffffff5542aa1540249f27930302e1f85f0a7853c33fff9e4f3fffffffffddd6eeb76b249f27929293c1e07e0e7073833db60d86c6c6c1e0780f1878c3cc9244924a4a48aa4a8aabd55d540249924939393e1f87d0c6863423249924900000012050000000003
  | 0, 5 => 0x7fbfdb5b5aadfaffffffffffe381e0f0f0f399c66ccd666b32bfbe7fbffffffffdfeffffffffff6dbb6db40002ff6ad0000003fffdb66db6ffffffedfafffffffffcb6dc964bffff41b57ffffffc000249f27939393e1f87f0e7873c3320812090909301806c0c6062023
  | 0, 6 => 0xdb60d86c6c6cbe4f80f1878d7cc49244a2793911e92af0e78703cc249924909093e1e87c0c6063423e381e0f0f0f399c66ccd666b32b249924909091012070040020003249f2793939341b07f0e7872833e3861b0cf0f399c66666b335994249f2792929341a07e0e7072833
  | 0, 7 => 0x82008040f0f100842ccd6668000fffffffffffffffffffffffffff92400003fffd009525542aa0000fffc964b6f6effffdffbffdd540249d26929293c1e07e0e70730231c7e1f0f0f0c663993329994cd4924369b7fffd009525542aa2abfe381e0f145463319c9994cca66b
  | 0, 8 => 0xdb66db6d6d6c3e1f83f39f9cfdcfffffffffffffffffffffffffffdb60d86dd9d9b4d825a5ad2d68c38e1389c9c9f87c1ec3ce1e70e7249924939393e1f87d0c6863423249f279226264b27da5a52d2973db64da6ffffd1e97affffffc3ccfbe7fbfe4a4a55004aabd55eabf
  | 0, 9 => 0xdb66db6e4a4a54000aabd55eabcffffffffdbdb55b07faffd7eabf249f2792020241205a0a5052833fff80403fffffffff5542aa1540e381e0f0606299c64cc9664b32b249f27939393e1f87f0e7873c33db6249276f6efedf8ffbaa83ffc2498dc6f9393e1f875a5ad2d68c
  | 0, 10 => 0xffff27936f6effffdf5a7ad3d73fff9e4f36f6effffddd96ecb76be3800000f0f399c664442221100fff9e4f24a4a55205889444a22bfffffc036f6effffdff07f83fc29244924bfffd00952ffffffc000fff804024a4a552050000000000fff80403fffffffff5542aa1540
  | 0, 11 => 0x41e07030300603813021810c10db60d86c68681c0600e1870c38cfc9ffc912524abffdff07f83fc3249d26939393e1f87f0e7873423fff9e4f3fffffffffddd6eeb76bfffffffefafbdde67eeff77fbbf6dba4d27fe03ff6adfff8003ffc9244924b6f6c00950ffbffdc000
  | 0, 12 => 0x249fb7db9393e1f87faffd7fc33249f27939393e1f87f0e7873c33fff9e4f2fafbdde67ccd666b32bdf7edf6f6f6c7e3f93f39f9cfdce79fe7f3f3f3f9fe7fcf7e7bf3bfc9fff932726ebffdffa7fd3ff3fbe1f8fcfcff9fc7ecfde7ef3efe381e0f0f0f399c66ccd666b32b
  | 0, 13 => 0xdb60d86c6c6c1e0780f1878c3cc9247fbfffffd00952ffffffeabffbe7fbffffffffdfefffffffffffdbffdb52526ffffdff07f83ffffff8dc6ffffffffff5f5afad7cce381e0f0d0d391c06c8d646b22bfff80403ffff55b575542aa0000ffffffffdbdbf5f87faffd7febf
  | 0, 14 => 0xfe4ffa4b6f6cabff8ffbffdffc2249c06039393e1f87f0e7871400c300c0606060180600c10608308f3c5f2fafafb99c66eeff77f32bdb600003fffffedfa5542aa1540fffffffefafbdde67eeff77fbbfe381e0f0404211004889444a22bffff2793ffffffffff5e7af3d73
  | 0, 15 => 0xa281a0d0f0f381c46ccd666b023fc9804032726ebffd5502a81540cb22c967fcf3feceafffe66bffc0007fbfdb5b5aadfaffffffffffff6ff86d6d6cbfff8ff1ff8ffceb6dfb7dbdbdbe1f87faffd7fc33ffffffffdbdbf5f87faffd7febf249f27939393c1f07f0e7873833
  | 1, 0 => 0x249f3f9f9393e1f87f2ef977cb7b6dc964bffffe1fd7ffffffd400b6dfb7da4a4a41205aabd55e833b6dfb7dbffffe1fd7fffffffc33db66db6ffe4bfe4a8fffd55fffc145e170b0f0c603913329994c1049264b27ff93fedaaffff873ffcff9ffff36766fbffdffb7fdbffb
  | 1, 1 => 0x249b25900002e16850000003c33fffc964bffff55b57ffffffc0009244924a4a4800000aabd55c0000000000090910000200400200001860180c0c0c0601803081840c4f3c5f2fbffff99d76fffffff32be381e0f1f5f7bbdfeddd6eeb76b00000000b0b188c624442221100
  | 1, 2 => 0xfffc964bfffffffffffffffd540249f27939393ebfaff0e7873d73e3812090f0f399c66c4c6263123fff80402fafbdde674442221100000369b40000000000000002abfdb624927fffffedfafffaaa3ffcdb62d96ffc6ffe4f8fff878fffcfff92493fffffffffd5c6ae3563
  | 1, 3 => 0x249f27939393e1f87f0e7873c3300049248000000000aabd55c000fc0ffbfd2524abff8ffbffdffff249f27939393e1f87f0e7873c33fbe1f8fcf8fb9dc66cede76f3af000003fc90910000200f807c03dfffffffedadbd5e07eaff57fabff3c5f2fbffff99d76fffffff32b
  | 1, 4 => 0xffffffffffffffffffffffffffffbe7fbfefafbddc66eeff77fbbfdb60d86dfdfdbedfa5f5afad7cc249fffff9393e1f87faffd7febf4920482400001e02800000003cc00061b0d0504221983329994cd4249db6d8000001205000555c003000000010504221981100880440
  | 1, 5 => 0x70070e9a99440030068034014fc0ffb912524abff8ffa7fd3ff3fff9e4f3fffffffffddd6eeb76be381f8fcf0f399c66cede76f3affffffffefafb55a47eeff77eabf9244924bfffd00952ffffffc00049224927fdb7fedfafffaaa3ffc249f27939393e1f87f0e7873c33
  | 1, 6 => 0xf3c1f0f8fcff99c76cfde7ef32bfc0ff86d2524abff8ff1ff8ffcefffffcf36f6effffdff97fcbfeb1c7e1f0f0b08643813229914c94924090486c6c000500f1878c000fff80403fffffffff5542aa15400000000024240a0780500280140249804020202412050000000000
  | 1, 7 => 0x20812090b0b389c66c4c6263123fc0ffbfd2524abff8ffbffdffffff8ff8f16566bbffcff97fcbfeb000000000000aa4a80000001540e381e0f0f0f3bbceeccd666b76bfffc964bfffffffffffffffd540000000000000000000000000000fbe1e0f0fcff9fc7ecdd66eb36b
  | 1, 8 => 0x1b5b5009525542aa00000360006cd8d914002005802c00cb6dfb7dbffffe1fd7fffffffc334920482424241e07805002803ccdb60d86d6d6c3e1f81f18f8c7ccfff8dc6ffffffffff5f5afad7ccdb6000006c6c1e0780500280140db60d86c6c6c140500f1878c28c
  | 1, 9 => 0xb6d9b4d8006c01255000078c003fc0ffa492524abff8ffbffdffc2e799e4f3f3f3f9fe7dcd6e6b72be7980403f3f3f9fe75442a21500e799e4f2f2f3d9e67ccd666b32bfffffffffffffffffffffffffff000603039393e0d82f0e7873c309244924bfffdaadfaffffffd540
  | 1, 10 => 0x249924939393e1f87d0c686342301b005b4909354007004002003dfffffe4b6f6effffdffbffdffc2fc0ff9b52524abff8ff07f83fff9244924bfffd00952ffffffc000fc7fff0f2f2cefff9ff2ff97fd6249f2793b7b7ebffff5e7af3d73db66db6fff6ffedf8fffffdfffc
  | 1, 11 => 0xfffffffe4a4a55205aabd55eabf0007fbfc000000000aabd55eabfefb9e4f0f0f3ffeefccd666b76bdb66db6c6c6c1e0782f3979cbdce385f2f8f0f399c66eeff77f32b000000009091000020040020000e387fbfcf0f399c66eeff77fbbf0001e0f0000000000889444a22b
  | 1, 12 => 0x61b0c000000000222911489400061b0c0000000002229114894249f27939797e3f9ff1e78f3c73fffedf6fffffffffffffffffffcff8800016566bbffc5502a81540ffffff936f6effffdffa7fd3ff3fffedf6fffffffffffffffffffc0007fbfc909100002aafd57eabf
  | 1, 13 => 0xe381e0f0f4f79bc7ecdd66eb36bdb64da6e6e6c1e078afbd7dc3cc49224927fc03fe4a8fff8003ffc2081e0f0909381c06c8d646b22bfffffffffffffffffffffffffff249f27929293c1e07e0e7073833fc0ff8f12524abff8ff97fcbfeb6db804000002ff6ad0000001540
  | 1, 14 => 0xfc0ff8012524abff8ff07f83fc21c7e1f0f0f0c663993329994cd4ff6ffb6f6f6effff8ffbffdfffefedfffdb6f6eebffdffbffdfff3fe4800036f6cabff85502a81540ffffffff6f6effffdffbffdffff00072390000000000a0a5052833e79fe7f2f2f3d9e67ecf767bb3b
  | 1, 15 => 0xfffdf6fafafbdde67eeff77f32bfffedf6e4a4a55205aabd55eabc49224927fc93fe4aafff8023ffc20812090909381c06c0c6063023db60c0606c6c1e0780d10688348fffc964a4a4a55205aabd55c0001c7e07030f0c663993121890c502499249001b401b570002aa0003
  | 2, 0 => 0xe387fbfc404211004aabd55eabffc9ffc032726ebffdff07f83fc2fffffffffffffffffffffffffffffff2793ffffffffff5e7af3d730000d86c0000000000a1850c28c000000019191a0d825042821400e381e0f0f0f399c66ccd666b32bdb60d86c6c6c1e0780f1878c3cc
  | 2, 1 => 0x9244924bfffd00952ffffffc000db60d86c4848140000a1850c28cdb67fbfc6c6c1e078afbd7debfffc0ffb0d2524abff8ff2ff97fd6e79fe7f2424251205a8b545aa3b6dbb6db40002ff6ad0000003fff4926db6ffc03fe4a8fffd55fffc249f27939393e1f87f0e7873c33
  | 2, 2 => 0xffffffffffffffffffffffffffffff80403fffffffff5542aa154000000001b5b5aadfa5542aa1540eba1e8f4f0f39fc6eccd666b3ef000369b40000000000000002abf1c7e1f0f0f0c4431133299948949247fbfe4a4800000aabd55eabffffffffe6e6e5f27dafbd7debff
  | 2, 3 => 0xb6df2793ffffe1fd7f5e7af3c33ffff2793dbdbf5f87f0e7873c331c7e1f0e0a08442012229114894ffffe7f3ffffffffffdf7efbf7ba69fa7d3f3f3e1fc7fcf7e7bc33fff92492dadbd5e07c0c6063023b6d80403ffffe1fd75542aa1400ffffffffdbdbf5f87faffd7febf
  | 2, 4 => 0x6dbb6db40002552050000002abfffffffffffffffffffffffffffffffffffffffff5fd7fffffffebffff80403dbdbf5f875042821400ffffb7dbffffffffffffffffd73fffdf6fbffffffffffffffff76bffffffffffffddf77fffffffbbffffffffffbfbfdfe7fefff7ffbf
  | 2, 5 => 0xfff88443fffffffffddd6ee9540e79fe7f3d3d3f1f87f8f7c7be3bffff27924a4a55205a0a5052833fffc0603ffffffffff5e7af1540ffffffffffffffffffffffffffff7dff7fbfffff9ff7ffffffff3b1c7804030f0c663991100880440e79f2793f3f3f9fe7f4e7a73d33
  | 2, 6 => 0xfffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 305 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 305 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 305 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 305 then wireAt i else 0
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
  | 5 => 1
  | 6 => 40
  | 7 => 595
  | 8 => 564
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4bcfe413
  | 6, 0 => 0xf899d916f7613781ecb684dfeb6bfed6eb1d2fece708c54ecd48434ec7ab16a9c6944936c51f4cbdc3131790af1da67ca981bb9aa21145c493dd151c8bc32a868ba3a6108419986880f2e5827dbc8b997ab9cdec6f121ff5692a8fce65ddb53165dbb6055d41966f58084c894fdbf01e4c3b639b3ef414d039a3bab134f8229734cca8f5327347112eaa76cf2c9e41a22a51eb0a19cd6be5145bde7d040e8880
  | 7, 0 => 0x166030cc165ad6cc163e723d160187df15fdcf3d15e2978214f5d95e14f279e514e9bf2214a271321447746a13b5581413594ab512f79db5129c4b0a12210860120d0f3e11d3ce4311cf74ed11a581a211279cb410fe772e10f54e0810c2f505108c632910516370103489f20fcaa5300f6354fd0e2613790ddda9c50d65691d0d54f9060cd582ae0cd0774b0cbe7aec0c7b0d790bb3ce1c0b9cd77b0b6c7e5f0b20270b0a40b7300a35e04f091783d608ff05a50822003c07b3f6a507ab2e39076ca8b50706b2c4061fa530060a6a3f04bc7839048598db0380f97502ebf61a02871b6b0283078001f2ab5901dfc60501d9bbc600ddacaa00a604fb0076f4bb
  | 7, 1 => 0x338d823f33153461328181fc3272b14031bea39230f6cd0c30be6335309d2c213056d5992db8c1c32d993d4d2d83afd32d2626e52c70379f2b743f682b03ffa72acc7b582a9d141729e3487529689b07291c79c229118cb728e734462891e9e2282ee324260f2fa52608a2b82537a1b924142e3323f4142323daaaca23ca3ab323981680232b6c8c22ee679722bcc22e22290fc92207f90621067ec52102985820a9d5a3208cfc252065e201204044351f5c86281df8bd821dd37b561caf01861c4c32e51c0c404f1bbca6341a44a1e41a171147199e9be8198ad642197e5511193f3be6193520121931313f183977af1838238b1815c0da17edc1b716954539
  | 7, 2 => 0x56b3e7e0567d76b85547e0d554ab2a7e548979ee52a1ccf65235187251636fae512fad3351133db9504aecc94f573a814ddd2f934dac8f334d324cba4ca2adc54c940c4e4c83a5fa4c0a60d84bbd02394b6078354b0369744a5d6f9e49dd75b749640b984954430848ac8947485aadf0481ce81547c2e0ae46aed44446a7880d4552b78d44639afc446036eb4410c26543f8f180434ce78d43442cca428bfec1425765cf421dfd1941a33217407589db4049882c3e55da543d7fd1de3caadeff3c766e513b8dcaae3ad9ebf83a292a32390150a338b4604b37bea533376dc58936c340c736c2c610360e644d35d2ac5935b2700635758123347febe23407c4b8
  | 7, 3 => 0x70c4adda709d65f4708c04e07043eebd6f9c2aad6f63ad416f4873c36e80cff66e295eb96df22b9e6da735336d9071996d57cf6b6cd624db6cc6d0be6bc0e7d96b3c4b4b6b34f9f16af5956d6a8fa54c69a0eef0695656b36938c578689eb5406889e073688690d168372466675bbe4b674794956714e3fa65d8a34864e7d4c56441105163e0daa362fb681962fa3f2962aa45776237f4036234db2461395c1d610412056040b3cf603392ad5ed797795e4210795e334fa95e0501665d4d318a5d2738d75c1482955becf1e45b5bdba75af9d14a5a9d9cf05a38e50759cead1059b96e7759b50b9858a93d40588dd5fc58344fd156ef226256eacb8856b5173b
  | 7, 4 => 0x8cd57b3f8c5bedf68b7973b78b00c48f8a6c67b38a6a400689e600068946cc80884b6cde881bae0987ef607b878f1fd9875bae168739ef8785c77d6f8584434b85614da485325e8684a676058494ef1284948c63848f91948447fd4b8327345182f8317e817ed1328159c9f07fe956f87fbddd567f98ff3b7f7740317edf79a77ed72b9e7ebd748f7dd0fff87db1a8297d9276cb7d6d98b07d6c15fc7d421f0e7cffcfc07cf509eb7cce3c387c27f26a7b8cba627b4e07a07b22469478737d31786ac26e776d562d77353d2377280914758401bd7567283f74422f0a74371f617431651f73fcdb2e73b36465729d2add71e03f347136584b710157bd70e66c69
  | 7, 5 => 0xa816a15ca71f529ca71a47eba639e012a5034202a4c8726fa460e4d3a3e2ffe5a38b0130a322f90aa2d4b0bba2c7493fa17419bfa11191f4a0aa0458a0774b05a02c1f6a9fd8f32a9f52fa8e9f06181f9ee672889dbfc3e49d2794039cfc1a619cf143809cbc98229c8253ef9afabf3e9a8f70539a3e7239993a63059907b19898dc15f198d1428798933cd396331f0395ccbce5946084ed9426e9d694237a7593e0eb75937bc7e493328efd92857c2b927c3e88927ba4239181ceca911ba78c904a57059041c92b90255e5b8ff1716e8f553fb28f01ead58ef542b48ec4c75f8eac1c1c8e8e00558e51afca8e4d7ea48dc0145e8d6c3d408d6196138d5841f3
  | 7, 6 => 0xc374aec6c30144a4c244f79fc22e55eac205c286c18604b2c15eef32c1275bc5bfe513cebf6e1062beecec35bebb03bdbea80c7dbe31eb63bdd59133bdbbc94abdb64b1ebd8f8998bc21c0afbbccefe8bb0da5e8b9094b65b8b98b46b88b3d03b8160f6db7d46b43b7d36d27b6960dfbb6925245b6859de4b6410378b62d2f2fb5f12616b55bb435b4e472fab4d51c25b40281c5b3f92fb7b398956eb33107d2b2df2d80b2d83dcdb2cebd69b2ba8b6eb1bad7c1b12d927fb0cee992b0b35006b0931682b076beafb03607c1afe2b6a0afab6cc1ae780965ae59e497abc2afbbabc06816ab405b92a9b67a8ea9963949a8fa0a2da8be96eda88629eca832cad0
  | 7, 7 => 0xdefa8b5eded9db51debad3e1de98d7abdd8dea65dd596074dd17f907db8b2296db8828b0db57c61adaf427ebdaeafa2fda9c6c3ad969bdaed8c49050d75477d5d6b454b1d69e9c4fd672b411d633f60ad61abb1cd5fe0f03d5d00441d4faffb6d40d082cd39c51fed2fd7436d1b788efd19027c3d0a00e0cd0776c40d02833bacff89383cf394796cf007eb0ced2b277ce492ddfce48aed4ce143b7dcd3d5fe9ccf611f9ccd5d24dccab5ddbcc478247cc0feb65cb82671bcb66181bca9d12e7ca8fad5ec9acf649c973ae9ec92fcd1bc8c84686c8af9a56c8adbffac56630fac555c0e3c515e0e9c4ffd09cc45af3f8c4272a8dc4009111c3b495f9c388a574
  | 7, 8 => 0xf9fde3c6f95e3bc4f94dc031f93f3d9ef874c9fbf8652d4af8230059f7aedcd5f766e720f64e45d9f5ef30d3f5c732fdf59009adf4d3bca8f4d1d519f3e51129f3cf99bdf3c09ea2f342bbfbf1814993f0cb14e4efd02737ef47096bef189e53eefdf988ee75bcc7ee0f2c2aedc9b982edb1d2a7ed0bb7c8ed027a25ebfd0ee6ead7139aeab159a1eaab99f8ea86bbddea43a18aea0887d8e9d1beefe9a62eb9e8c6abf0e8bdf12de8b96856e7a3386ae668c321e5ef4e3ee58477b0e51bf545e4f07ba3e4cb9d88e441dd62e3d5c774e2ea49c8e28da6f1e2326e0de1e899f6e0f8803fe0943642dfc27458dfb3e33cdf3f092bdf358e02df2f56a6df1ac800
  | 7, 9 => 0xff95e93fff487173ff3f7254fdc5db20fd9c6aa0fd5aec58fc72c2dbfc558119fc09642efb97cd91fb7b65c8fb7822e1fb65bd50fb4daf6afb44f4a7fb303ff5fab25b07fa76bac0f9ff19d6
  | 8, 0 => 0x1f233dd11da0ad9c1d2594431c429a3b1bfa5e071b23c1681aea0a4d1ac0a6871a69146e19cec221191da05119056fde18d249fc17beeb92168f19c1165c071915ecdf7b15dc6f6415d17287143b447a13d5d671137f559c136fccfe134c04e3127e084312034bf411aa665d11a74fbc11337061107bd7e21046f544100673930fe2df3e0f0eb80d0f011b9a0ebc67fb0dd52f760cd5cba30caa3b6d0a944c7d0a7c280e0a7b81a90a1fa6d609d68ccf08f35af208acfdab0833f081072f7f9a069910f8068a02260636a78e05dedabf053879fc03dfc76103b7b653039fa6b5025d084f02364b0c01dbcf080151f42a0149a9e5011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x40c7e707404f1c0b3f9d84e73ef803273edd560d3ed6458a3ea9d6383e95daab3d6e44253cc69ad73c98140b3c6a999e3b256fed3ad1ad2e3ac240543a5d6d8d3958a0f338e1339038b598033828b640378e462f37839df33674907336703f89360b263135d682b235d1d61335a992d93532c1373415ef49329b60fb326090e2321af59831a90883316461b0315793512ee480802dbc729b2d8692982c70379f2c1b908a2b7606152b6edaf12aa02e0c29d9da5e29c14690299e18fb292cd5a0281f54352629e4ba25050bbd24ebbc0224582c842406283b22a83ace22081eaf21fceae3210bef7d20d53b2f20d44a15209f6777207588741fb13e821f598dcd
  | 8, 2 => 0x5b642e405b104e755b03cc9f5abc8ed05aaf228358d3deb9586cdc5d5852fa175843cc1456cab36256b3b5c655eec6f4554b873754faa4b6548865cf545cd59953f686ff53af9a6d53a138d553064a7252f4ce4052c743405288adbf51e8ca485146eedb50a5f51e4fd860234fb656414fa6d10e4f2eb7bd4f23b3f54ef8d9b44dc8e0544db846f84d654bd94d3988b54d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b68370a4999d4f84982a83a48812873485d335647e2139747b97a1f460f7327451c491b4518904744fac76444bce07c4464ac9d44474d2343baff444273a13c426ce2424210a9cf41ce8a67416b83fa4162137641063c87
  | 8, 3 => 0x759e0618758352767579939175460ab47506df3b748f851c7433b9e773fcdb2e73f5bfea73f2d57473ce2ab67238ba20723112c2716e180b712eded3712464306ffad12e6fefbffa6fe334a96fdeeb236efb5b9c6e9f6f316ddf9bf86d7021b16d0443e06c7230226bdfc9916ba28d866b6945db6aad1ab569a020e96905f1de687be4eb67fd978d67c38335670c27f96684927765a9e55465a3f96a658d4dec650d018564fe0ced63edca6b63e0daa36379968f63794d076360efc362c0d36d628e8b8f623d59bb61aab76f615fcb71613a5556611f4c9560e283725faa0f485f0070025ed814615e76f40d5e10b92b5d9313835d17af7e5c99a7b05c09abb4
  | 8, 4 => 0x8e7323a88e6174548dec59b18d7d2b808cf9d90f8cf5db518ca131358c7642ed8c564a1f8bfe1f158bd5dd3d8bbd1c568abc432d8a4c21108a31c075896abc1d891d8b73887fc317884553b4873abcfc873a781286ef7c7886ca8c498679d8ee863e8dca86391e878552cf1784a4eb09848e733984833e2e84554d6184515c6283f51b858379858d82912c53825ef9ea81a96b4a81825f16811449ba8059a2527f4e6f717f3218677ee8f9c37e66cd0b7e439ce07df89e587be224367b71e4607b4f81ea7b0410d47ae5581c7a72d5957a4a86af79eed83c79eac4a4796de2c778cb407b78684b4e781bbe8877039448768099a4765d240675ae762f75a33844
  | 8, 5 => 0xad2b887fac857047ac0707d9ac040c56ac03c689ab95f49fab8d39dcab2c30bbaa8f5ebaaa7a4ec3aa3c91dea9dcb0daa9a9ef92a9167427a7d6ccb2a7451c10a6ccf1cda6c36e48a69ea38aa6762c30a58c2264a54897d8a408e3d7a3bc95ada390573ea22ad984a1f93924a0cdf1f5a0580e3aa01ea3699fdffdca9e6b37349e57715f9e3da5289d99e6009d7dd3be9d5b548d9d4346a79d36e4da9cf9dcd99cc887c49bab54569b53d3019b2729919a6fb15599f3538199a889eb9980045f99547429980b9786971b78fa971576b395cf9faa95ccbce595beaa36948ea47793ef512a93676f2d92e93b1e92e0a5cc92b76c1d916cbbed904481bd8f7e85b7
  | 8, 6 => 0xccaea0ebcbf453a8caff024acad798a1ca247a61c9819739c88e04d1c749d4ecc6d1527ac6b2f67dc666052ec5abd254c567de5cc401c7bcc397ce49c31a71ffc28895cfc2838668c25b793ec24ca125c24a4dcbc249bed2c217ba22c1a17268c1905420c16ff612c0b1d38bc05ae385c01f313fbf932072bf604b5fbf258e37bf203be4bed389eebe9151c1bceb6dddbc7ca9c1bc493651bbe65413bb73ec4eba7e2584ba5dd02cba304ae5b94a71c2b8c5c946b87c35b6b7f3667ab6e81122b63c66bbb54ee1f2b5416367b3f98d29b36f1e86b359fd8cb3294770b2eae545b2840b19b270e6dfb1c03c6db1b9b89cb0ba412eaec60e88ae13f666ad8c860f
  | 8, 7 => 0xe7a23e5ee7919837e7484ecae6666fb2e6593239e646e807e60659a2e5fab53be5427ecae4fa4eb6e4ee52bee45009ede402520ce3db6be9e3d5c774e3c3ef0ae2b31bb3e2699555e1daa23be1b418c1e04b7191dff6d8e6dfed4645dfdc66f4df632782df14aed6ded08536dde4342cdcdb46dbdccf8335dc73032bdb9cc1d4db1f1e4fdadfddefda67937ed9ce1a0cd92f797bd8bf007fd8a178c2d85ec19bd76b586dd744e4e4d6d9413cd5a17579d5489e97d4f91132d46d5c29d4029aa7d382f9b6d30a7f3cd2ef6187d2ef3c3dd2e7ae7fd220727dd12c9509d0a58c92d0a04b2ccfb0dd63cfa4cb5dcf7e006acf539ec1cf2bfc21ce791111cd087d4b
  | 8, 8 => 0xff4ee851fea82cddfe1aa226fe02d276fdcbb131fdae81a5fc481500fbb7c077fba4bd59fb8c9ad2fb7f6cb6faea3f8cf9305a69f7e6f7f4f7705476f6d70d67f6ba45b7f6b1a46cf6318ff3f5d284e5f589f083f50052a3f4ea3e47f4d53b27f4d26aa8f4a87c20f4063ffcf4062968f3daafc6f3b5d1abf3481209f2d80fa1f284aa95f2721ab8f2301733f1551f9cf0cb414af09436cef08bbb4af023cf4bef56e089ef463ff4ee4e9137edc22ff3ed77f201ed560f72eb6e52dfeaff2f45ea6b2033e9c11186e806ea68e7ab06f8
  | 9, 0 => 0xfbb07c3ff1b3c92fd54d50f2b777c4cfac905a35a71f529c9222e77085e9baae6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe4227957f715d5932112859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x651c4354c9400
  | 6, 0 => 0x400710d5324c0000e21aa64980000000000000100308802026000010104038c0000e01aa6498000000000c9103002386a992600000000000000800001b04a902001194104030000238628806000007904100c00000000000001001046010530000308802026000005904100c000000000000010000036095204000b80ca286000071119050c0000c0208829800001a41040300001928208060000650d5324c0000e01aa64980001c0354c9300003886a99260000000d925481000e22320a1800004046041300
  | 6, 1 => 0x40017019450c1000000000000100000000c9103002088a8806000017019450c0000e018a821800004041105300
  | 7, 0 => 0x8208040000000024348000000000648818000000000003000004a824408000004004880000000000000180000464d420000000000000060000000000004000001c03100000000000000300000000000020000000310410000022a0b10000000610d520400000c022a400000000004840000000b00a9020000000000003000000000000600000c510080000000000000280000150402040000007024408000001a10081000000b00a902000000000000000000c222a408000000000000c00000a8201000000000016100
  | 7, 1 => 0x102440000000000000140000000000008000060105200000006a992400000000000000400002304a90200000058c9200000008a82c40800001804548100000000000000000060055204000000000000a000000000000c0000080829000000000000003000000700c400000000000000c000012a03102000004040e200000000000000a000005410081000001aa6490000000451152000000064a1a400000018440480000003008a90000000000c9103000000000000a00001844048000000000000008000005840200
  | 7, 2 => 0x6000000232480000002088290000000350d52000000007024400000001a324800000000407102000000010c10400000c220240800001804548100000000000028000041040200000008680c40000001144548100000000000018000000000001000004c9a8400000004004881000000000000080000401012000000064824400000011901880000002288a900000000000000400000c082c40000000c030480000000000000000000600c5200000000000000600000000000140000000000008000046414200
  | 7, 3 => 0x700c40800000d4354810000002407102000000000000300000ca192400000000000000000000040910000000000000030000080824400000000000000c00002306a900000000584020000000000000060000000000000000012a0b1020000000000000000000b080408000010040481000002288a90200000000000000000000000000000000e41480000000240310000000600c5204000000000000a000000000000c00000000000080000008c9200000000d1924000000000000000000002c07100000004100e200
  | 7, 4 => 0x200000c0324800000000403102000003250c200000000b01c4000000040324800000022a2010200000058122000000060192400000000000000c0000000000008000000000003000000712a408000000032440c0000000000018000000000003000000000000200000000000040000000648818000000012100000000b21a400000000000000400001920310000000151042000000003080408000018c454800000022a2010000000600d5200000006480c40000000000000000000000000008000000806200
  | 7, 5 => 0xc222a400000000004840000000000000280000000000050000000000006000005935080000000800710000000058c9200000008c828400000000000000400000000000280000058c920000000000000060000016008800000002c071020000000000003000000000000200001150388000000000000000000000012100000006498840000000140548000000232649000000000000005000008220a40000000c93108000000000000008000000000005000000c80c40000001050488000000000000000000000000005
  | 7, 6 => 0x64a18400000000000000000000000000280000164d4204000000b024400000000000000c000019286100000000000000000000000000020000000000014000002c031000000000000000000004c9884000000000000004000002c01102000000000000300000000000060000000000004000018a621020000005015204000002c02a400000009904881000002300a9000000010095204000008a81c408000000000000c0000000000000000000000003000000000000200000194508000000000000008000000000005
  | 7, 7 => 0x20000189430800000002c03102000002540e204000002001c408000000000000c00000000b0800000000000000000000000000200000000000000000000000018000000000003000006482c400000010445480000000000000280000460c920000000c282c4000000115048800000018a621000000000000001000000102c400000011901880000000000000080000000000050000000000006000000000001400000344a902000001010d200000000ca28408000018435480000000a8201000000000000001
  | 7, 8 => 0x60000114454800000001c8690000000100c92000000000000002000000000000c0000300629000000000000001000002c004400000000000001400000044a9020000005806200000002001c40800000c53108100000000000008000032412200000008a8244080000184354810000000000000800000000000500000c22024000000180454800000030264900000004350c2000000000000000000000004840000001320a1020000036095204000000000000a000018035481000000a82a9000000010012200
  | 7, 9 => 0x6000000000001400000000000180000000000050000000000006000000232480000000326a10000000068c9200000000000000a000000000001400001a86a9000000000000005000000901c40000000000000140000230209000000000000001000000700c408000000000000400000b00910000000601052000000000000002000010d430810000030a4a9020000000000001000000000000a000009935080000000a82a9020000006840200000002019240000000401048000000200809000000000000000
  | 7, 10 => 0x192206000000000000400001326010000000038c9200000000002c200000018d058800000001c649000000041040200000006498840000000000000140000032031000000000000003000000101c400000011825481000002088290000000600552000000062880408000001a1008100000000000008000010041204000004a80c4080000000038410000012a091020000000000001000000000000600000061008000000000000028000010012204000004c82440800000000000140000000000018000016002204
  | 7, 11 => 0x2000000000000000000000000080000464d4200000000700c40000000000000100000192809000000000000005000000c80c408000000032440c000000407102000000000000200000c00aa4080000002048800000000480900000000000000500000000000020000000000004000018a20100000000580e204000000308040800000000000100000000000008000000000001000006480c400000010d430800000021a0910000000264d4204000000000000600000193508100000004031000000041040204
  | 7, 12 => 0x2000000e01881000001920910000000000000050000060182400000000032440c000001c031000000040406200000000b00440000000c9048800000020801100000000000000100000000000060000002048800000030082900000000480e2040000064988400000000000000c00000280a90000000000000000000062880408000000000000400000000000080000354c92000000000000000000004041080000001aa6490000000300c9200000004a82c408000000000000c000032a649000000005840200
  | 7, 13 => 0x4c9884000000000000014000000000002800003649520400000c802c400000000204881000000008a0800000060105204000000000000200000000000040000000000010000000000000000000b01c400000000000000c00002326a10000000411052000000000000006000000000001400000328a1000000032505200000008208040000000401048100000000000008000005840204000000120a400000005935080000000000000180000058c9200000008c9a840800001043248000000000000010000045495204
  | 7, 14 => 0x14000002c0710200000614c92000000000000002000000000000400002088290200000058022000000000000006000001640480000003088090000000610d5200000002012a408000000000000400002082010200000019052000000000000002000000e324800000019286100000000000000500000c622a400000000000000400002322010000000058062000000003208400000000000000400001322a10200000300c1204000002002c400000000000000c000000c091000000000000004
  | 7, 15 => 0xb2084000000000000014000000000001800000000000500000c882c40000000160488000000312861000000000000005000008a80440000000000000100000000000018000000000003000000b01c400000010d4308000000000000020000010095204000000b192400000010040480000000000000280000150552000000062a08400000018c4548100000312861000000000000003000000900c4080000000000014000002c01100000000000000000000c622a400000018035480000001806090200000314c4200
  | 7, 16 => 0x2000001a25481000000000000080000000000010000000000006000000000001400002320a10000000000000010000001192400000011500881000003088a90000000068c9200000000000000a000000000000c000002c03100000000684020000000201924000000040104800000002c82900000000000e104000000c80c40000000c032480000000b001100000006311520400000c01aa408000000000000c0000000000018000000000004000008a99240000000000000140000000000028000000000001
  | 7, 17 => 0x6000000032440c000002c091000000046495204000004ca284080000019018800000000000000800000080e2000000000000002000018015480000003088a9020000016015200000000000000a000000000001400002302a9000000041040200000000000000600000061008000000032031020000061115200000000d208400000018125481000000000000200000064d420000000000000000000095038810000022a03100000002540e204000000b024408000000000000c0000080071000000046414200
  | 7, 18 => 0x3841000000044a9020000000000001000004c980400000000000001400000800710200000460c5200000008c82840800000000000040000000000018000000000000000008c80c400000000e3248000000192031000000045406204000002020240000000000000040000000000028000000000000
  | 8, 0 => 0x12a20800000000000040000000608800000000000005000000000000600000003044000000000000008000000000005000000000000a00000000384000000000090820000000000000000000000000200000004144000000000030820000000006104000000000000200000001004100000000860800000000000000000000000000600000000000140000000000000000000012104000000008020800000000000140000000000028000000041100000000008020000000000484100000000010800000000000001
  | 8, 1 => 0x8000000010040000000004a8820000000040100000000000000200000000000000000000000020000000104104000000002420000000000384000000000000028000000105104000000001c20800000000384000000000860820000000000000000000002c200000000041040000000000a8800000000012100000000000000a00000004004000000000000008000000000003000000000420800000003144100000000208820000000054100000000000000800000000584000000000030800000000012104
  | 8, 2 => 0x200000000000040000000628820000000000004000000000420000000000084000000000000018000000000000000000000000200000003044100000000000020000000040100000000008020000000000000040000000070820000000012100000000000000600000000544100000000030820000000000003000000021a200000000040040000000000000000000000d4100000000002a208000000031440000000000b0800000000016104000000000c208000000025441000000000000280000000c1104
  | 8, 3 => 0x6000000003840000000004a8820000000000003000000012a208000000010040000000000b08200000000000000000000202200000000041040000000006488000000000951040000000024200000000000000c00000002088200000000000000000000000008000000000840000000000b080000000000e100000000000000800000000484100000000000000000000012100000000002c20000000003104000000000000028000000000004000000012a208000000003840000000006488000000000d4104
  | 8, 4 => 0x12a208000000035440000000000000200000000c91000000000208208000000003840000000002088000000000021000000000180200000000004841000000000308000000000000030000000004200000000003841000000000b082000000009510400000000a8200000000005440000000008a08000000000000030000000000000000000000000c00000000000080000000401000000000000002000000000841000000000000280000001051040000000000002000000001840000000004a8820000000000003
  | 8, 5 => 0x802000000000058400000000000002800000000e100000000000000200000000584000000000010800000000000003000000000000a000000000001400000000a0800000000000003000000001c200000000001841000000000a0800000000000001000000000000a00000000000140000000000028000000002104000000022a20000000000484000000000620800000000000005000000000000a000000000000c00000008a8800000000002104000000019220000000001004100000000010800000000115104
  | 8, 6 => 0x600000000000000000000010820000000014104000000008220000000000000100000000070820000000006104000000002c20000000000000000000000200820000000000000000000000000200000000000000000000648800000000000003000000008020800000000184100000000030800000000000004000000000000a000000000000400000000000180000000021000000000024200000000035041000000000308000000000d5104000000000000600000004504000000000000008000000006100
  | 8, 7 => 0x208200000000000001000000000308000000000951040000000000008000000000000c0000000608800000000012100000000000000200000000084100000000000018000000055100000000000c2000000000008410000000000002800000000000500000000042080000000310410000000000000000000000000000000000042080000000058410000000082880000000011410400000000802080000000000014000000001080000000000e100000000021820000000003144000000000070820000000000001
  | 8, 8 => 0xc208000000003841000000002a882000000005410000000000000080000000018410000000080880000000000210400000000242080000000058410000000080880000000000610000000000aa200000000000000c00000000b082000000000e104000000002c20000000000544000000000000000000000002104000000000c208000000000000400000008088200000000121000000000080208000000000001400000000b08000000001011000000000000002000000000000400000000b0800000000015104
  | 8, 9 => 0x192200000000000000c0000000620820000000000001000000000c208000000000001400000000000080000000000050000000000006000000000001400000000b08000000000000030000000004200000000000001400000000b08000000000401000000000182200000000005841000000006488000000000d4100000000022820800000003004100000000000018000000006104000000018a20000000003244000000000000018000000054104000000000420000000003004000000000090820000000000003
  | 8, 10 => 0x5041000000000b0820000000012100000000001c20000000000184000000000648800000000040104000000000000200000000084000000000000018000000016104000000000000800000001544100000000000000000000002100000000000000200000000584000000000868820000000006100000000000000600000000584000000000000020000000000003000000002c2080000000100400000000000000000000000610400000000a8208000000040441000000000b0800000000000001
  | 8, 11 => 0x420800000000584100000000030800000000000001000000000420800000003244000000000000020000000000003000000000000a0000000324400000000020082000000000e1000000000080200000000000001400000000108200000000121000000000218208000000000840000000000b0820000000040100000000000000600000000000100000000200800000000000005000000000c200000000004841000000008208000000000c4104000000002420000000000584100000000070800000000000000
  | 8, 12 => 0x60000000400400000000009080000000000e1000000000000002000000000000000000000a0800000000000004000000001c200000000001841000000002008000000000061000000000000006000000001841000000006a8800000000016100000000022a20800000000000140000000000028000000040100000000001c208000000000001000000008608200000000d5100000000020020800000000484100000000000018000000016104000000002c200000000000000c0000000000000000000040104
  | 8, 13 => 0x1004100000000800820000000000004000000000000a00000001004100000000090800000000000005000000019220000000000384100000000200800000000016100000000012a208000000003841000000000908200000000021000000000000000000000000000c00000000000280000000000050000000228200000000010041000000004a8820000000000001000000000000a00000001004100000000070820000000014100000000001c2000000000000010000000082082000000010d100
  | 8, 14 => 0x1802080000000100410000000009080000000000000300000000242000000000038410000000000002000000000000000000000aa20000000004144000000000010800000000006100000000012a20800000001004100000000820800000000016104000000002c20000000003244000000000010820000000016100000000000000a0000000048410000000000000000000000e1000000000000000000000000000c000000000000000000010d104000000000420000000004004100000000200820000000006100
  | 8, 15 => 0x1a8200000000015040000000000000080000000c51000000000180200000000040440000000008608000000000c9100000000008020000000004544000000000070820000000002100000000000000a000000005841000000000708200000000c91000000000024208000000003841000000000308000000000000040000000000006000000003841000000004a8820000000000004000000002420800000001004000000000090800000000000005000000001c200000000000000c0000000828800000000012100
  | 8, 16 => 0x1c2000000000018410000000007080000000000000300000000aa208000000000841000000002008000000000000030000000000002000000000000c000000003080000000010d1000000000180208000000000000400000008a882000000000e1040000000000000000000000001400000000108000000000000030000000024200000000005840000000006a882000000011510000000001922000000000310400000000007082000000000000500000000000060000000008400000000064880000000010d100
  | 8, 17 => 0xa000000004841000000008a8820000000000001000000000c2000000000310410000000003080000000000e1000000000080208000000004840000000000b08000000000000050000000000008000000004840000000000908200000000061000000000000008000000030041000000002008000000000d5104
  | 9, 0 => 0x20000000000004000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000020000000000004000000000000800000000000100000000000020000000000000000000000000800000000000000000000000020000000000004000000000000000000000000000000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 571 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 571 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 406 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 406 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282362880302173040224454314301587456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105065__k11_aux

theorem PEqualNP.Outside.V_meta_105065__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302173040224454314301587456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302173040224454314301587456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105065__k11_aux.upper, PEqualNP.Outside.V_meta_105065__k11_aux.lower⟩
