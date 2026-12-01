import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95950__k11_aux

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
def goal_63 : Nat := 0x555377707777777055537770777777705553777077777770555377707777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x777577707775777077777770777777707775777077757770777777707777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x777077757775777377737777777777707770777577757773777377777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5550fff0fff5fff0555ffff0fffffff05550fff0fff5fff0555ffff0fffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x555077707775777055537770777777705550777077757770555377707777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (46, 14), (19, 17), (49, 17), (19, 18), (28, 20), (23, 21), (29, 21), (53, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (57, 25), (27, 26), (30, 26), (35, 33), (49, 33), (35, 34), (39, 37), (53, 37), (39, 38), (46, 38), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (60, 44), (47, 45), (61, 45), (49, 48), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 15, 30, 46, 19, 49, 19, 28, 23, 29, 53, 23, 30, 28, 27, 29, 57, 27, 30, 35, 49, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 60, 47, 61, 49, 51, 53, 60, 55, 62, 57, 60, 59, 62]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 17, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 25, 26, 26, 33, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44, 45, 45, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 6
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0342c9be92573f0b8beb173a27aa65a773c55cc26fd1cde
  | 6, 0 => 0xee12c54dd43a869fb749d50ab03b1c5fa27aa65a69904ec93e51fe3b0b486ca2
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fffffffffff000000005555555555555555ffff0000ffff0000f000f000f000f000ccccccccccccccccaaaaaaaaaaaaaaaa00000000ffffffff
  | 0, 1 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00f0f0f0f0f0f0f0f033333333333333330000ffff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x643195632185642175643215643255432105
  | 6, 0, 0 => 0x4ba210664b21c664ba1966ba2186064321564ba21664ba25664a3216
  | 7, 0, 0 => 0x64ba216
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
  | 0, 0 => 0x55c1dfb4d703fffffff9042800aa0e204308c40ffe8897fff540aa3e204b28fc0cc9776e595ebf55f1dfbcf73bf0000006fbd7ff
  | 0, 1 => 0x50c1c3b407033fa3fe07f28ff0af3e3c4bf8fcc3368891a6a1400017768000abf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc3ffffff03fffffff8000000ffcf32638ce6affc0007fff000003c000000fc0cc83326184e2a0030cd9c731950000007ffffff
  | 0, 1 => 0xf0c3c3fe07033f03fc07e00ff00f3c3c01f8fcc337ccd9e7b1d5003fff8000fff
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (83, 82), (92, 84), (87, 85), (93, 85), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 77, 15, 30, 19, 19, 28, 23, 29, 23, 30, 28, 27, 29, 27, 30, 67, 67, 71, 77, 71, 75, 77, 75, 77, 92, 79, 94, 83, 83, 92, 87, 93, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 22, 22, 24, 25, 25, 26, 26, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 81, 82, 84, 85, 85, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa8f152e
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0ffff000000000000ffff0000f000f00000000000f000f000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd4fe8fd4ff0afcf5cafcfccfffa00fff940ad4f48ad4fc0d6bcb7d6bcbf73b5ff73b7bfffffff000200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe0f80ff007cf1c07cfccfff000fff000000f00000fc0c62c92c62c2a31906d319395ffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (77, 13), (15, 14), (46, 14), (35, 33), (35, 34), (39, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (108, 44), (47, 45), (109, 45), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (108, 76), (79, 78), (110, 78), (99, 97), (99, 98), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 77, 15, 46, 35, 35, 39, 39, 46, 43, 43, 46, 46, 108, 47, 109, 67, 67, 71, 77, 71, 75, 77, 75, 77, 108, 79, 110, 99, 99, 108, 103, 109, 103, 110, 108, 107, 109, 107, 110]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 14, 14, 33, 34, 37, 38, 38, 41, 42, 42, 44, 44, 45, 45, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 97, 98, 100, 101, 101, 102, 102, 104, 105, 105, 106, 106]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7dd88e6e
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0ffff000000000000ffff00000000f0000000f0000000f0000000f000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f53fa3fc3f0afcf5cf9cf33ffe803ffe00ad4f48f90f035af2dd7ff7f73b5ffc6f7fffffffe80080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f83f83f007cf1cf1cf33ffc003ffc00000f00f00f0318b24836b2a31906dc25357fffffc00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 12), (29, 13), (77, 13), (49, 17), (28, 20), (29, 21), (53, 21), (28, 24), (29, 25), (57, 25), (49, 33), (53, 37), (57, 41), (60, 44), (108, 44), (61, 45), (109, 45), (49, 48), (53, 52), (60, 52), (57, 56), (60, 56), (77, 69), (77, 73), (77, 76), (92, 76), (108, 76), (113, 81), (92, 84), (93, 85), (117, 85), (92, 88), (93, 89), (121, 89), (113, 97), (108, 100), (109, 101), (117, 101), (108, 104), (109, 105), (121, 105), (113, 112), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [28, 29, 77, 49, 28, 29, 53, 28, 29, 57, 49, 53, 57, 60, 108, 61, 109, 49, 53, 60, 57, 60, 77, 77, 77, 92, 108, 113, 92, 93, 117, 92, 93, 121, 113, 108, 109, 117, 108, 109, 121, 113, 117, 124, 121, 124]
def r2sG : List Nat := [12, 13, 13, 17, 20, 21, 21, 24, 25, 25, 33, 37, 41, 44, 44, 45, 45, 48, 52, 52, 56, 56, 69, 73, 76, 76, 76, 81, 84, 85, 85, 88, 89, 89, 97, 100, 101, 101, 104, 105, 105, 112, 116, 116, 120, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [67333226499084]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7a6db762
  | 5, 0 => 0xa97cad59a0933f5e9899bd618e6157f176139a485493b73252a64d4f23642d4811bc19d1
  | 6, 0 => 0xdefb8fb8d61221bdcfc91526c3e03a50ab927ca78e6157f173bf584e34396c8b328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc000000cc00000303030303030303030303030303030300ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccf3333333333333330000000000000000cccccccc00000000cccccccc000000033330000333300003333000033330000c000c000c000c000c0000000c00000022222222222222222222222222222222
  | 0, 1 => 0x4444444444444444444444444444444733333333333333333330000333300000000cccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccf0303030303030300000000000000000c000c000c000c000c000c000c000c0030003000300030000000000000000000
  | 0, 2 => 0x3030303030303030303030303030303cc00cc00cc00cc0000000000000000033003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x37092051a40d2289206114624808ab18920518920528c490214623980a3100a45
  | 6, 0, 0 => 0x6e140c061c0c069186282404618a06011963140c0600c4901146280244618a06045862819e46
  | 7, 0, 0 => 0x62818046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe76edfe7cedecf9f7ede9f75c9920587923fffffc14004fff930fff923f27fa3ebffba366dfa786dd7b769d79f6e
  | 0, 1 => 0xa12258a18247fffffffffff036017050010001b3c001b7000000faffeecf9f7c14004a366dfa786de8d9b7c14004
  | 0, 2 => 0x130608121608e76edf0500139dbb7f9f3b7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70e1ec00e00c38774de877ffffe3f87fe3fffffc00000fff000fff003e03f83e03f800001c0000001b768c19f6e
  | 0, 1 => 0xf9225cf98247ffffffe03f807f01f07f01c003ffc003ff000000fffffcc387740000000001c07801c00007000000
  | 0, 2 => 0x33c788b21788c70e1e0000031c387b1f387
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (46, 14), (19, 17), (49, 17), (19, 18), (28, 20), (23, 21), (29, 21), (53, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (57, 25), (27, 26), (30, 26), (35, 33), (49, 33), (35, 34), (39, 37), (53, 37), (39, 38), (46, 38), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (60, 44), (108, 44), (47, 45), (61, 45), (109, 45), (49, 48), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (57, 56), (60, 56), (59, 58), (62, 58), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (108, 76), (79, 78), (94, 78), (110, 78), (83, 81), (113, 81), (83, 82), (92, 84), (87, 85), (93, 85), (117, 85), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (121, 89), (91, 90), (94, 90), (99, 97), (113, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (121, 105), (107, 106), (110, 106), (113, 112), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 77, 15, 30, 46, 19, 49, 19, 28, 23, 29, 53, 23, 30, 28, 27, 29, 57, 27, 30, 35, 49, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 60, 108, 47, 61, 109, 49, 51, 53, 60, 55, 62, 57, 60, 59, 62, 67, 67, 71, 77, 71, 75, 77, 75, 77, 92, 108, 79, 94, 110, 83, 113, 83, 92, 87, 93, 117, 87, 94, 92, 91, 93, 121, 91, 94, 99, 113, 99, 108, 103, 109, 117, 103, 110, 108, 107, 109, 121, 107, 110, 113, 115, 117, 124, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 25, 26, 26, 33, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44, 44, 45, 45, 45, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 76, 78, 78, 78, 81, 81, 82, 84, 85, 85, 85, 86, 86, 88, 89, 89, 89, 90, 90, 97, 97, 98, 100, 101, 101, 101, 102, 102, 104, 105, 105, 105, 106, 106, 112, 114, 116, 116, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 4
  | 4 => 16
  | 5 => 137
  | 6 => 1003
  | 7 => 1461
  | 8 => 603
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb8689dae72211739786df1e7ab20b49
  | 4, 0 => 0xfc032fd7eabdaf32dcb2622eca79c74ebecd5573b0af9a00ac53f78ba22c0149887ae8678573a88f6864b1eb614b6d503a701033359176b931eacb722f2f4407
  | 5, 0 => 0x6bf08f7b6b96ebb9695d09805ae2eea556bede04563a671e538bba1a538446cc537f7b2952f2fbf550a6989e4cb904224c759d8b4b62977a4a2b505249243c6249129a4748bdb9b348b00f9345a344f0451e521c444f56d3430e025f427556d5421cac6541d8d92e4175d2ca3ff9409a3f43969d3925d459371fbe2635796b97349b456f3394d95d3229401d320602de303326e52ed915762e625e1d2dd01dc92b0ea9b42827ce4f272dd1472533bce4236a16e1202d4b8f1a1b89b4192fc5221922ae971863a70b1701e3ff14993b4913a8d7a71286f9e21020e65a0c9f845a0b4de3000752356e06da880704bcf2dd04bc916504349e65026f36e800fa9205
  | 5, 1 => 0xe8c0dc46e76ecf10e63c2e4be3a4634ee06294e0e04246dbdf5a3ceada297ef1da129789d0a5ae7acf13ebdccc8e3e76ca628261c7917f60c4fc3ccfc4f7d906c4ab701cc3d221a2c350b75dc30d9079c0eb4dffc0baa7afc084364cbd555c2dbc99a191b3a44904b35c9277b22b2e58b017c86eac4d5caca99aa5eaa91dbf8ea676f060a611f4dca4f21ec3a431bba29fe8f6309e5331b79ce7240c9a51e17b98ece3f7922b00d191bdb3ba8d8472c78c5e3d5388f9edb086d23fb185e8c08083adfcbe82ceb86d7f044cab7cf8f82c7bf7e42d7a742832792567107550492675255d2074aacde7726a784a721c0bee6f94f56c6e7fd5c16e2e6edb6bf24c11
  | 5, 2 => 0xff5604ebf99fe5e1f74db340f3e7150df1918061ecca36e2ecb1d218ea3933dde8c5b5a3
  | 6, 0 => 0xb79e1010b75e1720b3f20090b204fb20af7bbfc0ac4b4360ab5edaa0a69635b0a53b0800a366ef50a357c3309ec9ad509b8129f09520b590944c1170927a5c80914667c08c8f55d080a6324080a01ac07f5434d07a039a2079fd82a07903c7e074547be071cae3e07042bad06d2e83d06c0580c06a8b88e0675a35905eea42b05eda6dd05a0c4c005748aa705672484055d91c0050915e704fe899b04bcf2dd04b9501f04a34472047b2ad904721fc20448024c03fa8e7903ddd8ca03a1d76c035da1260333a18b0264c44a0204504f01e5e84801c524a10191c2aa018ee52601738bf4013d35540137b39800e6825900ab161b00a257aa002ac6c6001635fd
  | 6, 1 => 0x160c7ed915f5f2ad15deb48715c1deeb15b158ac1582d83d1549bb341517e4281516ae5c1503bc88150381d714ebe3e414a5a7771471771d146ff08a1462bb87144295bf142c2fd413efde841310bd8e12f2a9d012e6f0aa12c4532a1282a197128247e512749dc5126fb4f5123778761210347211b54c6311a62f48114c429a111a00351107747610f7200010d1185910771a32107379d60ff13c7f0f82cb1f0f6d1d780f67d3220f1f491e0eef3aef0ec227be0ec10c5d0e9459f20e933ba80e7904e40e609bfb0e3fda1c0e3129c50de29b060dba48bc0d586ad80d5100bf0cbfe5a50c51694c0c15886a0bf81edb0be13a970bd5c0000b9eb8ed0b9d6760
  | 6, 2 => 0x22b7e3d22277c9402273832e222d4c0b22036fe621c446dc21b487f42170fcba216880062164200d2159a50421215a792118d32f20ee1e0120bf72ee20b91ec5209744a52080ac582076a2b7204d28a61f6e2d551f273f8a1ec965fa1e8194261e73f68f1e1d5f241e1ab9a71df952ae1df4566c1de0feae1dd4ace51db38fbd1d7a4ba71d5370581d479bde1d2b459c1d1091a81ccc88211cc342de1cb1e3c41c7d8a341c34137a1bfab3051bf4f81d1b788a861b5fe8dc1b3457371b231c931acb0d991a9cc09a1a6f4dac1a6967c51a4dfee91a3868331a1eff4e1930feb51911da08183be2df1830b66f17b8bc58178653f21769eb751731e896168c1e6c
  | 6, 3 => 0x2fcb95642ef496962ef464562ee91a5c2e8c5cc42e581e192dd1af102da2f53c2d437b7a2d42a20c2d261c692d20dada2ce7ab4b2ccd44f02cbfc0662ca6a9d52c7356ea2c58e1912c5607c52c4733bb2c16dffe2bdeb0c52bc7614d2bc71b5e2b93bc702b7f75ba2b0b15142ae9225d2aa421142a23dbe12a07434e29feb6f029f0031d29c086ed29a747aa297b4167292d8dce290313ae28ea332928ba96aa28a8eb2827fb4f47274201f8271205192711a3a126e5fed6269597822624590325c3f1a325acef4625995af7253d24902538a7ec24f02ae824d61ac424b76bcc247582de247250492413b5762405a9a923c36880234fa44123029f0822f4a714
  | 6, 4 => 0x3d911b783d8d3fe93d1d5d033cb765f83ca6b3e33ca6526b3c9bb1b33c4826d63bfa2fb43b65585a3b6474f83af7fd583acf33363a8776923a6115993a1171523a110fda3a066f2239dc05d439775a4b390b786c38f94bf238b94060387a03123865ebe0385364be37f234013778324d375ac6ad371440c3367635db3634a89c3606c6fa3600828235fde9e335aaa992358498c3352d48853529bc23347a2e37341dd12134181d6a33fcc93833f579b933c387e633960126335e14ad3349d5013308829332b3861e326a90b0323455f0320602de3189a6e7317e1e9b314fb73d314f128c31246199311a38de30b0793a307e12652ff52da22fe04d272fd1a568
  | 6, 5 => 0x4b9356584b8e05494b8a03554b6c33dd4aca53854a7ce08b49fa5b5749efd0ec49e280f649d681b4497d552049525277491afdb2490e70ed48fd561c48ce37ed48c8dadd48868bb5488337f6484b03b14808cc7947727fac4724e6d44706c46c46e1e96946dd987146d3ad2b46898728465b72a6464cc84845f468da45e0bbdf45bc725f4566a8aa454e3bbd45078b3144bc1ff3444bbf5143c858ee43773da1435b7d92435a2569430e025f42cd65cf429106e44272f2864229fd184216e03e41c015be41a69e5641598bfd414df022414c3b9840a6d6ef4081538f3fc49b763fbe752d3f8fb9a73f7f49613f43969d3f1d949a3ed3f6c23e7793223e4539dd
  | 6, 6 => 0x5b8241ec5b7c551e5afd46775adde67c5aa5ecf45aa5bf245aa4392c59d4d8c259a49718598d835558a15d67589eacc0585800c75845f81d57b1e95c57a340eb570cbf9156c6934d55dc2ed955a0b8685598ad4c551ff47f551c750954e3642754dde69e545d8e5b544db445543c817c542a23775384eeb1533343ee52fc12fd52c25e0b529b9e76524357a551d8966a51bcac7351af53165144a6165114f8f950efac20509d5b3d50932299506143f45003b9054fad4eb24f9d521c4f8df80a4f8407de4ee1faa64e7fb6684e3830244d728af04d4354c14d0e97174d013cf64ce569744c96d8324c93469f4c6be7274c4cb8154c3bf0234c16af454bbf1e30
  | 6, 7 => 0x67ba148167381c1966a6b4e46639e8726612922265881d7a64ec59e564e6a70464d619bd64908b49642deb6a641cfac363f2db4163e80b7563d0cd8863841e8e6382c56d6381fb89634fbd9b634d1edf6343b3a16339125363272a4661f291d661df6b6561d47cdc6198a8d961477807613f28f361379c5d611c3b4260c1abf760ac2ef7604cb7f56030f77060118f556006c7215ff53c5d5fe25ebd5fc5c84d5fbef03e5f874fcf5f82d2a65f820e025f7d32e25f5cbe845f4e68605f2ee3635f0f16935f0cd5755ec7b2395e6a79c05d9562f35d7c4cc45d17f5e95d049fbf5cb9bcd35ca4d5dc5c6bc9295c562a4a5c52b3075bcfccd55bc7d2105b9f6a0c
  | 6, 8 => 0x7a1607f879d1c5e879c725307999aeb9790a1840786280d4784e624578430365783fb0ec780d989d77ebc61e77b7c39477a0d97a774cc72e773aeb57772d57a376b6fb62763c15967636ebe9757f50ff754757be74e2fd5374d24fa174ac33d274820acb732059c472d99066726a784a724dd8ba70ef2a0070ac6d3170a71f40708b17336ff2e7006f7a06416f2c78be6ed43b166ea803586e9b94d86e9ada306e836cf86e71704e6e35eb5c6e0693176ddbecb76ce6d2776cdd6c466c80628e6c03f4f76c00bc9d6b3bc1866b3b82ec6b0521cf6ab123d36a88b43869ef22cd698e25e1695d09806913008468aae937684c307a6838ee7b68180c7067f8572c
  | 6, 9 => 0x8c7d3c1a8c0d6e238be7dbd08b426f9e8afdbbc98aafdc318a4b2f5e89f61274898134ba895301fd893e050288cc07458821ed3c8719ea5f86e59ce286914383867667ca85b1ff3284e9dd8e84e5860084a4c8e98410fe6c83d9765083b7360683851cf683842e6e833bb67382151158820d452281e7937081b4b8dd81a5c80b80efda6580ca64d9807dc326807b0c9a80422a3f800ca8657ff7add87f7fcec77f5598457f122cd17eea9e407ee2c0147edb2af27e17b8087e1628787e048e087debb6617daf43e97d44b22f7cf9af357c9cd8ae7c9677297c8129cc7c61089c7c2d42167bed321a7b9a131f7b57ac087b5673d07b44f1317af7c3657ab8b366
  | 6, 10 => 0x9cd8abf79cd26a079cbf5fe09c8e79fb9bf325b69bf074ce9bc5ccb39b0353dc9aa3c2899a90137e9a51e17b99f0798e99d50c2099b58723999a2b5d993891d598f6cea698c963c098c48c28985b9fc398554da39828b9f497f6ec0997ea7b8297e7124997a9d2da9792d138974bfef49704e8cc96d956c79643493596260dcc95d875669593a27095716b9a956eab87952c62e4951c5176951b5ad1950217c294c3a44194a0fa7f93aac8559345a4bf92f5aee692d593e591ff42e391dce3f491a0b68591265c5c90b0622e90946727901e2cfe8fe9db558fc711f38ec0cb018eb283eb8e853f668e406c768dab56b98d77745e8d15458f8d020b938cc9fb65
  | 6, 11 => 0xb1fdf257b1307bcbb0f6d3ebb0c74fe6b0b90a6bb04bcd41afefe74faefce3b7ae36fc16adf8a198ad5ee44aad3f5f4dad0629e6ac2cfc39ac236738ac151259abe50659abc526e5ab4a4b74ab428fd7aae22103a9afe5f6a9a877eda99b9408a8f58de4a8b63b0ea8b3db93a8ad4d46a8629077a83dd2bca7fad106a7f9a489a7ed1219a7dc9750a6a6c433a6030efaa541130ca523caa9a42f3232a3f16d56a369f16ba340a2e7a2457529a244d259a1fc076da1595ee7a08593e4a07759faa0307ae79f9c2d719f9038759f5572c59f0d2dc99ee77a499ea919b69e002e829dc34e0b9dace4609d95d8ef9d7ff2e59d736bc59d3d02d29d377e389cf54738
  | 6, 12 => 0xc3ce94c4c3647413c2d67030c273e740c1f81762c1ab60eac1773a59c16c40a2c12eef30c0b09073c038a2f2c005c85fbf4084d5bf340e28bef991ebbeb42705be8576d7be49316cbdd28186bdc54416bcc5964ebc810bc2bc3b5c9dbc240c0cbc21beaabb9549f0bb560e93bb1729debae9bb43bab87973b9f1aae4b9adcc94b96d4559b9027b33b8eec6d1b8a67457b83a705eb82336e2b8197e27b7f4123db7da659ab6ee0db1b68ec514b58bbfbfb53f5726b4e61c2db4e33711b4b730ceb4a86f67b4a14614b463a9c4b458cb20b44dc8f0b42377d9b3fdc20fb3e1a533b3c3b686b2adcd8bb2a8371ab278d983b25b5bf2b2552c11b250254fb21d757b
  | 6, 13 => 0xd5feed72d5f95b40d5f427b0d5c25c73d5127132d504ff40d4f618ccd489d8e6d460a431d3d5753bd3c27b1cd396e821d348c600d3115b17d2da5b5cd2d453ebd2b0711cd2a9c1dbd2608c2bd1958712d116c3a0d101bfaccff80f5acfc534c7cf20f387cf1231c7cf0171b0ce916242ce73936dcd10a832ccc8b64dccbae245cc9e489fcc917bf8cb8ac82bcb3705eeca77e5dbca64c901ca5e7da5ca4db5b3ca40d5d3c90274a9c8cf3c52c8c71036c871a879c7e2a34ac7df8394c7d7a11ac7cf8670c7917f60c73ec3bcc712322fc69411e3c6534832c639f9c1c633fe22c5eba94bc59bbdb0c4fc3ccfc4c7e19dc4899752c4481877c40c172bc3f0383e
  | 6, 14 => 0xf1078e92f04d0786efad7da7ef809f8eef69dad1ef587bd7ef47879eee224768eda62445ed1c7aa2ece52eb9ec5b8587ec3a09aaec336a9cea1f5483e9ffd0dfe9e6919ce96a2405e950329ae8f8c779e86e0354e813411ce7514f0be62da6d2e5a5c999e3933ad3e34e7556e2633b10e2542309e1b046ace18d16f8e128a100e0ef462ae0c67231e084260be037272cdfffd21fdfaa6e69df4b525cdf3f4f27dec0de18dea3c81dde20aa18ddd78ddddda57dc0dd94dd42dc7524a6dc738f11dc50e860daf485c3da76b299da757c5cda35b89eda29b88bda1dea0dda0fbb48d9fe5db9d9ead35dd935b501d8b50dc4d6e0cbbdd679c976d664128cd6572b39
  | 6, 15 => 0xffcaa1d9fdcc1fbafce5fdd5fc8bf0fffc832ca6fc65f0f3fc297d98fc165398fba00db6fafdf503fae60678fad21b44fa50bb44f9c72895f9556c8ef8efaa2df8d50f05f8d3ab5cf8c33141f8a535d2f84be7d6f7caefccf707af82f6d155bbf6a8626af6567ef8f6118fb1f544f1a4f53f1d33f532ac73f4ac97c2f47b36dbf474c726f43c132af42fc42ff415b626f3344693f2fab2a5f2f69256f2b76c98f2a9daa2f1fe4a9af1e5ee7b
  | 7, 0 => 0x682b9d5067e272f0673fbfa066ea1b606626b900633b2cc05ffc39c05cb76d005a08f970593ba9005812226057e600e0578071c05684fb30522caff04f8fffb04f5f03704e6807804c9952604be43ef0493c168048d9ee8048809a50487ebc8046ce89d043eed340437450a042e959b04206eb103f6de4a0397fe120350c4230343c1cc033f7cb0030b4d0602f869cc02f5b34002c77d88027dce920269470a021b781c01f2c71401e5e84801de4ab101a20d980198b52b018fc802018cd377016544e601608337013f8ff0010f9c9400f8da5900bb819200bb201a00b07f6200a998c6007fb7c9006cd948006780fb00665d070066286a003577eb000b4999
  | 7, 1 => 0xd78626f0d67e9fd0d5431780d27833d0d0396780cd290910cb194b00caf61220c9b59640c99d6aa0c9048fc0c43983d0c1f3ed60c1d00040bcda8a30ba8901b0b6ae7130b5ddca50b5ce56b0a89f5f50a7accc50a76774e0a61bcd30a4f51ed0a4892f10a38aa290a2cd7520a200b6609ef270609e501f409bc26bb099d7e3b0995e292097f48180963096c094272de090c320a090b27280909765c090824cf08d0eda208c89a1408b77e79089e130f088d2ed7087f25d60857d16c085491620835d73f07ec2f7a07e270bb07cfcffe07c14a0c07a039a2078f4dad075a3194074c71b5071e98cc06f17c0a06ea058706c712e306a88f40069732d5068ba512
  | 7, 2 => 0x15cf0cfc15bd2e9a15743d301570558c15346cd515305cda1509f4a014928a99147abccc146ba7b4145d5017141d4416141b5d2b13d118af13aabba613a10302138f10361341dfbe132d1d4f13253443130f0dcd12f6c85512ed93d41282a1971279d9d712755a98126481fb11fd480811d0bdc511c9342f114f32b6112d2a9110ffe60c10f1eeff10e3690810ce023a1069052e104f3dbf1020b6a40fd75a9c0fa7665c0fa05fb80f5ac8810f44a20b0f2d7d800f2328120ef83ecb0ef6027f0ee9c9c20eb774120eaaeed60e977bdf0e87f8f50e36bb550e17b3450e13faf70e11514d0e06b0950e0652030de2090e0dcef7140db8b8430da9ef9d0d9fa424
  | 7, 3 => 0x1c91fcf91c8fa2511c860a511c6d7eda1c6ca4de1c55d9361c4fb2c61c4b45241c4507951c2be19f1c28f8581c1524841bff9ad61bdeb3fe1bd4e1141bd0921a1baa7eca1b63f1831b4958391b2528471ae509161ad41d4d1acdce9c1abc100e1a7fd7a91a7192af1a61b8ef1a56eba31a0898041a07ff5919f18a9719ec43ba19c3446519a02c77197f2dfa195a64cd1901df4618e4abb7188b6d7418531c0c1845288e183674271820e832180e491617c9956a17b8bc581799bc60178500f9177cbe68173aefe6172ec068172e01d41707e2f316d0491716c5cb2816b93a9f16b06c2516ac5c52168d89231641e33c16271ed515e0061515d5f09515d5c0b5
  | 7, 4 => 0x24069d5823ffe12a23f15b3823ecb50123cc4a302363f31d235b493223323c5a2324f18122fc98c722f200a022e7548d22ce7a3522bc320722ab218d225ae8572234c700221eb5572216d417220d22e1220adf1b2209158921a3ae5c219cb397218c2d5a217e72e52109040620fe1c6f20fa3adc20b15b67208d6ea2208b217f2083858f207ad528206756362026ef76201a21261feb65a41fa0bd0b1f8db2521f8305a61f6e2d551f3a06861f322d051f0920a11edd12da1eb9b7921eb2a8541ea814b21e98f7f01e983a5e1e4073591de684f01de160261dcac6451dad4e471d94cf8a1d8260281d7eff041d2756651d02469c1cfd978f1ce65f011c9cea74
  | 7, 5 => 0x2dc4f21a2d8c2cc42d6c50002d6bf4c42c7eb4c92c64f7e12c1717192c15459e2be8f50f2b84b6842b77f1282b74b4df2b5e57222b5ab05f2b35eb622b0ea92b2add371d2a7577ac2a4c999329cfb55029bb1c1129b0f6ff2993686c298e723429769f5f295f98df2935d394292f30d328faacd128f4afc728ea332928df724e28dccc5928d3a4c528ad9bc3284f3018284d4989282f07f227efe30027edec2627cfb28927c99ce3278e0e06277ad54c2712051926e5fed626e54e34269120eb26869dc9267d465f2645b04e263da596262825c02625541925b2b86c25ac339d250a1d9024e3300124c01bcf24bb70b9249496762465ddfe24308e8124265d04
  | 7, 6 => 0x36db7cb036d3104e36cf304636c86f9636856206367635db36712cb7366b4008366a4142364f107a364d0fc536460a3135e4c081356597093547bc0c351e395e351a32a3350c8f1a34d8e34d34cf41013480376733f61d3733d8bd2733b31a4f3347286c3338364f3333b111331b7f05331110ee32d0c8d532bc052f32a6c0f5326a8df53249386b31e0a69431dccdd231a74b92317c8e37314ba9b430d9ba0730af3c6130943bc3307b22b43060a57330188eb030148673300e51652ffe76a42ff88acb2ff118fe2fe984702fda6d802fd98af02fbec2072fbd5b282f0057242ef464562ec1f78a2ea7a2df2e5fee972e52c8d02e1b36a92e0954922dd9b6c2
  | 7, 7 => 0x40c3d81240a26175407f0fef4069d845405b072a40423592400bc2733fcbcec53f7af9a03f0be5f03eec1ac13ed515ac3ebfc38c3e9eb2b23e86876d3e4ede513e4530023e2cfc483e0ff0963db279fb3dacb1c13d893bbd3d5e4bad3cea6ae43ce4e7f63cb830903ca6b3e33c93750b3c3f3c923c28733a3c14a6723c016dc83bb135493b9c87253b84698e3b7d21d93b79b2273af7fd583ac9091c3abc1bab3a9a34d13a550c403a3508083a3393f83a1171523a110fda3a066f2239f9d9a639e2f54239dde50739b1a9c5399ecbd5398163cb39360bc738e49e65388ead16386d082b38048be637c4e78337b9fdcc37a2cac6373953c637352773371c6734
  | 7, 8 => 0x48fd561c48a40acd4881dc02487b90b048664ff1484728454844d54747f6364347cd065447ac8bc447a326c94799eaa54791479b4789ff6247705db74724e6d44703c92346d15dfd46c20e7946aabb95469ae918469327044686bdd1467d7fc146493b6a45f56e0e45f1492445c0d02045bf569045b8f7b3459288eb455ea151454c41614527670945031e0e44c0cf7244bddc424472be084450c69044004dc343fc838c43e83d3043e6e74843e266fa43d45ab94398298f437871ba435ccf84434565624310a77343006d4c42d47c8942b8f92c42b349984293c330422ef2b1422a1b934226dd624226684d4200841041f402cf41b37d22418a3ffe4181cb7a
  | 7, 9 => 0x5613066e56118ec755f98efe55f436c655c36ca655b0b58c554c5baf55163c3054e847c254db32d15458a7ef543c27aa53e9583753b8fca053955580532c570a52d5183152af6d0452a48a1c5272b60051ebf7d451961c925188c39450efac2050d7a6cd50cea2ed50c7f39f5097ee6050269b8650065be54fe483bb4fcb2c3d4f8b4ed84f56b5434f4ed8894f0c229e4f00da014e7fb6684e4948134e45f3d54e10b7c04e0cf6a94dd5499d4db7ced54d8d65c34d64b6934d59964d4d0795734d050e1c4cc8ea0b4cc85c594c9008864c4cb8154b43d5f64b41b6dc4af8e9784adc6ad64a5ce8784a5849104a5247c049cffe484989c252496f5b7249513a2c
  | 7, 10 => 0x5f4b4a5e5f3489065f1f96ba5f0617205ee63e8e5ecb8f065e68cac05e61723f5e46e1235daef90c5d7c4cc45d074d775cf023025cdb3d065cb05f445ca695f05ca45f315c8a61ee5c326fa85c2d5aec5bdd3e065bcf26bc5bb085665b9269ed5b80de9c5b5bb2025b53561e5b4ec3e45b284adc5a750e645a65e1855a5b3f4f5a3e4d385a3daa1059f06bbe59e1b4bf59d9754f59d93e2559a9da125957551c59492eba593ce1b55910bb4458f4701c58d8d99458d1d1df58bf759e58bb8b45589518f0586803e65788ea5c577db9705770bf72575f679b5744b8cd57262f7b57047f8c56ee566a56d18d41569b75c35665b8b1563f1f44563d21c256153ada
  | 7, 11 => 0x689fc6e468545cc468345f77681be142681440f8672f6ed866cc1959668c8a656667c20a65df1d8865d8f89b65c91bfc65c65d276563149b6507098564dde1b664cec9af6496bfd064915597643d9e4f643cb809642ef589642ade876416702163dd7d0163c871cb63b21146636e4f036369ecd0631a364e62feccb1627a78c56270a411626a9694624e91196230e3ec6225150f6214b1c661f25d5861ee458c61e8cc6d61e212c06198a8d9614dc0856128098a611315fa60fcad3060f5635260ef6f5060cc540e60cad05160a9e2e06074712f606489c7605dafd760523483604b1e8f604b04fa60309af260046be55fe7a5845fb395ee5fa7a9c85f62e66d
  | 7, 12 => 0x73ee61f173d8877a73c9c67973c9bc4573717dae735e60d472f7d32272a10c9372869206727f1d1b72799b87723c2a167228244d71ecf10371e4817771b63f8171b1a04b7190448b70f3aa4270ebbe0c70ad2d51708b1733704e827870207d8c6feb00966fc9d55e6fae06466f9866fd6f9721486f7dd7556f78fc556f6716306f5fd55f6f564f326f0ab6c66f009c226ef0bf826ece57916ebb85006eb64b9e6e6aa1116e2285416e12c7c96dd07c266dc825626d71fc096d4715146d41b04a6d1231d36d0edbe86c6138426bd99a7e6bbdaf0d6b9485296b8e3dc86b12c2866b040d926aa2bf496a2d52236a254ded69bd50f86944f8b2691d2f3768a84d78
  | 7, 13 => 0x7c674a727c61089c7c3d67b57c3a20e27be2e0067b5673d07b4fb5ab7b4e52027b4bd0ce7afca5fa7af7c3657af509fd7a89bf2a7a7e9e027a650d1b7a627e487a5453c67a2ce5ea7a105b7379f96bb7799454d5799061ee794bfc61793ad00779230910791cb708791ba58979167e5b7902fdcd78f1a9d2786ae901786280d4784f6324783f75ca783383dc78314115782a9e837818744477efdb5777b9c3d97776fab6772d57a3772a4ac076b6b9d076acd748768c2b7e766dbb3c760695d87603a08975aeed3975a9948b759e89f07590444075884cb7758280027532133e752481487522810374ec18b374e0e3ff7498151274562c3874256f957421794e
  | 7, 14 => 0x8807de5387af47bf8779304187787448871deb1886c32cca8677ba1e865ed8fb85d926b385d847cc85c6024085b79e1c856f64f0854ad2ae852d15c784fbcb1784eafdfc848003f7847ef6f584608eee841de07c83d0864f82e6757382dbc3de82a56d6c8297d3368290dca38245487f8214027a81dc620b81daa32f81ad58e981ac5d6b817c469b816428cf81315f5580efda6580e4d2b280bf8bfc806ea62c8046814d8042217280048ca47feb1a277fbcd0717f7fcec77f5e55bb7f48d6127ec24b0b7eb3f9847ea4243e7e7d59e47e61a8b27e509e2d7e048e087dde58c87db1dad97d988c667d8370b97d5acdb07d2cbe5c7d1a66f07ccb92ee7cc055b4
  | 7, 15 => 0x93e0033e93ddf8dc9385e5d793821b1c92ee207c92e0296f9263bbd89212a1d1920a0c2291eb66fe9199efc491755ba291560d92913bb3039113d79d9102f9e790b0622e90a43f1a8fd9d3168fd2ff6f8fc3f90c8f56246d8ef3bd568eb054538e9fcf208e6bc5078e4e25848e3fa0608dc5efdf8db9c6af8db5aa7d8d4ec8678ce40a018cce57268cb85b2c8c44c70d8c1b11c28c0f67548bf270198bccb1ff8ba5a4f58ba24c6e8b9d627d8b439c038b30ad4e8af72aa48ab72fcd8a8572f08a7666ef8a6fe9f38a1a7ed089e8ddfd894242ff893afeb28922f02488f969f288cf52c388c54ef988bac20b88a20201888efaae88694ad188284784880d5268
  | 7, 16 => 0xa0f3e548a0d95637a05ba554a04f538b9fcaed8e9fc242849f57b4769ef7bea49ea2c7a99e7559ab9e44a1d69e38b5069def255b9d5fafbc9d3f38919cf5d90b9ce40e6b9cb30ed99ca89bb79c49ee899c40e88c9c3edc859c00088e9bc4bb329baba55b9b6b7ef19b5a15449aeffcac9ae453979abf942f9ab689859aaeb0049a5909f89a2a1d4f99be28ac99bb2cc6995c10b99948a14c98f98ea498359ccc982f6b8c9810a54b97c461da97bc809697a8b14497a8649e979c69fa977110d5974965e49704e8cc96f8d79996ec1dc39695e3d29662d6d196543ac6958b6434957db42495756c00954cc834953fc76494be806894bb377f94639508940dee74
  | 7, 17 => 0xacbbb093ac795d96ac6aa9c3ac0f08f7abdc3493abbf74f6aba1cd26ab5a1f99ab2ed7c5aad058deaa9bd633aa75f5edaa6e1c6caa4c0a3ea9fbb55ea95639c1a8f144d1a8b9b145a8ad4d46a874d839a868564fa7e17ae0a7d36c9ca74fff5da6f137dea68e5c1ca6856ef9a66c43e4a64fbfd7a63e0f26a6381d43a5df95a8a5a40bd6a58bcdffa53a9fbfa4ff33cca4ee29d4a4ead337a4d1834ba4a7f2b1a4a3ab30a444b0b1a4341036a4170f1ea3e8e6b6a3d5cc02a3d44baaa3cb9c72a3b1771fa368c4a7a35cd799a2fc6c32a2d3e557a2ce2006a2c7cf4ca2bb0337a2899659a25590a6a1ea3e1ca1cea6d8a19f6084a17ae3daa1440ca0a10aa6a0
  | 7, 18 => 0xb96e56e6b91fcb3bb915a629b9027b33b8daceacb8d8ace3b8ad2863b89052b5b8816da0b8616af5b8615d7bb8455988b8255038b82336e2b7faf029b7d58120b7d17951b7afca0bb7a0e748b755749cb6f4d4ddb6b0a446b68b6d59b644db61b5fa9325b5a22aa2b5843b96b58431d6b575b6f6b55c2048b50d0986b4fde6cab4aefc96b496ff33b458cb20b440b677b413c290b3e3e2b5b39f083fb383d425b32f1406b32b1fe0b2f8b90bb2c8a247b25af3cdb1c28d30b14c62a2b1337b08b0f739c1b0ee9194b067b922afdfc78cafbfe980aec84d1eae6e2bc1ae61915aae38882eae19ff1cadf8216ead7555a4ad74c2acad4504f0ad32b217ad3118c4
  | 7, 19 => 0xca74c625ca54e914ca422455ca238ab9c9c5b6bec99e0f11c9703a8ac94833cfc8ddea18c89a3b14c8728059c820d75dc7e2a34ac7cf8670c79287b4c78231d7c76d8e62c76cde17c7597253c736c699c712322fc6adeba8c673e37ac66a48edc658edd5c639f9c1c5839898c54ddcc9c50973a2c4fc3ccfc4bd5332c46ba838c40a4a21c33de87fc319fac0c30a046ec2cbe829c28e8213c2588944c2167179c1d5a58cc1d0f5ecc1b2d5e6c169f3c3c169db7bc116211cc1117f62c0f239c8c0a48703bf165859bed629dcbe906edebe598bd2be3fc50dbdf45261bd681b66bd594274bd021d38bc7b1cfbbc70c07ebc0985e5bb3d3ef5bb11a3daba197cb4
  | 7, 20 => 0xdb4f1cf5db1c040ddac09ec3dab0b2bada833ebada2c9002da1de791d9aa110dd8f37c97d84d4902d83cf8c5d7ab1a47d7971bafd6cd7297d6185a3dd516451cd4d424c1d4cdebbfd478cdd7d4244b16d38f9f9fd3858e07d37fae43d36a52c6d31801e3d2f03142d2a0df7dd274d93ad20e8f0bd1f49655d1e85d07d1b621c2d1992f58d0b2d6cacf818f64cf7b6e78cf3918d9cec75ebbceb696c9ce81810fce3a1895cde6da83cdae72d4cdad8fbbcd687ad3cd172925cd129f91cc97fe11cc6a7792cc5d279ccc51285acbdbc7d0cbccf91dcbc4acd5cb9f2b53cb9d46cccb5d95e2cb48de93cb1c8cb6cb01325bcafd07b9caf1635ccadf482eca83731f
  | 7, 21 => 0xea629a89ea5c8c41e9f64481e9e6919ce9c05623e91a3cd1e84fa961e8288325e821d805e7cd57f8e7514f0be750c063e701e845e6dea98ee6d4e174e6a89210e684fa40e6837683e5fd6c13e5c2b5e8e5870e08e50dfb44e509a365e4f5640fe4bcca24e4134f7fe3cec75fe3b24303e33754efe32a0102e31a6df1e2f1cb77e2c75e9be2ab9e16e2406ef3e23dcecee1877c1be1870ee2e14258dfe13984cee0dbbf3ae0b5eca9dfd6d31fdf56d5d6dee66fcfde5a0399de4a737bde04c9b4ddf6fbc4ddae049bdd77ed1ddd6a8f8edd588d22dd41908edd27e73bdd20939add130603dcd20bf9dcb73802dc7cfa9edc4f7f68dc421f9cdbc4bf1cdb7a8908
  | 7, 22 => 0xff3afc5afec8a14dfe419ddbfe17ab6ffd726a0bfce5fdd5fc9d1539fc83a1f3fc38b353fa938ee3fa50bb44fa326a3af9ee5f62f9a7fe49f9826277f95b9475f943172ff8a535d2f7a10783f75e7da0f74cf647f726da78f7130af4f712bbb8f6fcb171f6706e04f63fcc74f5a33ef7f5255860f4e51ef0f4e35ff0f4d92f81f4c87f60f43c132af3db2b73f3748fc1f321c5e6f3155c65f2a9daa2f1f4ace7f0fe139ef0f933bdf0af47a2f0401077ef046132eef35adbedb6682ced2bca79ed16f2e0ed029b48ec020d56ebaa5800ea72fdd2
  | 8, 0 => 0x11434d7a10fdd09910e66bad10ba470610409685103051230fc96f0d0f5de4e50ef138850ec94a8f0ea4c7cb0e95b8680e8a0dfa0e204b9b0e1809230dab53f40d31d6730cc2099e0bbce9a50b49f9690aec62ad0aa2ee2a0a9af8750a29ee6509da8935096d9bfe08f260c408e57d3608d5a48208c89a140898d1d5083244c207e1c78907c5795407bb2e2507b1091307a7bc6d077671bd06faaa9d06ea0587069887220688acde064b2cf5064979de05dd0f45051279dc04d06211048ea92003decf7503ac05fb036a810b033a32a202d30d2202bcc81802aa2c76027aa7530263bd6a01f2c7140173195c0164053100f9b5a500f8008a00bb8192000b17e9
  | 8, 1 => 0x241a072a23f58a8023f15b382353fcdd225d47cb21fc95a0213bce5d21259bbf20dc1ef9209cf9c92069cc0120675636203babbb2026ef761f73d2f81eb9832b1e96924b1dee42fe1d5efa3d1c9cea741c7f3b0d1c4769b81c35d36c1c118d111bb28c0f1aaa12321a8b4bf11a73f26d1a4c792d1a37273c1a2357ea1a230b441a1710a019c40c8a19a033c0199c993919969f0e19737e3f18d42a7118cee16c1828870d180ad1e317c76eda17b61d1c1739270e1735de25172e01d416de3bae16c2742b1688951a16589f82163ee7e016129437158ba5a11487d59b1484b2c813f8469213de6fe0137da08d12da88b1125479bc124da61511fd480811c80d86
  | 8, 2 => 0x36bf87b236bb5d1d368e693635fe7acb354348ed34b7cf153430953433b0c7a033ae21ae3369383a333582b03160daa630e8d2673026c29e2feffc4a2fbfab962fabbf6a2fa30b772f3657392efa2fd12ea9eb032e9e83622e56db392e26ad9a2de495cf2de1f6322da97e6b2d7f43e22d6bf4c42d2377c02d167cd92bd55bb12b6beb772b4474312b1355082a9ca8982a1b8fb22a0cc3ec29d56c4029cfb55029caa603298442a4295f3d4b2900159f28df724e2873a969281eb27c27b5466527a2aa6026bf575726638d5c2646d07126464318262c1dc525d77e3f257712d82548c6ac254232042535a9dd2527ca6b25158e6225043cff24fb752024d06850
  | 8, 3 => 0x4b14e1ba49e784bd49e70a4549d418f949d2ee0a4941e37648d3947b4847284547c8836f47c3067f4764750e4737f9d8471d414b46f0918d46e723464648e90846430c2545c91f8c4584ab14450928b944504c32444b9c924435c07d4423f31e43e482214390c7c2420e004842058771410b158440a249173ff26f6c3f4dd2993ef5c3a13eeb67243d4d7f7b3d41575c3d1844153cf93caa3c94235a3c686a6a3bc3cd973b5575523b27cf093b0af95b3adc04213ad6e0ce3ac9091c3a7596cf3a5027c63a4fa5653a186e383a11715239d01b4238bf82073804f24037fed87c37d6c6ee37a9ec26379402af37788d70371c673436ec213a36d5fa5c36cdc1eb
  | 8, 4 => 0x68f8fb376879973f680e2fe767900b5c6788a1ea67844a0b6661b33965bafbab65a4a7a8659514976401b58863b42b746330934f62579e6a6205f15661da4f1861d17c7c615633df61332f3a60d4aa3f6028ab415fbc37345eaa173f5e5a2cbf5e1f26a55c7d6bf85b85de845ac7efa8598a39af59664cea58f366f6589300e357d09ef457489265574432be56f3747d569814a9562ab097560034ad54ca250a548935b15430c86854063332538c23e352fd8d6252a0ab9551dabd8e514e4a8a505994bc4fb14ce34f91cfcb4f5832314f56b5434f12a4b74f00da014e748c174e3f537b4e19d1f94e17ed724dd83c884d59eed44cef6ccb4ccf8fba4b5890be
  | 8, 5 => 0x8255bb6b814347f380bc4481809252158046814d7f60a47b7f59d3aa7f1c8a8c7efe48997eb359f97c13cffc7bd63b1b7a1bae29798db19a7944d3d578ba731a787d185f786280d4775e0696775594af76fcada576b6b9d0766dbb3c76653ff475ef3667753ec358752481487498151273d1b3287373da63736e5df8732d16557238ac0d71b1b5037199896371464d5c7141f1b670a668bf6fe458f66fe3a11c6f7d41ee6f1ee8796e7cb3fc6e24fea66d349b016d33b33c6cdd412f6c89a5e86c6138426c3afcc96c039c416b94e3776b441da26aca50076a9ecb6e6a47fe9e69f98afc69cbf5b169a00e046985676d6971b3dc6959503468ffa0e668fe1d29
  | 8, 6 => 0x9a443c1099ffa79f99082fc99850973b9849b3a297eee3d696d7f6bd964bbf55959fdae995136eb394f4807d94f0013e94dbce4494639508944b646b93bef835935c325c92e3abd492e0296f9213d4a491d56f279125957c91029f9b9080f8a9905cafb48fd22d5a8fced81e8f56246d8f2c3b568ec0cb018ebe3ee38cc85f328cb350cf8c1b11c28bf9eebe8bbd19848b30ad4e8ad278128a66d6208a4a76a48a09f45389d4d83a89af847c8964ac2d8911d97b88fd607b88eea2a088d06af288ae59728821ed3c881b363d87f2adc287443bcc8738ea9586e78f4386257f7a860f323085be68728585f3ac84e3edb0846d6dba837380ff83243f6c8297d336
  | 8, 7 => 0xbad2d8d5b9cce2e8b7c262b2b78735c0b4c3df11b35460adb278dfebb2733171b26bbfa4b17afdcab0ee9194b095dd4faeeedae9ae91bdbfae8fec44adb09208ad81a178acc74039ac4a5bf6ab284269aa9bd633aa444389a874d839a83ff478a75dd6a7a6675ba7a5df95a8a5ace300a56cf02ba4ead337a4b09dc4a4af6da6a4995bfda487c987a483bc2fa383aaaca2f40ad9a2660c4aa25590a6a20858f8a1fdac4ca1e2eb29a1345e38a12698c2a1139e96a00f76309ffd06ce9f6a05d79f6105a79ed07fdc9ea688459e4b38c09e4413a69e2525709d36b6b49cd192499c833eaa9c2783d59b8e66e79b7c85ec9b5f525d9b06141a9ab11acd9a9b8ed8
  | 8, 8 => 0xe6a5852de684fa40e48f586ce46d03fee4134f7fe3c8672be346fab4e34576f7e27afb9ee13984cee0dc18e5dead164ede2b2c0cde20aa18de0d1093dd41908edb53803adb3a1c44dae2aa8cda38c567d82b5c32d55e8fb4d52a13aad5131d08d3429a45d3129506d281028bd1891806d0c09a7bd0080c69cfdf5d39cd9415c7cd57117ccbea0218cb537f5acb02ad5ccac1ceebca27326ac99f8d7ac94c04a3c86befcac80d2f91c7df8394c778a85ac4a18408c2bcdc38c13a6a32c11a8005c1012e13c074c1ddbfd8f253bf8720f6bf0e1bb1be2bdbefbd907b03bd56e7eabd43afc2bd36c251bc8115c8bc5d9be8bbfd1bf4bbfc0a71bbf9ccf8bae7aed1
  | 8, 9 => 0xfedbaf42fd726a0bfce5fdd5fb975daefadd277afaae2a82faa54529fa6a81fdfa5ad7e0fa50bb44f9de15c7f9a7fe49f79d27a9f712bbb8f6a0163bf64462ebf49d3b3cf3db2b73ea9b6b78e859c42ee84103cde7ddbb41e7cd57f8e7514f0be7116676e6d0ffb6e6b75eaf
  | 9, 0 => 0xfadd277afa50bb44f712bbb8cac1ceebbd43afc2b966c7e0b12491a9abfee94aaaee500fa5df95a8a317a06fa25590a6a1ee799e9c1145b498064c479672ed389442b42c8964ac2d7f60a47b7ccb61ea7c58bc6d6c89a5e86a47fe9e69cbf5b168ffa0e6609b50be4a5a2a3a42ef688338419e3d3369383a2d167cd92a8e352f20beba4c178e155916de3bae16399edb0dab53f40a9c93e2051279dc
  | 10, 0 => 0x7ccb61ea
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f0000000f000f000f0000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000f0000000ffff0000f0000000faaafaaaaaaaaaaafaaafaaaaaaaaaaafcccfcccfcccfcccccccccccccccccccffff0000ffff0000ffff0000ffff0000faaafaaaf000f000faaafaaaf000f000fcccfccca888a888cccccccc88888888
  | 0, 1 => 0xf000f00000000000f000f00000000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffffffffffff0000ffffffffffff0000fffffcccffff0000ffffccccffff0000f000f000f000f000f000f000f000f000aaaaaaaaa888a888aaaaaaaa88888888fffffcccfcccfcccffffcccccccccccc
  | 0, 2 => 0xf888f888f888f888f888c888f888c888ffff000000000000ffff000000000000feeefeee00000000eeeeeeee00000000a888a888a888a8888888888888888888fcccfccc00000000cccccccc00000000fffffffff000f000fffffffff000f000ccccccccccccccccccccccccccccccccf000f000f000f0000000000000000000
  | 0, 3 => 0xfffffffffcccfcccffffffffccccccccfffff00000000000fffff00000000000f0000000f0000000f0000000f0000000fffff000f000f000ffff000000000000ffffccccccccccccffffccccccccccccffffffffa000a000ffffffffa000a000faaafaaafaaafaaafaaafaaafaaafaaaffffffff00000000ffffffff00000000
  | 0, 4 => 0xffffffff00000000ffffffff0fff0fff0fff0fff0fff0fff0fff0ffffafa0000fafa0000fafa0000fafa0000ffffffff00000000eeeeeeee00000000aaaaaaaaaaaaaaaa8888888888888888fafafafa00000000fafafafa00000000fffffffffccc0000ffffffffcccc0000fffffcccfffffcccffffccccffffcccc
  | 0, 5 => 0xf0f0f0f0f0f0f0f00000000000000000ffffffffffffffff0000000000000000f888f888f888f888f888f888f888f8880000ffff0000ffff0000ffff0000fffffcccfcccfcccfcccfcccccccfccccccc55555555555555555555555555555555ffffff0000000000ffffff0000000000aaaaa888aaaaa888aaaa8888aaaa8888
  | 0, 6 => 0xf888f888f888f888c888c888c888c888fffffcccfcccfcccccccccccccccccccfcccfcccfcccfcccfcccfcccfcccfcccf000f000f000f000c000c000c000c000ffff0000ff000000ffff0000ff00000000003333333333330000333333333333fffffffff000f0000000000000000000a555a555a555a555a555a555a555a555
  | 0, 7 => 0xffffaaaaffffaaaaffffaaaaffffaaaafaaaf000faaaf000aaaa0000aaaa00000000000000000000ffffffffffffffffffffa888ffffa888ffff8888ffff8888ffff00000000ffffffff00000000fffffffff000fffff0000000000000000000f000f000f000f000f000c000f000c000aaaaaaaa55555555aaaaaaaa55555555
  | 0, 8 => 0xc888c888c888c888c888c888c888c888f000c000f000c000f000c000f000c000faaafaaa00000000faaafaaa00000000fffffffff0000000fffffffff0000000fffff000fffff000ffff0000ffff0000fffff000ffff0000fffff000ffff0000f000f000f000f000f0000000f0000000ffffccccfcccccccffffccccfccccccc
  | 0, 9 => 0xffffffffaaaaaaaacccccccc88888888feeefeeefeeefeeeeeeeeeeeeeeeeeeeff00ff00ff000000ff00ff00ff000000f000f0000fff0ffff000f0000fff0fffffffffff00000000ffffcccc00000000f000f000a000a000f000f000a000a000f0000ffff0000ffff0000ffff0000ffffaaa0000faaa0000faaa0000faaa0000
  | 0, 10 => 0x3330333033303330333333303333333fcccfcccf888f888cccccccc88888888fdddfdddfdddfdddccccccccccccccccccccfcccccccfccccccccccccccccccc0333033303330333333333333333333303330333033303330333033303330333ffffffffffffffffccccccccccccccccfcccfcccfcccfcccfccccccccccccccc
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff000000000000000000fffffffff000f000ffff0000f0000000fffff000fffff000fffff000fffff000cccccccc88888888cccccccc88888888ffffffffaaaaaaaa0000000000000000000000000000ffff000000000000fffffc88fc88fc88fc88cc88cc88cc88cc88
  | 0, 12 => 0x5aaa5aaa5aaa5aaa5aaa5aaa5aaa5aaafaaaaaaafaaaaaaafaaaaaaafaaaaaaa0fff0fff0fff0fff3fff3fff3fff3ffffffffccc00000000ffffcccc00000000aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa5555aaaa5555aaaa5555aaaa5555fffffffffccc0000fffffffffccc0000ffffccccffffccccffffccccffffcccc
  | 0, 13 => 0xa888a888a888a888a888a888a888a888ffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa88888888fffff000fffff000ffffc000ffffc000aaaa0000aaaa0000aaaa0000aaaa0000fcccccccfcccccccfcccccccfcccccccffffffff00000000ffff000000000000f000f000f000f000f000f000f0000000
  | 0, 14 => 0xa000a000a000a000a000a000a000a0000fff0fff0fff0fff0fff3fff0fff3fffffffffffa888a888ffffffff88888888ffffffffffffffffffffccccccccccccfaaafaaafaaafaaac888c888c888c888ffffffff00000000fffff00000000000fccc0000fccc0000cccc0000cccc0000fcccfcccfcccfccceccccccceccccccc
  | 0, 15 => 0xfaaafaaafaaafaaa00000000000000000000faaa0000faaa0000faaa0000faaafffff0f0fffff0f00000000000000000fffffffffffffffffafa0000fafa0000ff00ff00ff00ff00ff00cc00ff00cc00ffaa0000ffaa0000ffaa0000ffaa0000fffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000f0f00000f0f00000
  | 1, 0 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ddddddddddddddddddddddddddddddddfffffff0fffffff0ffff0000ffff0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffafffafffafffa0000000000000000ffffffaaffffffaa0000000000000000ffffffffffffffffffff0000ffff0000ffffffffffffffff0f0f00000f0f0000
  | 1, 1 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaffeeffeeffeeffee0000000000000000fafafafafafafafafafa0000fafa0000feeefeeefeeefeee0000000000000000fffffffffffff0000000000000000000fffffffffffffffffcccccccfcccccccffccffccffccffcccccccccccccccccc33333333333333333333333333333333
  | 1, 2 => 0xff00ff0000000000ff00ff0000000000cc88cc8888888888cc88cc8888888888ccccccccccccccccffccffccffccffcc0000ffff0f0fffff0000ffff0f0fffffffffffffffffffff00ff00ff00ff00fffafaf0f0fafaf0f00000000000000000fffffffffffffffff0000000f0000000afffafffafffafffafffafffafffafff
  | 1, 3 => 0xffffffccffffffccffff0000ffff0000f0f0f000f0f0f000f0f00000f0f00000ffff0fffffff0fffffff0fffffff0fff0fff00000fff00000fff00000fff0000ffffffffffffffff0fff0fff0fff0fffffaaff0000000000ffaaff0000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fff0fff0fff0fff0fff00000fff00000
  | 1, 4 => 0xfffffff0fffffff00000000000000000ffffffffffffffff000000000fff0fff0000000000000000f0f0f0f0f0f0f0f0faaafaaafaaaaaaafaaafaaafaaaaaaafffffffff0f0f0f0000000000000000000000000000000000000f0000000f000fffffffff0f0f0f0ccccccccc0c0c0c0ff00ff00ff00ff00cc00cc00cc00cc00
  | 1, 5 => 0x30303030303030300000ffff0000ffff0000cccc0000ccccffffffffffffffffaa000000aa000000f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffff00aa00aa00aa00aaffaaffaa00000000ffaaffaa000000000000ff000000ff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 6 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000ffff0000ffff0000000000000000fffffafafffffafaffff0000ffff0000fffffffffffffffffcccfcccfcccfcccffffffff0000aaaaffffffff0000aaaa
  | 1, 7 => 0xcccccc88cccccc88cccccc88cccccc8800000000ffaaffaa00000000ffaaffaaff000000ff000000ff000000ff000000ffffff00ffffff000000000000000000ff00ff00ff00ff00f000c000f000c000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ff55ff55ff55ff550000000000000000fffffaaafffffaaa0000000000000000
  | 1, 8 => 0xfffff0f0fffff0f0ffffc0c0ffffc0c0ffffffffffffffffffff0000f000000003333333033333330333333303333333ffffff00ffffff00ffff0000ffff0000fc00fc00fc00fc00cc00cc00cc00cc00ffffffffff00ff000000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffcfffcfffcfffccccccccccccccccc
  | 1, 9 => 0xfffffffffffffffff000f000f000f000ffffffffffffffffffffccccffffccccffccffccffccffccffcc0000ffcc0000fafafafaaaaaaaaa0000000000000000ffffffcc00000000ffffffcc00000000fffffffff000a000fffffffff000a000ff00ff00ff00ff00ff00000000000000ffccffccffccffccffccccccffcccccc
  | 1, 10 => 0x33333333333333330055ffff0055ffff0055ffff0055ffffffffffffffffffff00f000f000f000f0ffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc000000000000000000000000f000f000f000f000aaaa8888aaaa8888aaaa8888aaaa8888fff0fff0fff0fff00000000000000000
  | 1, 11 => 0xffffffffffffffff5555000055550000ff00ff00ff00ff00ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f00000f0f00000fffffffffffffffffffff000fffff000030303030303030333333333333333330000000000000000ffffff00ffffff00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 1, 12 => 0xff000000ff00fffffaaa00000000fffffaaa00000000ffffffffffffffffffff0fffffff0ffff0f0f0c0f0f0f0c0f0f0c0c0f0f0c0c0ffff0000cccc0000ffff0000cccc00000000fafa0000fafa0000fafa0000fafafffcfffcfffcfffc0000000000000000ffff0000ffff0000ff000000ff000000
  | 1, 13 => 0xfffffffffffff000ffff0000ffff0000ffffffffffffffff0f0f0f0f0f0f0f0ffffffffffaaafaaa0000000000000000ffffff00ffffff00cccccc00cccccc00ffccffccffccffcc0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0ffaaffaaffaaffaa0000000000000000ffffffffeeeeeeeecccccccccccccccc
  | 1, 14 => 0xffffffffffffffff05050505050505050000ffff0000f0f00000ffff0000f0f0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffffffffffffffff0303030303030303ffffffffffffffff0fff00000fff0000fffffffffffffffff0f00000f0f00000ffffffffff00ff00ffff0000ff000000ffffffff000000ffffffffff000000ff
  | 1, 15 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffffffffffffffff0aaa0aaa0aaa0aaaffffffffa000a0000000000000000000faaaf00000000000faaaf00000000000ffff0055ffff0055ffff0055ffff0055f0f0f0f0f0f0f0f0f0000000f0000000ffff0000ffff0000ffff0000f0f00000fffffffffffff0f00000000000000000
  | 2, 0 => 0xfafa0000f0f00000fafa0000f0f00000fafafafafafafafa000000000000000000003333000033330000000000000000fffffcfcfffffcfcffffccccffffccccffff0000f0f00000ffff0000f0f00000fcccfcccfcccfccc0000000000000000fffff0f000000000fffff0f000000000ffff0000ffff0000fafa0000fafa0000
  | 2, 1 => 0xffffffffffffffff000000005555555500000000000000000000ffff0000ffffccccccccccccccccc8c8c8c8c8c8c8c8fefe0000fefe0000fefe0000fefe000005550555555555550555055555555555ffff0000ffff0000ffff3333ffff3333f0fff0fff0fff0ff00ff00ff00ff00ffffff0000ffff0000fffff000fffff000
  | 2, 2 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0faaa0000f0000000faaa0000f0000000ffccffccffccffccffccffccffccffccffffffffffffffff00000000ffff0000ffffffffffffffffff000000ff000000000000000fff0fff000000000fff0fffcccccccccc88cc88cccccccccc88cc88ffffffffffffffffffff0000ff000000
  | 2, 3 => 0xffffffccffffffcc0000000000000000ff00ff00ff00ff00f000f000f000f0000000000000000000ffffffffaaaaaaaafffffffffffffffffaaa0000faaa0000ffffffffffffffff0333033303330333aa55aa55aa55aa55aa55aa55aa55aa55f555f555f555f5550000000000000000ffffffffffffffffaaaa0000aaaa0000
  | 2, 4 => 0xffffffffffffffffffff0000000000000000000000000000ffccffccffccffccffffffffffccffcc0000000000000000fffffaaafffffaaaffff0000ffff0000fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffffffff000000000000ffff0000f0000000ffff0000f000ffff555500000000ffff555500000000
  | 2, 5 => 0xf0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c032323232323232323232323232323232ffffffffeeeeeeee0000000000000000fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffffffffffffffffffccccccccfffffffffffffffffcfcccccfcfcccccffffffffffffffff00ff00ff00000000ffffffffffffffff0000000000ff00ff
  | 2, 6 => 0xa000a000ffffffffa000a000ffffffff00ff00ff00ff00ff33ff33ff33ff33fffcccfcccccccccccfcccfcccccccccccffffffffffffffffeeeeeeeeeeeeeeeeaaaaa888aaaaa888aaaaa888aaaaa888ffff0000ffaa0000ffff0000ffaa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000fffffffffff00000fffffffffff
  | 2, 7 => 0xffffffff55555555ffffffff5555555555555555000000005555555500000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffaaffaaffaaffaaffaaffaaffaaffaaf000f000f000a000f000f000f000a0000ff00ff00ff00ff00ff00ff00ff00ff0fffff0f0f0f0f0f000000000000000000000000000000000ffaaffaaffaaffaa
  | 2, 8 => 0xffffffffffffffffcfffcfffcfffcfff0000f0000000f0000000000000000000fff0fff0ff00ff000000000000000000ffffffffffffffffffffffffffff000000005555000055550000555500005555ffff0000fccc0000ffff0000fccc0000fffffccc00000000fffffccc00000000fffafffa00000000fffafffa00000000
  | 2, 9 => 0xfafafafafafafafac8c8c8c8c8c8c8c8ffffffff00000000ffffff0000000000ffff0000ffcc0000ffff0000ffcc0000ffffffff55550000ffffffff55550000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fcccfcccfcccfcccfccc0000fccc0000ff00ff00ff00ff00fc00cc00fc00cc0000000000000000000000333300003333
  | 2, 10 => 0xffffffffffffffff000f000f000f000f05550555ffffffff05550555ffffffffffff0000ffff0000faaa0000faaa0000f000a000f000a000f000a000f000a000ffffffffffffffffaaaa8888aaaa8888ffffffffffffffffccffccffccffccfff0000000fffffffff0000000ffffffffffffffffffccffcccccccccccccccccc
  | 2, 11 => 0xfff0ff00fff0ff0000000000000000000000000000000000fffffffff000f0005fff5fff000000005fff5fff00000000ffff0000ffff0000cccc0000cccc0000ffffffffffffffff0fff0fff00000000ccccccccccccccccfcccfcccfcccfcccfefefefe00000000fefefefe00000000ff00ff0000ff00ffff00ff0000ff00ff
  | 2, 12 => 0xffffffffa888a888ffffffffa888a888fff0fff0fff0fff0fff0fff0fff0fff0ffffffffaaaaaaaaffff0000aaaa0000ccccccccccccccccccccffffccccfffff5555555f5555555f5555555f5555555ddddccccddddccccddddccccddddccccf0fff0fff0fff0ff0000000000000000fefefefefefefefecccccccccccccccc
  | 2, 13 => 0xfccc0000fccc0000fccc0000fccc0000ffffffccffffffccccccccccccccccccfffffffffffff0f0ffff0000ffff0000ffffffff00000000fffff0f00000000000000000faaafaaa00000000faaafaaafffffffffcccfcccccccccccccccccccfaaafaaaf000f0000000000000000000ffff0000ffff0000ffff000000000000
  | 2, 14 => 0xffffffffffffffffffffcccc00000000ffffffff05550555ffffffff05550555ccccffffccccffffccccccccccccccccfffff000f000f0000000000000000000fafafafaf0f0f0f00000000000000000fafaf0f0fafaf0f0aaaa0000aaaa0000ffffffffffffffffff00cc00ff00cc00ffffffffffffffffffff0000cccc0000
  | 2, 15 => 0xfff00000fff00000fff00000fff00000f0f00000f0f0000ffff0000fffffffffcccfffffcccccccccccccccccccff00ff00ff00ff00fc00fc00fc00fc00ffffffffffffffff00000f0f00000f0f0000000000000000300030003000300000ff00ff00ff00ff00ffffff00fffffffaaaf000faaaf0000000000000000000
  | 3, 0 => 0xffffffffffffffff0555055505550555f000f000f000f000a0000000a000000000000000555555550000000055555555ffffffff00000000faaafaaa00000000ffff0000fff00000ffff0000fff00000ccccccccddddddddccccccccddddddddffffffffa0a0a0a00000000000000000ffffffffffffaaaaffff0000ffff0000
  | 3, 1 => 0xffffffffffffffffffff00ffffff00fffffffffffff0fff00000000000000000ecccecccecccecccecccecccecccecccfc00fc00fc00fc00fc00fc00fc00fc00c888c88888888888c888c888888888880000ffff0fffffff0000ffff0ffffffffffff0f0f0f0f0f0ffff000000000000ffff0000ffff0f0fffff0000ffff0f0f
  | 3, 2 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0ffffffffffffaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccccccccccccccccccc88888888fffffffffffffffff000c000f000c0000000000000000000fff0fff0fff0fff0ccccccccc888c888ccccccccc888c888
  | 3, 3 => 0xf555f55555555555f555f55555555555fff0ff00fff0ff00f0f00000f0f00000ffffffaa00000000ffffffaa00000000f000f000f000f000f000000000000000ffff0555ffff0555ffff0555ffff0555ffffffffffaaffaa00000000000000000555555505555555055555550555555500000f0fffffffff00000f0fffffffff
  | 3, 4 => 0xfffa0000fffa0000fffa0000fffa0000f00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffff00000fff00000fffffff000000000fffffff000000000fffffcccfffffccc0000000000000000ffff5555ffff5555ffff5555ffff55555555000055550000555500005555000000000000ffffff0000000000ffffff00
  | 3, 5 => 0xcccccccccccc8888cccccccccccc888800ff00ff00ff00ff00ff33ff00ff33ffccccc888ccccc888ccccc888ccccc88805050505ffffffff05050505ffffffffaaaaaaaa88888888aaaaaaaa88888888ffa0ffa0ffa0ffa00000000000000000000000005fff5fff000000005fff5fffffff0000ffff0000ffffff00ffffff00
  | 3, 6 => 0xffffffffffffffffffff0000aaaa0000ffffffffffffffffffcc0000ffcc0000ff00f000ff00f000ff00c000ff00c0005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a000000000fffffff000000000fffffffffffffffff00ff00ffffffffff00ff00fffffffffffffffffccc0000fccc000005550555055505550555055505550555
  | 3, 7 => 0xffffffff0fff0fffffffffff0fff0fff0fff0fff000000000fff0fff00000000aaaaaaaaa888a888aaaaaaaaa888a8883333333322222222333333332222222200000000000000000000fffffffffffffffffffff0f0f0f0ffff0000f0f00000f0a0f0a0f000f000f0a0f0a0f000f000ffffffffffffffff00000fff00000fff
  | 3, 8 => 0xffffffffffffffffaaaaaaaaaaaaaaaafffff000fffff000ccccc000ccccc000ffffffffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000faaafaaaaaaaaaaa0000000000000000ccccccccccccccccc888c888c888c88800000fff00000fff0000ffff0000ffff00000000000000000fffffff0fffffff
  | 3, 9 => 0xfeeefeeefeeefeeeccccccccccccccccfffffcccfffffcccffff0000ffff0000ffffffffffffffffeeeecccceeeeccccffffff00ffffff00ffffff00ffffff00feee0000feee0000feee0000feee0000fffffffffcccfccc0000000000000000f0f0f000f0f0f0000000000000000000ffff0000ffff0000ffff0000f0000000
  | 3, 10 => 0xffffffff00000fffffffffff00000fffaaaaaaaaa000a000aaaaaaaaa000a0000000000000000000ffffffffff00ff00ff00ff00ff00ff00aa000000aa0000000000000000000000faaafaaafaaafaaa0555ffff0555ffff0555ffff0555ffffffff0000faaa0000ffff0000faaa0000ffffffff05050505ffffffff05050505
  | 3, 11 => 0xfcccfcccfcccfccc5fff5fff5fff5fff5fff5fff5fff5fffcdddcdddcdddcdddcdddcdddcdddcddd0fff0fff0fff0fff0fffffff0fffffff00000000000000005555ffff5555ffffffff0000ffff0000aaaa0000aaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff00000000fafafafa00000000
  | 3, 12 => 0xffff0000ffff0000f0000000f0000000ffffffffffffffffeeee0000eeee0000ffff0000ffff0fffffff0000ffff0ffff555f555f555f555f555f555f555f5555000500050005000500050005000500032223222322232223222322232223222000000000000000000ffffff00ffffffffffa000ffffa000ffffa000ffffa000
  | 3, 13 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffcc0000ffcc0000ffcc0000ffcc0000fa00fa00f000f000fa00fa00f000f000faaafaaafaaafaaafaaa0000faaa00000000000000000000fffff000fffff000feeefeee00000000feeefeee0000000000000000fffff00000000000fffff000fffffffff000f000ccccccccc000c000
  | 3, 14 => 0xff00ff00ff00ff00f0000000f0000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00f000f000ff00ff00f000f000fa00fa00fa00fa00fa00fa00fa00fa0000000000aaaaaaaa00000000aaaaaaaa00ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff0000000000f000f000c000c000f000f000c000c000
  | 3, 15 => 0xff00ff0000000000ff00fffffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffff00ff0000000000fcfcfcfcfcfcfcfc0000000000000000ffffffffffffffff0f000f000f000f000f000f000f000f000f000f000f000f0000000000333333330000000033333333cfffcfffcfffcfffcfffcfffcfffcfff
  | 4, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa0000f000f000f000f000f000f000f000f0ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0ff0fff0fff0fff0fff0fff0fff0fff0ffafafafaf0f0f0f0fafafafaf0f0f0f0fafafafafafafafafafafafafafafafa
  | 4, 1 => 0xff0fff0fff0fff0f0f0f0f0f0f0f0f0ff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00000ffff000000000000ffff00000000f0f0f0f000000000f0f0f0f000000000aaaaaaaaaa88aa88aaaaaaaaaa88aa88aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaf0faf0faf0faf0faf0faf0faf0faf0fa
  | 4, 2 => 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fee00ee00ee00ee00ee00ee00ee00ee00ff0fff0fff0fff0f0000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff00ff0fff00ff0fff00ff0fff00ff0fff00ff00ff00f000ff00ff00ff00f000aa000000aa000000aa000000aa0000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f
  | 4, 3 => 0xff0fff0fff00ff00ff0fff0fff00ff00eeeeeeeecccccccceeeeeeeeccccccccfffffffffffff0f0fffffffffffff0f0ff05ff05ff05ff05ff05ff05ff05ff05ffffffffffffffffffaaffaaffaaffaaffff0000ffff0000f0f00000f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0fff0fff0fff0fff0fff0fff0fff0ff
  | 4, 4 => 0xffffaa00ffffaa00ffffaa00ffffaa00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ff00ff00ff00ff00fa00fa00fa00fa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff0aff0aff0aff0aff0aff0aff0aff0aff00ff00aa00aa00ff00ff00aa00aa0000330033003300330033003300330033
  | 4, 5 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ff0fff00ff0fff00ff0fff00ff0fff00ffffffffffffffffffffff00ffffff00000f000f000f000f000f000f000f000fffaaff00ffaaff00aaaa0000aaaa0000ff00ff00ff00ff00aa00aa00aa00aa00ff00f000ff00f000ff00f000ff00f000afafafafafafafafafafafafafafafaf
  | 4, 6 => 0xffaaff00ffaaff00ffaaff00ffaaff00f050f050f050f050f050f050f050f05055ff55ff55ff55ff55ff55ff55ff55ff000000000f0f0f0f000000000f0f0f0fffffffffffccffccffffffffffccffccfafaaaaafafaaaaafafaaaaafafaaaaaffffffffffffffff0055005500550055f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 4, 7 => 0xffffffffffffaaaaffffffffffffaaaaffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000000000000000000003300330033003300fa00f000fa00f000fa00f000fa00f000f0f0f0f0f000f0000000000000000000faaaf000faaaf000faaaf000faaaf0000000ffff0000ff000000ffff0000ff00
  | 4, 8 => 0xfffffffffcccfcccfffffffffcccfccc0f0f0f0f0f000f000f0f0f0f0f000f000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cfffffafafffffafafffffafafffffafaf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffff00ff00ff00ff0000000f0f00000f0f00000f0f00000f0f
  | 4, 9 => 0xff55ff55ff55ff55ff55ff55ff55ff550f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffff0f0fffff0f0ccccc0c0ccccc0c0550055005500550055005500550055000000f0000000f0000000f0000000f000eeee0000eeee0000eeee0000eeee0000f0c0f0c0f0c0f0c00000000000000000fffffffffffffffffcfcfcfcfcfcfcfc
  | 4, 10 => 0xaa88aa88aa88aa88aa88aa88aa88aa8800ff0fff00ff0fff00ff0fff00ff0fffffffffffff000000ffffffffff000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000000000ff00ff0000000000ff00ff00ff00f000ff00f000ff000000ff000000ffffffffffffffffffccffccffccffccffffffffff00ff00cccccccccc00cc00
  | 4, 11 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffff00ffff0000ffffff00ffff00000000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffffccccccffccccccffffffff00000000f000f00000000000ff00ff00ff00ff00ff0fff0fff0fff0ffff0f0f0fff0f0f0fff0f0f0fff0f0f0fefefefefefefefefefefefefefefefe
  | 4, 12 => 0xffffffffffffffffffff0f0fffff0f0ffffffff0fffffff0fffffff0fffffff0ffff0000aaaa0000ffff0000aaaa0000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ececececececececececececececececff00f000f000f000ff00f000f000f00000ff00ff0fff0fff00ff00ff0fff0fff0000f0f00000f0f00000f0f00000f0f0
  | 4, 13 => 0xffffffffaaaa0000ffffffffaaaa0000fffffffffffffffff0f0c0c0f0f0c0c0ffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffffff0fff0fff0fff0fffffcfcfffffcfcfffffcfcfffffcfcffccccccffccccccffccccccffccccccffaaffaaff00ff00ffaaffaaff00ff00ffffffffffffffffa000a000a000a000
  | 4, 14 => 0xffffffffffffffff0a0a0a0a0a0a0a0aaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffffffffffcfcfcfcfcfcfcfcf00ff00ff00ff00ff0fff0fff0fff0fffffffffffffffffff5555555555555555aaaaaaaaaaaaaaaaa000a000a000a000ffffaaaaffff0000ffffaaaaffff0000ccffccffccffccffccffccffccffccff
  | 4, 15 => 0xf0f00000f0f00000f0f00000f0f0000ffff0505ffff0505ffff0505ffff05050000000000000000fafafafafafafafa0f0f0f000f0f0f000f0f0f000f0f0f00ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fffffcccfffffcccfffffcccfffffccc
  | 5, 0 => 0xfcfcfcfcfcfcfcfcfffff000f000f000fffff000f000f000ff00ff00ff00ff00ff00ff00f000f000ff03ff03ff03ff03ff03ff03ff03ff03ffffffff00000000f0f0f0f000000000ffffffff00000f0fffffffff00000f0f05ff05ff05ff05ff05ff05ff05ff05ff00fa00fa00fa00fa00fa00fa00fa00fa
  | 5, 1 => 0xffffffffffaaffaaffffffffffaaffaaaaaaa000aaaaa000aaaaa000aaaaa000fffffffffffffffff000f00000000000eeeeeeee00000000eeeeeeee0000000000ff00ff00ff00ff00f000f000f000f000550055005500550055005500550055ffffffffffffffff00ff000000ff0000fcfcfcfcfcfcfcfcfcfc0000fcfc0000
  | 5, 2 => 0xffffffff00ff00ffffffffff00ff00fff0f0f0f0f0fff0fff0f0f0f0f0fff0ffffccffccccccccccffccffccccccccccffffffffffffccccffffffffffffccccf000f000f000f000a000a000a000a000fffffffffffffffffffffffff000f000ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f0
  | 5, 3 => 0xfffffffffaaafaaafffffffffaaafaaafffffffffffff000fffffffffffff000ff00ff00cc00cc00ff00ff00cc00cc00f0a0f0a0f0a0f0a00000000000000000ffffffffeeeeeeeeffffffffeeeeeeee00000000000000000fff0fff0fff0ffffffafffafffafffafffafffafffafffafcccfccc00000000fcccfccc00000000
  | 5, 4 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaaaa000000000000000000000f0f0f0f0f0f0f0fffffffffa0a0a0a0ffffffffa0a0a0a0fffcfffcfffcfffcfffcfffcfffcfffcfff0fff000000000fff0fff000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffccffcc00000000ffccffcc00000000
  | 5, 5 => 0xe000e000e000e000e000e000e000e000fffffffffff0fff0fffffffffff0fff0ffffffff00000000aaaaaaaa00000000f000f000f000f000f000f00000000000feeefeeefeeefeeefeeefeeefeeefeeea000a00000000000a000a000000000000000000000000000555555555555555500003333000033330000333300003333
  | 5, 6 => 0xf000f00000000000f000f000fffffffffffffffffaaafaaafaaafaaafff00000fff00000fff00000fff00000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff00ff00ff00ff000f000f000f000f00fffffaaafffffaaafffffaaafffffaaaffffaaaa00000000ffffaaaa00000000ffffffffffffffffaaaaaaaa00000000
  | 5, 7 => 0xeecceecceecceecceecceecceecceecceeeecccceeeecccceeeecccceeeecccc00000000ffff000000000000ffff0000000000000000000000000000ffffffffff00ff00fa00fa00ff00ff00fa00fa00ffffffffffffffffffffffffaaaaaaaa11111111111111111111111111111111aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 5, 8 => 0xfffffffff0f00000fffffffff0f00000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffff0f0fffff0f0fffff0f0fffff0f0ffafafafaaaaaaaaafafafafaaaaaaaaa00000000f0f0f0f000000000f0f0f0f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffff00ff00ff00ffffff00ff00ff00
  | 5, 9 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffccffffffccffffffccffffffccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0fcfcccccfcfcccccfcfcccccfcfcccccaaaaaaaaaa00aa00aaaaaaaaaa00aa00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffaaffffffaaffffffaaffffffaaf0f0f0f0f0f0f0f0f0f0f0f000000000
  | 5, 10 => 0xffffffffffffffffaa00aa00aa00aa00fffff0f0ffff0000fffff0f0ffff0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffffffffffffff0f0f0f000000000ff00aa00ff00aa00ff00aa00ff00aa00fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2c0a024c0801c0630140400cc02004003
  | 4, 0, 0 => 0x842002806407c0b0280640781d00c0640700704406406c07018104068020640340600205c0640580700c0640080a0541440080a04c09404802010034014040441040140f00c064038020040340080a0000d403008028064
  | 5, 0, 0 => 0x8402028030194180ac0a0182c50600201c030194180082b0282a50a4020280301940c0700a04406506002028030a141e0080a00c0650480203c0301940200c060982750301b0280604141800803018265060250280301940503c110181050080a0901108d4020880a00c065
  | 5, 0, 1 => 0x8390440609d41e074110183a50480201011041418008390440650080a044380b94180d4340182c506002028370194180080a0d8065060020d4340a94180cc0a00c0650300a018320b940503c1101831506002044300b940c06c0a0182f506c0a01c060b94180082d00c065
  | 5, 0, 2 => 0x6002104470194180084600c065008450280301940a00c060b02751104302811019418108410440650600a00c060b140c1000a0182e50600200403019402028030a82750603f028110f943d0301b02806506002028030a9418020020280650603c0280301943b028110182e5
  | 5, 0, 3 => 0x5807044060414180080a150065060020280614d41800804104115060020d00614940c06c0a144065060021400a0194020281113c0d5060020284e05141b1340a0182e50084c044060b944b008390440650144a044060b9418124110182e5060480280301941802c0a00c065
  | 5, 0, 4 => 0x68020280301941800c060982c50600200c2a0994021740f0440650605c0740301941a008190441050080a16c0d16941b028061642e5060020285801941f0080a04c0650301b028060b94441000a0182e5060020280615d4180080a15806506002028550a94020280614c275
  | 5, 0, 5 => 0x781d044060414180081119c2e5060431980a04541e00841044065060020d4061954640080a00c0650082b0280609d4180082b028065060020e41118d418028111882e511002028030194180082b06406518460028060b94180082b0e406506c4d17c061794180140a00c065
  | 5, 0, 6 => 0x6002064511bd402028111b86d5060020100a00d4181b01d0440650603f028031ad4180080a000065060021a834019418028030a82c501404028110b94180083900c065008350d00609d40c06c060982e506039044060b1418008390442a5008691a0110194180080614c265
  | 5, 0, 7 => 0x307406c0a0194180280614c2c5060020d4730194180080a0a8535060021a83901940211441044065060020280302547200841044065060020ac06099418008350e406506020028710194020281500c0650604301c1101940202803018275060020287001944b0080a044635
  | 5, 0, 8 => 0xe0080104410506002064031dd41800811018765060020285501941800866028035038020280303540c06c0a0a82e503016028030194750080a00c065
  | 6, 0, 0 => 0x30160285104406611448028110182e6060020281101882612c810080a04406606002028110d00660780a074110182e606002028110188060480503c110182e606002044060987f60600a044061f82e60600a044060b07d6060021f00a044066060021ec390440660607a028110a82e6060791e00a0440660584d028110182e6
  | 6, 0, 1 => 0x600217c0a00c2a6060021a80a0185e606002028030182a6060022280a04406618402028110182e606002224110182660080a0a88809c2e60001800803018265060810080a21c06606002028861440660080a04434018276060850080a04406600822028840182e606002028110188360f4020880a04406612c021ec5f044066
  | 6, 0, 2 => 0x600202811018926028062202c09c2e606002210060982e606025028840182e6060020285b0185a60f418008110182660f4180940a04406606002244110182660603f1200a0442e6060020449023c2e606002028110188e611002044060982e6060022340a04406606002028110188c606002028110188b603802028510440d6
  | 6, 0, 3 => 0x609f0080a044066060022780a04406606033028110182f60609d044062702e6060020442a26c2660089a028110182e6060021980a144116060022640a044066060022600a0440660cc9717c110185e60f4020440609827606002028960182e60605f028030182c6060022540a0440660600a044062502e60600202806220936
  | 6, 0, 4 => 0x60021ec11018a860600202811018a760605c074110185e60f4120080f0440660600202811018a66060022940a018886060400140a0182e606048028062202e6060022900a0442e60080a0440609ca360600202811018a260600202811284066060020041101810600845028062202e60080a044a00182760080a0442a09c106
  | 6, 0, 5 => 0x60022c4110d00662c00a044060b02e606002028062207d60601b0080a0181060600202811018af60600202811018ae60600202811018ad60f41e0080a0440660cc972b0110182e6028110182c09c106038810080a0440d60600202811018ab6060110189b0982c6060790080a018886008aa044060982e60600a044060b0a96
  | 6, 0, 6 => 0x6081008680440660607a028062202e6060480281101810606002028110a8b960603f0080a00c0660600202811018b860600206451044776060022dc0a044066060021181101810600845028110181060301810c0a04406606cb617cb50182e606002044b40182660600204406098b36060b20080a044066060020442a0985e6
  | 6, 0, 7 => 0x600204406098c2606802028110185e6060020285b0182f606002028113042e606002028c004406606002028bf0182e60080a044062f82e6008b70281101827606011018260b05e612c02028110182e60a4bd17c11018bc6060022d80a018536060b617c111882e606002028110a85a60600217cbb04406606002028112e82e6
  | 6, 0, 8 => 0x607a0281101810632802028110182e60301b2d8062a02e6060023240a0440660080a21c0609c2e6060023200a0440660082202851044066060c70080a044066060023180a0440660600a044060b05a606005028110185e606002028870182e606002028063142e6060c40080a0442a6060020280330c0660f4290080a044066
  | 6, 0, 9 => 0x80a3481101827604802128110182e60603f028113442e60600204406098d060600233c41044066060022d82b17c066060ce00839044066060020d4460182e6060020700a044066060023340a04406606002028111b42e6060810081904477606002064471dc2e60600202811018cc6060c4028110182c632c02028110182e6
  | 6, 0, 10 => 0x60db00841044066060022f40a00c06600851044060982760600202811018da6060430080a0440660080a0188809c106060d90080a044066060020188826c2660080a0440609c3a6008692d8d8044066060020440635c2660301b2d80a0182e60600a044063582e606025028510440660600202811018d56350d30080a0182e6
  | 6, 0, 11 => 0x60020285101852606002028e80440660580a044061642e60600202811018e7610c0202811018276060020283904406639802028110182e6060e500811018266060022d8e4044066030e3028110182e60600a044063882e60600202811018e16060813800a04406606002028110a8df606002378dd044066008b6088dc044066
  | 6, 0, 12 => 0x7802028510440663c002028110182e6060ef0080a04406606002028840185e606002028110a8ee60080a0442a09c2f606002018880985e60600202811018ed606002028113b00660480203c510440660080a0440609ceb611002028110185e60600202811018ea6204020880a044066008aa02811018e96060021a80a0a82e6
  | 6, 0, 13 => 0x600202811018f460600204406098f362040204406098276008660281109c2e6060023c80a0442a60600a044063b82c6060023700a044066028110182c09c2f606002028030442a606002028062205a6060021a0110182e60608100811018266060810940a044066060021980a0442e60600211c060982e6008f125c5f044066
  | 6, 0, 14 => 0x600a00c110182c6060fb028110182e606002028fa044066060f9028110182e60600202811018f86060020281d00c06600845028110182f6008aa028110185e60605c074110a82e6008dc028110182760f4180cc0a0440660600202811018f760600a044063d82e60601b0080a0182f606002028110a831606002028f50182e6
  | 6, 0, 15 => 0x6002028110a9026078810080a04406606002064111dc2e6060023780a0442a640402044060982e606100028110182e60600a044060b0316048810080f044066060b63fc110182e606048028110182f60600202811018fe6060022d8990446360680202811018fd60a40202851044066060022d8352d0066008fc028110182e6
  | 6, 1, 0 => 0x60020281142c2e6060de028110182c6060110a8260b02e60610a0080a0440660001800839044065008190447709c2e606002028110190960a4bd17c110185e6061080080a04406606002028060c82e606107028110182e6338020281101827606002028840190660600202811019056061040080a04406606103028110a82e6
  | 6, 1, 1 => 0x381b0080a0182e60603f0446b0982e60a4810080a0440660f4180080a16c06606005028110a82e606002029110182e6060024400a04406606002028110190f60607a028110182f601497028110182e606002044060990e60584d17c110185e6060020290d0182e60600a044060b10260610c028110182e606802028110a82e6
  | 6, 1, 2 => 0x6025028110182e6060020281101918606002379170440660603302811018c26009130281101827606116028110182e6060024540a00c0660080a0188809c2f606002010110982e6060200080a044066060020281101914611060028110182e606002028111cc0660680a044060b02e60600244c0a0440660080f044064482e6
  | 6, 1, 3 => 0x6002028062203160080a0440609cbc6060021a80a018106060023c80a018886008110182609c2e60940a0440609c2e60080a04406460276060024700a04406606002028110a87f606002028110191b60600217c114682e60600202811018bc60600225c0a00c0660080a0440609d146060020281101919606002044060982e6
  | 6, 1, 4 => 0x600a044064842e6060020443401826611002028110a82e648002028110182e606033028510440660607c0940a044066060022d8990442a60600a044060b07f606002028110191f606002028890442a60600206441044066000180080a00c2a50605c074062202e606002478112d0066474180080a044066060810082b028066
  | 6, 1, 5 => 0x605c0741101810600845028110187f60080a48c1101827606002028510446360f402028110a8276060b6264110182c606002028470185e60605c0084104406606103028062202e60600a224110182c600018028030182c5488021a40a04406606002028840a82e6060023780a018886060020a8880982e606002028910442a6
  | 6, 1, 6 => 0x60020442a0981060f40a044060b0276060024a80a0440660600202811019296060020281101928612c022d85f0446360600249c0a044066060024980a04406606048028110187f6060020281101925606802028062202e6061240080a0440660600a210060b02e6008b617c111b86d606006220260b02e6060022d82b028066
  | 6, 1, 7 => 0xf4021140a044066060022d92f044066060020d4510d006606002028064b82e606002028110192d6060810cc0a04406606103028110181060f41806c020280660080a0905104406606002028114b006606060008390440664ac02028111b8066008aa028110a82e606005028062202e60a402028110182e63384b0080a044066
  | 6, 1, 8 => 0x6002028062207f60080a104110182760600202811018e96060810080a044636068020281101810606002028030193160f4181200a044066060020d40a00c0662a80a044060b02e606002028112d02a606011018260b0106060400080a0182e6060020284104406606002028110a8b360080a044064c02e640402028110185e6
  | 6, 1, 9 => 0x600202811018536028110182c09cb36060022dc110182660301b2d85f0185e60600202811019366060024d40a144066060020ac0a0182e60080a0440609ce9606002028110189b6060020293404423606002028110a8c260600a044b40182c606002028114cc2e606005028110181060600a0442a0b05e606132028110182e6
  | 6, 1, 10 => 0x60020293d0182e6048180080a00c066060024f00a00c0660600202891018886060020100a0445e6060024ec110182e6060810080a16c06611002028062202e606002044064e82e60600a044060b0c260600202811019396060c72d878044066060024e00a0440660080a0440626c2760603f028111ac5e60080a044064dc2e6
  | 6, 1, 11 => 0x11002028110181060600a044060b0d060080a144110a82762a87a028110182e6510021a40a0440660600234811018266038020040a0442e60600a0446b50c2e606142028110182e650402028110182e606002028110a8d7600940028110182e603005028110182e60f4020280622027606002028110a8d064fc02028114f82e6
  | 6, 1, 12 => 0x30180080a00c066060020281101948602851044060b0276350180080a00c0660600204406098d5606033028110182e6060020294704406606002028110194660600202884018106008aa028062202e60600a0440635c2c6060022d8350d006606002018880981060301b028110182e6060020281101945606002044060983a6
  | 6, 1, 13 => 0x30d3028110182e6060020281153c0660601b0080a1440660cc0a0440609c2e6538023785f0440660614d028110182e653002028110182e60600202806220b36060020285100c066060022d94b00c0660140a03c110182e6060025280a044066060025245f044066060020282a2205e603016044060982e60604300811018266
  | 6, 1, 14 => 0x60020281101953607802028110183a6060480285104406606103028110182f6008aa0281101810606002029520440660600a018880b05e60080a544110182e6038020440d0982e60084502851044066060810080a0442a606002029500440660600204406098eb6060020281118c2e606002028470a82e606002028110183e6
  | 6, 1, 15 => 0x60020d4340182e600959028110182e606002198110982e6060020280f00c0660080a090110182e60095817c110182e61c8810080a0440660600a11c060b02e606002028110195760080a044065582e620402028110a82760600202806220c2606155028110182e6060020d40a22406606002065540442e60600204406098ea6
  | 6, 2, 0 => 0x6048028470182e60080a044065742e60600202806220d060307406cb617c066204021140a0440660080a16c0609c2e600845028470182e606081028115700660a4bd374110182e6000180080a01853540402028110a82e6060023701101826648802028111b806606002028110195b6060025680a0440662040a044060b0276
  | 6, 2, 1 => 0x60022d80a00c066060020d41914406606002029620a82e60301b2d85f0a82e60600202811019616060020296004406606002028110195f6578180080a04406606002028110a90e6038021140a0442e60600202811018fd640478028110182e6060ce008110182660600204406098fe64040a044060b02e6060811200a044066
  | 6, 2, 2 => 0x6004028110b02e60f4180086a0280660600244c1101826659c02028110182e6060025980a00c06603805028110182e6060025940a04406606002028870185e60600202964044066008b6028030182760600258c0a0442e60000c06c0a0182e50600a044060b10e6060020d40a2d00660600502811018316060740080a044066
  | 6, 2, 3 => 0x60605bc0a0182e606025044060982e60600204406460266060020296e04406606002074110d00660600a044060b02e60616d0080a0440665b0810080a0440660080a044065ac2e6060020296a0440661c802028110182e6204020280622027640402028110187d60600202811019696060815a00a0440660080a0442a09c2e6
  | 6, 2, 4 => 0x80a0440624c27606002028110197360600202811019726060020d40a018d7640402028062202e6008aa028110182f603016028110185e60601b0080a0182e606002028110d02a6060025c40a044066038180080a00c066060025c00a04406606002028110189360600202847018106028110182c09c2e60600204406098bc6
  | 6, 2, 5 => 0x60790080a04406606002028110197a606002028110197960600a0a8880b02e60600202811019786061770080a0440660600a044340182c606048028110182e6008350285101827603802028110345e606002028861442a65d802028110182e60f4181701d0440660600202975044066060020281101974600845028110182e6
  | 6, 2, 6 => 0x60020100a2202e60f418044060982c6008b617c24044236060020297d044066060025f0112d00660603f0286b2202e6060021980a0445e6060020ac0a0440661e4020281101827606002028030d006640402028110181061200a0440609c2e606002028062210e60f418008110a826607802044060982e606002028110197b6
  | 6, 2, 7 => 0x60021a80a144066060021041101826606002064111dc5e65b002028110182e606002029820182e60603f028111ac1060600202811019816061800080a0440660601d044065fc2e606002028110197e60cc9717c11018c260f4180140a04406606002028062202e60600a0442a0b01060600249c110182660f41a0080a044066
  | 6, 2, 8 => 0x60026240a04406606188028110182e6060020440626c266060b7028110182c60600202811019876038020285b0342e606011018260b0b3606002028110198660080a0440d6142e60600a044060b0ae60600204406098e9600984028110182e6048020100a0442e6060020100a04410606183028110182e6060022dc0a0442a6
  | 6, 2, 9 => 0xf4180080a210066060020281130c0660f41800806220266060023711e04406606002028d20442a60605c07451044066350020100a0442e6060ce0080a044636060020298d1440660f4440080a044066060020298b0182e6008110189b0982762c002028110182e6060026305f224066060020100a62c2e60600a044066282e6
  | 6, 2, 10 => 0x600a348110182c60600202811018b9606002029930182e60600202992044066061100cc0a04406606002144110a8266060026440a04406606002029900182e60618f0080a04406606002028510186f6060020284e00c066060601980a0442e606002044060985e6060020282a22010606002028110198e606002028110a83a6
  | 6, 2, 11 => 0x600251c1101826606802028510440660080a0440609c5a640402028110182f606051044060982c60080a044066602e606002028110a8eb6060022d9976580660600a018880b01060600202811019956000180082b0280650600a044060b03a603016028110a82e6060430080a0442a6008110182609c5e60600237994044066
  | 6, 2, 12 => 0x380a0440d0b02e60080a044066802e60600a044060b0eb60600267c0a0442e6060050285104406607802028110185e6060431e00a044066060026780a04406667402028110182e6060020299c0440660480203c110185e606043028110182c60619b028110182e606033044060982e606002028110199a606002028116642e6
  | 6, 2, 13 => 0x60020640a00c0660600216c060982e60600202811018df6068810080a044066060020644a0442e606081044060982c6061a7028110182e606002698110182e6060026940a044066060020ac0a104066060250281101906669002028110182e60600202811019a3606081008110a8266060020d40a0d0066061a2028116842e6
  | 6, 2, 14 => 0x605c0080a00c0660080a044066b02e603802028116ac2e60086a0280609c2e6110020285104406606002028062203a6030b617c060c82e60600202811019aa6060023785f21c06606002028d20188860080a044066a42e6060021a80a0182e6060ce0080a0442a6060810140a044066061a80080a04406606002044060995b6
  | 6, 2, 15 => 0x6002044776c02e60600202803018a860080a00c1101827600018008350d0065060ce02811570066060022d803018266038020280d2202e606002029af0182e606002028470187f60600217c11019ae603016028062202e6060430080a01888606019044770b02e6060ce028110182c606002029ad0182e6060661200a0442e6
  | 6, 3, 0 => 0x6002028110a91960080a044066cc2e60f4180080a11c066060020442a0982e606002028114602a606019120111dc2e603016028110181061701d0440609c2e6060022286a028066008b617c110e02e600819114111dc2e66c8180080a00c0660606038c0a0182e60080a0440609c316060026c40a0440660600202803018146
  | 6, 3, 1 => 0x60026e4110185e606802028110182e60600202811019b86060026dc0a044066060026d80a04406606011018260b02e60080a0440609d0260ecb617c110182e6030d41800a0182e6008110a82609c2e60380202811034106060026d45f04406606002028110a8bc6060022d8116d02e60608100806220266060021980a2202e6
  | 6, 3, 2 => 0x6002028116f42e606002028066f02e60140a0440609c2e600845044060982e606002064772202e6060020d45101826607802028110a82e60600202811019bb60601b008060982e648002028110a82e6060021980a04410606002044060989360480203c110a82e6044060982c09c2e6060200080a00c066060026e80a044066
  | 6, 3, 3 => 0xf4180fc0a0446b606002064111dc10606002029c20182e60f40c06cb617c06603802028110345a60600202811019c160611c1200a0440660600249c0a0442a607878028110182e606079008110182660f418028110a82c60780a044060b02e606048044060982e60600202811019c066fc02044066f82e60480f044060b02e6
  | 6, 3, 4 => 0x60020289104406600002028030182750580a01c110182e611002028110182e606002028410442a60603f10c0a044066060022d8990440660f41800804028116060020281171dc460600202811019c36000180080a00c065060020281171806606002028030182760080a0440609c7f6061c50080a045c46060020100a045c36
  | 6, 3, 5 => 0x6002028030187760600a044060b0e960600202811019c9606002028110a89b6008062202609c2e60080a244110182760600a104110182c60600a0442a0b0b3606002064111bc2e6061c8028110182e6008b62641101827606002028110a8e96060021740a04406606002018880982e60f4180080a0440660600202806460886
  | 6, 3, 6 => 0x61ce0080a0440660600233c110d006606002029cd044066061cc0080a00c066008110182609c106061cb028110182e60f4180080a0a888607802028062202e60600202811019ca6060422040a0440660600a0440626c2c607c180080a00c0660480203c062202e6060024540a48c066060020e451044066060ce00835028066
  | 6, 3, 7 => 0x8b617c1113c0d606081008390440660600a044067482e6068020640a0442e60480203c11018106061d1028110182e60600249c0a0188860080a0440609cb360600202803018536060810080a11c0660f418028062202c674002028110182e6060020281171c236060020280304c0660605c074110183a606002029cf044066
  | 6, 3, 8 => 0x600202806220e9675c02028110182e603802028117582e6754180080a0440660600202811019d4653002028110a82e606002028410188860603f028510446b6060c60140a04406606002044060985a6404022d8dc0440660301b2d85f1440660600274c0a0440660600a144110a82c607802028110181060cc97028110182e6
  | 6, 3, 9 => 0x80a0440635c2760600201c110181060600202811019db606002028030186b60080a0440609cd0606081028110a82c60608102811019da6060430281d04406606002028062209b606002029d900c06606002028510440660600a018880b0b36009d8028110182e6060022d839044066060020100a144116060600080a00c066
  | 6, 3, 10 => 0x20402028110182760080a11c0609c2e6060021ec99044066060020e4110182e6060021a8060982e606002064117782e6060810080a0440660600a16c060b02e6060810080402811606002029dd0182e60607a028110185e6060020285b0a82e6060020281113c066060e50080a0440660600202811019dc60480201c110182e6
  | 6, 3, 11 => 0x600202811018656061e5028110182e60f40e0080a0440d60600204406098316060810080a0a8886060027901178c2e606002028067882e60600200c1101826606802064111dc2e60f40c0580a0440660600202811019e16061e02040a0440660600277c0a04406606002028031c406606002028030182c60600202811018f36
  | 6, 3, 12 => 0x600204406099026028110a82c09c2e606002029620182e6009ea028110182e606002028030182660f4180086602811606002028110190e6060020580a00c0660080a044067a42e606081028062202c60606c0080a04406606002028117a00660607406c020280660600a0442a0b02e606081029e704406606002029e6044066
  | 6, 3, 13 => 0x6035028510182c606002028110182e606048028110a82e606002028030180d61701e074110182e60fc0a0446b09c2e612c020285104406606802044060982e6060020100a0442e600845028110a82e606cb617c061642e6060020d40a1442a60080a044064382760601b0080a0a82e606002064111dc7f60480203c11018316
  | 6, 3, 14 => 0x6002028510446d60600203c410440660080a0440609c2e6060020285b0181060f41800819044776060027b00a0440660600a5d4110182c61140a044060b02e6008b617c5b0345a606005044060982e6061eb0080a044066
  | 7, 0, 0 => 0x60022d85f218510a9c18008973785f0440670f418008b602806221c187bc02028110182e7060810080a76411019c180085f044060982e70602517c0a044060b9c180085f028110191870600a044064c42c0b9c18009ee028110182e7060022d8510442a2a1c180d40a044060b02e7008b617c110189309dc18180021ec5f0440674881800811018260b9c18009ed17c110182e7
  | 7, 0, 1 => 0x600202851044060b1c180080a104110182e70600202811019f30b9c18008b617c11019797060b617c2a2202c0b9c1817002028110183a7060024540a04406041c00060020282a2202e6060ce0085f044067c9c180080a044061dc2e7000180080a044340198022d811018a809c5e70600217c0a044062f1c18009f1028110182e706002029f0044060b9c0e008b617c110345e7
  | 7, 0, 2 => 0x480225c0a044060b9c18008b617df7044067030181800a044060b9c18009f6028110182e70600225c0a04406041c1800833028110182e70080a044061dc270b9c18008b617c062210e7060021e00a14411019c18009f517c062202e7060b614411018a80b1c18204027d05f044067060022d85f044065edc18008b6028510442a7060022f40a044060bdc0217c110182609c2e7
  | 7, 0, 3 => 0x600202811019f90b9c18008b617c110a8a370600202811019c40b9c18009f8044060982e7048180080a0442a0b9c000600a018880b02e61e4022d85f0440609dc18008b617c112802a70080a0440609df30b9c3d061032d85f044067060332d811018a80b9c180085f04406425f27060024f00a0442a0b9c022d80a0440609c5e70f5b20089717c11019c022d85f29411018277
  | 7, 0, 4 => 0x8b617c11018271f5c1800a00028110185e706002028110189b0b9c180080a14411570067060b602851044060b1c000f41800811018266060025980a04406179c180080a044067fc2e70480217c0f044060b9c187f80202851044067060027f40a044060b9c1873002028110182e70600217c0a044067f1c18008b6044067edfa7060810099702811019c180fcb617c6b2202e7
  | 7, 0, 5 => 0x60b617c11280060b1dcc0080a0440609c2e70600217c0a48c11019c184f00a044060b02e7060020281101a060b9c180ccb6028110182e7000180080a044a001980006002028110a81060f4180085f028110a9c180085f044068142e7060028100a044060b9c1e0085f028110182e780c180080a0440628dc1800a0217c110182f70f4180080a044060a9c18008b6804110182f7
  | 7, 0, 6 => 0x1e8b617c11018270b9c0217c1101a0509c2e7060028085f044063b9c18008b6044062a1067060024f117046070b9c180091317c11019f270600217c1182a090b9c020885f044067c82e7060b617c110182c28dc180080a218110182e704818028110182c0b9c1800a08044067c82e7060024f05f046070bdc180085f018887c82f7000180080a0440628d818204022d8110a8a87
  | 7, 0, 7 => 0x60022d85f608060b9c18204b6044062a02c7060020580a14411019c18204022d80a0442a7060022d8110a9fa0b9c000600a044060b01060600a044060b20d0b9c18008b6800510453170f41817c0a044060b1cd400897028110182e7061cc2f45f0442a0b9c1800a0c028510440670a4022d85f044062f1c187f8b61e0110182f7060022d85f044065f9c18008b617c1182c2e7
  | 7, 0, 8 => 0x60022d91714411019c18008b6044068402e7030180080a0442a0b9c18008b617c1101a0f7061a20080a044060b9c180098c17c110185e70600280806220a80b9c18008b6028110190670602517c11019f20b9c180085f04406461f27350180080a0442a0b9c0e06002028110185e70600249c5f02811019c187f8022d8dc044067060022da0e044060b9c180080a14411018267
  | 7, 0, 9 => 0x60b617c110182c2b9c18204b6028110182c7060022da14044060bdc182d811019fa0b02e706002028064c4880b9c187f8810080a044067060022d85b018a80b9c1800a1317c110182e70a40217c0a044060b9c1800a1217c110182e706002028510442a0b9c18008b62dc5f0442a7060020281101a110b9c18008b652c110a82e70600217c11019f22f1c180080a074110182f7
  | 7, 0, 10 => 0x6c80225c5f04406309c180080a858110182e7060028000a04406419c1802851044060b02e7060b62dc5f044060b1c180085f02841044067060b652c110182c0b9c00060022dc0a044066060020285104406035c0c0600a044060b02e7038022d85f16c0d0b9c18008b6374110182e735018028110182c0b9c1800a0217c1101a1570600217d1e14411019c022d85f0440d6142e7
  | 7, 0, 11 => 0x600286c0a044060b9c022d82217c110185e70608100a0c02811019cb0008b617c110182e7060028680a044060b9c18008b6864110182e70600286011019f2585c022d8dd0440609c2e7060022d85f21c2a0b9c180080a0440685c2e71800202811018270b9c180085f044067c9fc706002624b617c11019c180080a0440608c2e7060022d80a16c060b9c18620b617c110182e7
  | 7, 0, 12 => 0x60ce008b617c1118dc184f07a028110182e7060028705f044060b9c18009f417c110182e7060020281101931041c182040202811018267060020d40a04406041c180085f48c11019f270605f028110182c2cdc1800811018267e82e70080a76411018270b9c18008b6044062a1fb70f4180085f0442a7c9c18204022da000453170f4180fc0202811019c180080a03c110a82e7
  | 7, 0, 13 => 0x9f417c11018270b9c180280f044060b02e7060b60945f04406179c1800a1f044062a02e7060024f00a018880b9c180080a878110182e7060810080a0442a0b9c3d060022d85f210067060b617c870182c0b9e1d06002028110182e70080a044061ac270b9c18008b617c1130c0677f9010080a044060b9c0006002028870182e60600217c0a0440626dc180080a0440681c5e7
  | 7, 0, 14 => 0x60810080a04406035db20089717c51044067060022d8b5044060bdc180092717c11019f27000180080a3481101981800a2217c110182e706002860110a9f20b9c180080a1441171c067060810085f47811019c18009912d85f0440670618f008b617c11019c1800a21028110182e7060020281101a200b9c18008b617c06220a370f41817c11019f20b1c1206002028062202e7
  | 7, 0, 15 => 0x180080a0188804183d060022da18044067062270080a044060b9c180093c3785f0440670600202811240060b9c182040a044060b02e7030162d85f0442a0b9c180085f044067c92970605c2d878044060b9c0265c0a0440609c2e70622617c1101a250b9c1800a2417c110182e70600288c0a044060b9c0006002028110183a6061032d85f14411019c1800915028110182f7
  | 7, 1, 0 => 0x6002028110189c0b9c180080a144110182a706218044067c82c0b9c18008b617c110a8eb70600225c0a044060bdc000600214411018266060022d85f044068adc180080a044068a82e7060810086902811019c180080a044066142e7060028a411018a80b9c18204022d806220a870600206411018260b9c290085f044067c82e706002028118a0060b9c18008b60442a2a02e7
  | 7, 1, 1 => 0x85f0281101827179c18008b617d9e044067060b6044062a02c0b9c18008b6028110a82e7061cc2f45f018880b9d3f06002028110a82e7060024f00a04406041c0003016028110182e6060020281101a2c0b9c00060430080a044066008b617c1101827169c022d8110a8a809c2e7404022d85f044060bdc3d008aa2d85f044067038180080a16c060b9c1800819028111dc2e7
  | 7, 1, 2 => 0x30180080a018880b9c0003802028110342e6008b617c11019a00b9c18714810080a044067060b617c110182c3adc02028110182c09c2e7060028b811018a80b9c188b4023785f0440670600286011018937c9c000600202811018eb6060028a40a044060b9c022d82217c110190670605c00811018260b9c18204022d80a018887060022d806221fa0b9c120600202811018107
  | 7, 1, 3 => 0x605f044067c82c2cdc180080a0455c0182e7060b6028110182c0b9c18204020281171c067060022da2f044060b9c3d060022f40a044067060022d811018a824dc021e00a0440609c2e7060022b00a044060b9cb6044062a02c09c2e7061a22d85f045a10b9c182d85f0442a0b02f7060022d8b717c06221c022d80a0442a09c2e7038b617c110342c0b9c0006002028110a82f6
  | 7, 1, 4 => 0x2d80a044060b0270b9c180fcb617c111ac2f70600204406098a80b9c181e8b617c870182e78cc180080a044060b9c000600a044060b02f6060028c80a044060b9c18008b617cdc0442a7060022d85f044068c5c1800966028110a82e7060b60945f04406419c18008b68c0110182e76c8810089717c11019c1806c022d8062a02e7060027d45f044060bdc180cc5f028110182e7
  | 7, 1, 5 => 0x1701e0080a044060b9c0c060020281101810706166028110182c0b9c18008b60d40a1440670600202811018520b9cd406002028110181070601b008b6028060b9c18008b629411018a87008b68301101a340b9c1820402028110182a76c81800811018260b9c18730bd374110182e7000182040204406099800060021980a0442e6060022d80a0440624dc1800848028110182e7
  | 7, 1, 6 => 0x60ce008b617c110a9c186a0022d85f04406780c028300a044060b9c180080a044060982e70f4180093c17c1181dc3d0600217c06221f27008b61140a044060b9c18008b68d8110182e7060b617cdc044060b1c180080a03c062202e7030120080a044060b9c180085f02811019067060024f05f046350b9c181e4022d811018a8700018008dc02811019818008b6800114c42e7
  | 7, 1, 7 => 0x38022d85f045ab0b9c1800a39028110182e7060021e80a044060b9c18008b617c11018ee706079008b602811019c02028110182609c2e70603f0080a14411019c1820402028062202e70f4187f8b61e011019c182d85f044068e02e7060022d8a502811019c022da000453109c2e7060028dc0a044060b9c18008e3028110182e7038180080a0442a0b9c182d848028110182e7
  | 7, 1, 8 => 0x60020281101a400b9e3f06002028110182e7060027900a0442a0b9e3e008b6044068f42e7030162d85f018880b9c18008b617c1101a3c7060028ec5f044060b9c0e0600a044060b02e70001800819044770b983d060020281d044067060ce2d85f044060b1c18008b62b01101a3a706002044062a2050b9c00060ce0080a0440660600280811018a80bdc0217c11019f209c5e7
  | 7, 1, 9 => 0x38022d85f034880b9c180080a0440624c2e7060022da4214411019c180080a044068142e7061037d45f044060b9c180cc5f044067c82e7060025a00a044060b9c0c35002028110182e70093c2a85f046070b9c1800869028110182e7060022b011019f20b9c120080a03c110182e7060020d40a044060bdc0217d1e0440609c2e7060029040a0442a0b9c180080a03c11018107
  | 7, 1, 10 => 0x600233c0a0442a0b9c1871402028110182e7060020281181c2a0b9c18008b6044069142e7062440080a044060b9c022d85f3c81101827706241028110182c0b9c1800835028510182e7060020880a044060b9c18008b644c5f0442a7060ce2d85f0455c019c1800a43044067c82e7008b60885f0442a0b9c18008b686051044067008b6018882a0270b9c18008b617c2a2202f7
  | 7, 1, 11 => 0x2d82217c110182c0b9c182d82517c110a82e70600202954044060b9c18008b617c114602a70600217c11019f2419c000600244c0a044066060b617c062202c0bdc18008b652c1101a497060022da48044b4019c0000822028110182e691c180080a044060b9c022d80a0188809c2e7000180080a018880bd818008b6044069182e70603f2040202811019c022a8b617c51044067
  | 7, 1, 12 => 0x6002028510446e019c1206002028110182f7008b63785f0440609dc18008110182609c2e70080a045c7018270b9c18008b617cdc018887060cf028110182c0b9dbf06002028110182e7060025980a018880b9cd40080a03c110182e706081008b617c84019c18008b617c110a8bc780c0283011019f20b9c180085f54811019f27060022d85f02803019c18008b63785f044067
  | 7, 1, 13 => 0x6002028110aa4c0b9c3d060024540a044067060b617c110182c2f1c1a008b617c110182e7060022f45f044a0019c000600202811018bc606002028110182a0b9d2206002028110a82e740cb617c11018270b9c0c350602d85f0182e7060020640a04406179c180080a0440692c2e70001800811018260b980006025028110182e6000180080a044064618180080a928110182e7
  | 7, 1, 14 => 0x53881008b617c11019c1817002028110185e7480022d85f0442a0b9c3d0600225c0a044067060022d85f0464d019c1800835028110190270080a044060a8270b9c180ccb617c110185e7008b60281101827041c18009f4044062a02e70000204406098270b98180080a044063442e7060022d8110189b099c18009ba2d85f0440670600202807044060b9c18204022da18044067
  | 7, 1, 15 => 0x60022d85f019bc0b9c000480203c110182e6060022d811019fa0bdc1800a4f17c119302e7060022d85f04406939c18009f4028110182e7061cc2f45f044060bdc18009170440681c2e7060022d85f48c110a9c1800966028110181070601e0080a044060b9c3d404022d85f044067038180080a018880b9c18008b617c11019bb748818028110182c0b9c81008aa2d85f044067
  | 7, 2, 0 => 0x60b617d23044060b1e03008b6830110185e7060022d85f04650019c180085f044067c9617000180080a48c1101983d060b617c110a82c7060022d81101826179c18008b6044062a05a7061fe2d87814411019c000f4180080a0442a6030180080a044060bdc180085f028110189370001e0080a044060b981800811018770982e7048180080a044060c5cd406002028110182f7
  | 7, 2, 1 => 0x60024f05f046570b9c18310022d811018a87060020281d14411019db206002028110185e70600217c1101a560b9c0e008b617c110345a7954180080a044060b9c180080a044069502e70f418009f517c11019c180080a0440694c2e70600249cb617c110a9c18008b69485f044067060029440a14411019c1800a41028062202e70600202811018a8179c18008b6044063b9fa7
  | 7, 2, 2 => 0x6002904de17c11019c1800a58028110182e7060022d91317c06221c1873002044060982e7008b60885f018880b9c180085f2940a044067061c5008b617c11711c02028110182794c2e70f4180fcb617c111adc180a402028110182e70003d0600a044060b181203802028110182e70a4022d85f0442a0b9c18008b6028110185a7060ce1800202811019c0e0600202811018107
  | 7, 2, 3 => 0x290080a044060b9818008cf028062202e7060022d91721c060b9c1800a5c2d85f044067060022d85f045c7711c180fc02028110182e70600202a5b044060b9c18008b617c870182f7060029685f044060b9c1800a59028110182e7060020440626c260b9c181e40217c0a044067061cc0080a044062f1c18008b617c5b0185e7061032d85f0440628dc000600249c0a044066
  | 7, 2, 4 => 0x607a17c0a044060b9c1800a5f02851044067060b617c110a82c2cdc1897802028110182e7000180080a10411019818008b617c06220bc7060022d85f0442a3a5db206033028110182e70fc0202811018270b9c182d82517c062202e7008b617c890440609dc18008b617c064608870600217c0a044061f5c292d85f044060b02e70600a044060b25d0b9c180080a03c110182f7
  | 7, 2, 5 => 0x6002454b617d23019c180085f0440624df270600202a63044060b9c182d85f044060b0e97060022da18044060b9c000600202811018e960600286011019f20bdd2206002028062202e7060022da42044060b9c1800a6217c110182e70f41800a02044062a1c180085f044069842e7060020281101a600b9cd403802028110182e7008b617c84018270b9c1206005028110182e7
  | 7, 2, 6 => 0x7f9012d878044060b9c1899802028110182e7060022d8dd044062f1c3d060022d85f0a88870085f0440624df209dc022da180440609c2e70606000811018260b9c0006002028110189b6060029940a044060b9c1800811018a87c85e7038180080a04406169c1800a64028110182e70f4180080a044064c5c000600a044060b0b360f4180083502811019c0c058b617c110182f7
  | 7, 2, 7 => 0x6002028111b8060b9dd0008b617c110182e70608100a5f02811019c180080a044069a02e7060022d85f045c708dc000f4180080a01888606002044061ac260b9d01008b617c51044067060028a45f04406179c18008b617dcd0440670600202811019f2179c18008b61a80a0182e70600217ca5044067c9c18009d9044060982e706267008b6044062a1c02089f417c110182e7
  | 7, 2, 8 => 0x6081008de02811019c0006002028510442a6060020640a0442a0b9c189ac02028110182e70600249cb617c06221c022d85f044b4018277060024d40a044060b9c180085f044067c87d7008b617c11018272cdc18095f417c110182e7060020281101827179c022d85f0442a09c5e7060029a80a044060b9c1800a69028110182e70f4182d85f018880b1e0306002028110185e7
  | 7, 2, 9 => 0x60332d85f0442a0b9c18009f517c51044067060022d80a00c11019c1889802028110182e7000020281101827179818008b617e6e0440670f4120600202811019c1800997044060982e70a4022d85f018880b9c18008b62b0110a82e7060020281101a6d0b9c182d85f144110a82c7060029b00a044060b9c332d89717c110182e70f4180093c02811019c1800a00028110182f7
  | 7, 2, 10 => 0x530022d85f0442a0b9c180fcb617c510446b70001802851044060b181800811240060982e7060022da430442a0b9c1806c022d85f0185e70600202a70044060b9e6f06002028110182e70605c0080a0442a0b9c022d85f0440609cc2706019028110182c0b9c18008b602811018317060022d819045310b9c18008b63c80a0440672d85f044060b027179c181e85f044067c82e7
  | 7, 2, 11 => 0x605c028110182c0b9c1800811018260b02e7060020281101a720b9c180098c17c110182f7060020281101877179c18008b617c06220e9706002044060989c0b9c189c402028110182e740481008b617c11019c180085f044060985e7000180cc0a044060b98182d8ac044060b02e775418008b617c11019c18170b6074110182e7060022d85f04406751c18008b637811018a87
  | 7, 2, 12 => 0x7f8b61e011018270b9c180080a0442a2a02e706002028119cc2a0b9c29008b6374110182e70605c1e00a044060b9e03008b6830110a82e7060021e011018260b9c182d85f018880b0b370600202811019b00b9c3d060022d811019fa7060022d8de02811019c1800a51028110182e7060022d8110a8260b9c024f0aa028110182e7060b690c110182c0b9c180099702811019fc7
  | 7, 2, 13 => 0x60191200a044060b9c3d060022d94b044067060020140a044060b9c189e002028110182e7060812d85f0442a0b1db206002028110a82e70f40c0600202811019c18008b617c1101a777060022d85f046760b9c18008b617e750440670001820402028110a983d350180080a0440670600217c1101a740b9c18008b602811019027060022d89914411019c0206445028110182e7
  | 7, 2, 14 => 0x60022d85f0444f019c1802811018a80b02e7068022d80a044060b9c180080a0442a78c2e70627b0080a044060b9e032da0c044060b02e70627a2040202811019c1800a0214411018a87061cc0080a04406179c020281d0440609c2e7060b6044060982c0b9c18204027d45f044067008b617c11018d709dc1800a79028110182e7060022d85f0440676dc022d85f0440609cd07
  | 7, 2, 15 => 0x60b680025045310b9c180080a0440681c2f70600283011018260b9c00060020285b0182e6060022d81101a7c0b9c1800801028110182e7060052d80a044060b9c022d82217c110182f70600202851044064c5db20600a044060b02e7060023c80a044060b9c181e8b617c110185e70601b0080a044060b9c0006081028110182c60603f00819028110b9c18008b617c5b0a82e7
  | 7, 3, 0 => 0x600202851044b4019c1800a00028114c42e7204022d85f0440609dc180080a044069fc2e70627e2d85f044060b9c18008de028110182e700a5f02811018270b9c1800819028062202e7060b61e01101a400b9c1834c02028110182e706081008b626411019c022d85f0188809c5e7060022da7d17c11019c1800816044060982e70f4180080a03c11019c182d85f16c060b02e7
  | 7, 3, 1 => 0x60022d85f04406785c18204020d40a0440670605c0080a018880b9c180093c02851044067060022d8dd04406179c180085f04406a042e7060600080a04406179c022a8b617c870182e70600204406034260b9c18008110a8a87c82e70600217c1101a800b9c180080a118110182e7060332d85f018880b9c180080a044066f82e70608100a02044062a1c18008b6028110187f7
  | 7, 3, 2 => 0x60020640a04406041c18a1802028110182e706002a145f044060b9c180080a764110185e70600280811019fa0b9c00060022d80a00c066060022d884018a80b9c1800a8417c110182e7048180080a14411019c18009977d0110182e706002a0c0a044060b9c1820402028110193170f40c058b617c11019e82008b617c110182e706002028110193e0b9c18008b690c062202e7
  | 7, 3, 3 => 0x80c022da0c018880b9c18008b6028840182e70600217c1181e8a0b9c180080a0442a6842e7060022d806220260b9c18008b6028910440670600217c11019f2a25c44008b6028110182e7060022da8817c11019c180080a044061ac5e70f4022d811018a809dc1800a2917c110a82e70f40e008b617c11035c18044062a1f20b02e706081008b617c2a221c18008b6a1c5f044067
  | 7, 3, 4 => 0xf4022d80a0440609dc18204b617c062202c70605c0080a04406041db206002028062202e70600217cf202811019c1800835064110182e70600217c1101a8b0b9c181d01b008b617c067060b617c110a82c0b9c00060810080a018886060021340a044060b9c1800811018a824df27000180080a0442a0b98180080a018882a02e706002028110a8270b9c18009f417c110185e7
  | 7, 3, 5 => 0x6fc1800811018260b9c180080a128110182e7030180080a14411019c18204024f00a0440670f4180096602811019c18008b617c110a89370600a044060b0270b9cb617c110a82c09c2e706081008b665011019c000080a0442a09c2e60627a0080a044060b9c18008b617c110190e706002045c7018260b9c18008b614411019fa7060027d45f044060b9c188a45f044060b02e7
  | 7, 3, 6 => 0x60022d8112d0062a1c180093c52c110182e7060022d81101826041c18008b6044062a0b37060024f05f21e070b9c18008b60442a2a05e7008b617c110190e09dc29008b617c110182f70601b008b617c2a0b9c180080a14411018d77048182040202811019c12008b6830110182e7009f517c11018270b9c1800a00028840182e70600202811018937c9c000600a044060b02e6
  | 7, 3, 7 => 0x6002028110182c179c000601b0080a0182e66c8180080a04406041c180080a044770a82e7060b617c11018930b1c0006002028110189360fcb617c111ac270b9c4b008b617c51044067060023785f02811019c1800845028110182e70000a044060b0270b98180080a044062a010706002044060a8260b9c180080aa30110182e706002800114c5f20b9c022a8b6028110182e7
  | 7, 3, 8 => 0x600202891044060b9c180080a04406a382e7060b617d75044060b1c3d038180080a0440670600202a8d044060b9c18008b6044062a0c27000021140a044060b9818008b6028112d006706079008b617c110a9c1827402028110182e7060022d80a044062cdc182d811018a80b05e7060022d899044060b9c18008b6028110a85e7060020281101a3d0b9c00060020d40a144066
  | 7, 3, 9 => 0x6002018882a1f20b9c181e4b617c110182c7030182040202811019c1873002028110a82e7000181e402028110198182d80a044060b05e7350182040202811019c180080a0440626c2670600280811018a80b9c187f802028110185e70600a044061dc2c0b9c292d8bd17c110182e706081008b6044067e9c0006048028110182e6060020280f14411019c18008b645c11018e97
  | 7, 3, 10 => 0x83502811018270b9c180080a218110a82e712c81008b617c11019c18008b617c110d0067a3c180080a044060b9c1800a02028110182e70600217cf2044067c9c0280811018a809c2e7060792d85f1e011019c180080a044064c42e7058b61345f044060b9c18008b617c510446d7060810080a14411019c18204022d94b044067060022d80a04406309c180080a044064482e7
  | 7, 3, 11 => 0x603f00811018260b9c180080a0188809c2e7008b617c2a220270b9c18008b6044062a2777060022d85f21851019c180080a044060985e7060020580a04406179c18008b60440635ca87060027d45f0440628dc0c058b617c51044067060028a45f018880b9e9006002028110182e7060022d811018a8341d2b06002028510440670080a044064c4270b9c187300a044060b02e7
  | 7, 3, 12 => 0x60022d994044060b9c18008b617c5b0185a70f4182d82517c11019c18008b602811018d7706002028112d0060b9c18008b62345f044067060420080a044060b9c18008b602811018d07061a20080a0442a0b9c18204022d8d8044067008b614411018a809dc18008de17c11019f27060810080a03c11019c0e008b617c510440d7062910080a044060b9c18008b645c110185e7
  | 7, 3, 13 => 0x60022d85f26411019c18008982d85f044067060022d8ac044060bdc022d80a14411018277048180080a044060b9c1818002028110a82e70600217c0a22411019c18008952d85f044067a50180080a044060b9c18008b617c0622093706002028110180d179cb617c062202c09c2e7060024f00a044060b9c180080a04406a4c2e70000202806220270b9a9206002028110182e7
  | 7, 3, 14 => 0x18008110189b099818008b6028062205e706060028110182c0b9c180080a0446b0a82e706002028061dc880b9c18204022d811018a870600217c0a210060b9c120080a0440609c2e7060020281101a0d0b9c180096602851044067060020281101827041c180080a764110a82e70093c02811018270b9c180ccb617c110182f7060025980a04406341c1800a95028110182e7
  | 7, 3, 15 => 0x80c022da0c044060bdc1800997028110a82e7060022da96044060b9cb02d85f044060b02e7060022d85f044062b9c18204022d80a044067060022d80a11c060b9c180086a028110182e70600a764110182c0b9c81008b6044062a027703881008b617c11035c18009f417c110a82e70000202811018270418181e4022d85f018887060022da0004531419c1818078028110182e7
  | 7, 4, 0 => 0x600202811018590b9c0006002044060985e60300202811018270b9c18008b617c110a85a706002a600a044060b9c180080a044061dc1073500202811018270b9c18008b617c110a8b97008aa17c0a044060b9c81008b6028110182770600202811018d70b9c187d05f044060b02e7038180080a14411019c1873002028062202e7030180080a044060b9e9706002028110182e7
  | 7, 4, 1 => 0x60020298d044060b9c0006002028110185a66c80225cac044060b9c180080a0442a0b02e70600202811019da0b9c180085f22411019f270600217c0a044b4019c180085f028110a85e7060810080a04406439c180080a4d051044067008b617c11018be0b9c180080a044060a85e70080a14411018270b9c1865c0a044060b02e7060810096602811019c022d94b0440609c2e7
  | 7, 4, 2 => 0x60022d8c917c11019c18008c82d85f044067060020285104434019c180085f210067c82e7060022d811018a8439c1800a99028110182e70605f028110182c179c18008b6360110182e7060c7008b617c11019c1800a4117c11280067061cc0080a04406041c180080a0440623c2e7060021e00a0442a0b9db20cc9717c110182e7060b617c110182c169c182d8110a8a80b02e7
  | 7, 4, 3 => 0x600207411018260b9c810080a0440609c2e7060b60945f14411019c18008b617c11018d57060022d80a04406439c180fcb617c113442e7060020640a045310b9c180080a04406a682e70600233c0a14411019c18008b617c111b42e70603f2d8111aca80b9c182d80a0442a0b02e7038182040202811019c18008b617cd204406706002028110186f0b9c180085f02811018c27
  | 7, 4, 4 => 0x60020281101a570b9c18008b617c110a8df706002028061ac880b9c180080a044068242e7008aa17c11019f20b9c180080a04406a282e7060022d85f04406369c1800a0c028110a82e7061fe1e00a044060b9c18008b6044062a02e7060022d91704406a71c180fcb6028111ac2e7a6c180080a044060b9d2b06002028110182e7060d9008b617c11019c181700a074110182e7
  | 7, 4, 5 => 0x4fc180080a044060b9c180085f0442a7c85e70603f0080a04406179c18009f417c062202e7058b617c11018590b9c022d811018a809c2e7a78180080a044060b9c18008b617c11018e77060020640a044061fdd220600202851044067060022d804028110b9c180080a0442a0982e706002a740a044060b9c18008b68d8110a82e7060b617c11018e20b9c1800816028110a82e7
  | 7, 4, 6 => 0x6002028110342a0b9c1800a5f044060982e7000180086a028060b98022d80a0440609c2e706002029d904406041c1802811018260b02e706081008cf02811019c1800a14028110182e7060b6800114c42c0b9c022d85f0440609ceb70620c028110182c0b9c1878002028110182e70600217c112d0067c9c18008b617c11018ea7060600080a04406041c18008b6028110182e7
  | 7, 4, 7 => 0x600a044060342c0b9c18008b617cf50182e7060022d85f044063d1c180080a79c110182e70600202811019430b9c180085f028062205e7a7c180080a044060b9c1836c810080a04406706002028110190e0b9c3d060020640a044067060025980a044060b9c18008b617c062205a7060022d82a220a80b9c180085f044067c8c2706002028110186b041c1817c11019f20b05e7
  | 7, 4, 8 => 0x60ce008b626411019c0e06002028110182e70606000835028060b9c187f878044067c82e7000180080a044060c583d0605c0080a044067060021e00a018880b9c000600202803044066060b6018882a02c0b9c1800aa0028110182e7060022d80a0a8880b9d22060810080a044067060022d80a04434019c180080a018880b02e70600204406099be0b9c025980a0440609c2e7
  | 7, 4, 9 => 0x610a008b617c11019c18008b6028110a810700018008110a8260b98180080a4d0110182e70f4180080a044062a1c180080a044060b0107060022d85f018320b9c0e0080a0440609c2e70f418008b604406099cce008b617c11018277060022d85f21006419c18008bd028110185e706104008b617c11019c182d80a018880b02e7000181701d044060b98180080a045c70a82e7
  | 7, 4, 10 => 0x6002a880a044060b9c1800a0217c110185e70600202806220260b9c1800816028062202e7060022d85f0440643dc18008b6801312202e70600217c1101a050bdc1800a0c028062202e7068180080a044060b9c18009e4028110182e7000180080a044064098180080a04406a842e74040217c0a044060b9c3d6c8180080a044067060021e00a04406041c180281171c060b02e7
  | 7, 4, 11 => 0x6002028110197f0b9c180093c17c1181c5e70600217c06221f2179c0006802028110182e60600a044060a82c0b9c180080a044340182e7060600fc0a044060b9c180080a04406a942e70381b008b617c060b9c182d80a044060b0107a90180080a044060b9c18028110182c92c2e70f418008b617c5b019c0006011018260b02e606002a8c0a044060b9c180080a044066ac2e7
  | 7, 4, 12 => 0x680202811018770b9c022d85f04406460277060020100a044060b9c180080a04406a9c2e7060db0080a044060b9c180080a04406098107060020580a04406041c0233c0a0440609c2e70609d00811018260b9c022d85f0440609d1470600202806034880b9c180fc0a044061ac2e7060022d94b044063adc0006005028110182e60600202811019de0b9c180080a04406a982e7
  | 7, 4, 13 => 0x110180080a044060b9c180080a04406aa82e706002028110180d041d220080a0440609c2e74040217c11019f20b9c180fc02028110a82e706002044064c4260b9c1800835044060982e7060020281101aa90b9cd4060600080a0182e7000180080a044061fd83d06002044062a1f27060020281101a4c0b9c180080a04406aa02e7060020640a14411019d1d060022d85f044067
  | 7, 4, 14 => 0x60022d80a044060e9c3d06002028110182770600265c0a044060bdc3d008b617c110a8277000440080a044060b98180080a7e0110182e7060022d80a34811019c180080aab0110182e70603f028110182c0b9c00060022d8990440660f41800a2917c11019d44060810080a0440670605c0080a14411019c00000180080a00c06506002029c7018880b9c1800aab028110182e7
  | 7, 4, 15 => 0x3d0080a0440609d8180080a14411018a87060810081902811019c0e008b60440d2a02e7060020640a11c060b9c180085f0442a24df27060022d85104406099c18008b6860110a82e7060ce0080a14411019c180080a0182a2202e7060020281101aad0b9c18008b6028062201070001800806220260b98000600202891044066030162d811018a80b9c18008b617c51044637
  | 7, 5, 0 => 0xf41806c022d85f019c022d85f09051044067060022d85f0452c019c1206002044060982e74ac022d85f0446e019c0c0080a044060342e70600a044060b2600b9db20600202851044067060020281101a5d0b9cce12c022d85f044067030162d80a044060b9c3d2d85f044060b027706043008b602811019c180093c044060982e7060029900a0442a0b9c18008b617c11019287
  | 7, 5, 1 => 0x60600281d044060b9c18204022d85f0446370f4180080a044061ddc180080aabc110182e706002028110182a041c18008b617c41044067060022d85f0442a2cdc0006002044060981060605c2040202811019c18008b617c064b82e70381800819028110b9c0e008b6028110342e70605f0440624df20b1c1800897028110185e7060b6860110182c0b9eae06002028110182e7
  | 7, 5, 2 => 0x600214411018260b9db2060810080a0440670f4187300202811019c0c06002044060982e7008b617c11018273a5c182040202811018a873501800811018260b9c18008b617c110189b7060022d85f4d01108dc18730bd17c11018bc706081008b604406099c18008b61980a0442e7060ce2040202811019c000600202811018b36062b10080a044060b9c180080a04406ac02e7
  | 7, 5, 3 => 0x600203c11018260b9c18008b617c110a8d770f4022d85f0188809dc18008110182623c2e7060022d819044770b9c18008b617c110a8d074fc022d85f0453e0b9c18338022d80a044067060022d811018a8acdd4406002028110182e7062b20080a044060b9c1800851044062a1f2706081008b617c5b019c180098c044062a02e70603f0080a018880b9cb617c110182c09cb37
  | 7, 5, 4 => 0x60b617c110182c341c180080a14411018277008b617c510442a09dc000600202811018d062a87a2d85f044060b9c1800819028110182e70600217c06220937c9d44008692d85f044067060022c40a14411019c18008b6860062202e70603f0080a04406041c1800ab5028110182e7060b617c111ad430b9c18008b6ad0110182e7060028a45f14411019c180080a074110a82e7
  | 7, 5, 5 => 0x60022d85f0454f019c1806c022d85f144067060022d85f018882cdc1800ab6028110182e7060022d85f04406521c3d06002029d90440672d85f144110182c09dc1817002028110182e70608100811018a87c9c000080a144110182760081902811018270b9c3d060600080a044067060b617c11018d70b1c000600202811018d760301b2d85f044060b9c1820402044060982e7
  | 7, 5, 6 => 0x600202811018a80b9c180080a044069cc2e7060022d85f0440654dc180080a144110187770080a0440609eb70b9c1833802028110182e7060020281101ab80b9c18204028a45f0440670f418009f417c11019c18204022d85f0442a71700202811018270b9c18008b617c1118c2e7060022d8dd04406725c0e00816028110182e70f4180080a044061adc180080a04406adc2e7
  | 7, 5, 7 => 0x6c80202811018270b9c1800966044060982e70600202811019e30b9c00204020281101827606002028110a93e0b9c0202811018a809c2e703802028110180d0b9c180085f02811018eb7060022d811018a87f1db206002028110182e7000182040202811019818008b617c110195770600202811019d60b9c182040202811018277000180080a11c060b9881008b617c110a8277
  | 7, 5, 8 => 0x60025bc0a044060b9c000600a0442a0b02e6060022d85f5882a0b9c18008b617c110a90e70600202811019180b9c0e06002044060982e7060810080a10411019c180080a074062202e7060810080a044061ddc18008b617c06220d07008b617c5b018270b9c1800866028110182e70f4180080a044060b1eba06002028110182e7060020281101ab90b9c812d85f044060b0277
  | 7, 5, 9 => 0x60022d85f21c06179c3d060020580a044067060022d85f0442a0b9c18008b617d6404406700811018a87c8270b9c000603f028111ac2e6060020281d04406041c1800819044061dc2e70000c06cb617c060b98180080a04406af02e706002aec5f044060b9c182d85f044060b10e7000180080a0440643981800811018a87c82e7060810080a04406711c181d0022d85f044067
  | 7, 5, 10 => 0x202811018270b981800835028110a82e70080a0440609ebd0b9c3d06002028110180d70600233c11018260b9c0006002028110182e6204022d85f0188809dc180080a04406af42e7008b617c110a8270b9c180080a044066842e70600202851044061adc18008b1028110182e70001800804028110b98180080a144110182370f4180080a04406099c18009652d85f044067
  | 7, 5, 11 => 0x18008b60d45f144067060602040202811019c180080aaf8110182e70600249c0a044060b9cb617c110182c09c2e7
  | 8, 0, 0 => 0x3018204022d85f044068061cc008b617c110a82e8000181e4022d85f04406735018204022d85f04406800018008b6028110185e7061fe008b617c110185e80600217c110180d7c82e8060022d85fafc110182e800018008b617ca5044067000180080a044061dc2e70600217c0a044060a82e8060022d8bd028110182e8060022d85f028110181080f40e060022d85f044068000180085f044060982e7060022d85f1e0110185e8
  | 8, 0, 1 => 0x60022d85f830110185e84ac18008b617c51044068060024f0b617c1181c2e8060022d85f018887c82e8008b617c110193109c2e8061cc2d85f044060b02e8060022d85f218110a82e80001873002028110182e7a3c18008b617c110182e8062c0008b617c110182e806002808b617c110182e80600217c11018937c82e80600217c11019f28142e8060022d85f044064c42e8060022d83517c110182e806081008b617c51044068
  | 8, 0, 2 => 0x22d85f0188809c2e7060022d80a074110182e8060022d85f044b40182e8061a2008b617c110a82e80600217c1171c067c82e806291008b617c110182e80f418008b617c1101a078060022d85f0188809c2e8060022d85f044068d42e880c18008b617c062202e806002058b617c110185e8060022da4817c51044068000181e8b617c110182e7000180085f044068142e706002454b652c110182e8a4018008b617c110182e8
  | 8, 0, 3 => 0x60022da0017c51044068060022da5f044062a02e806002598b617c51044068060022d85f764110a82e80093c2d85f0440609c2e806002598b617c11018d0806002a54b617c110182e8060022dac2044062a02e80603f0085f028110182e80600217c110182a7c82e8062c1008b617c110182e804818008b617c110182e806060008b617c110a82e8a5018008b617c110182e8060022d85f044060345e8060024f0b617c110182e8
  | 8, 0, 4 => 0x60022d85f044062a02f8a5c18008b617c110182e8060022d99717c110a82e8060022d85f04406b0c2e806002454b6044062a02e8000180080a044061ac2e7060022da5f028110182e8060b617dd9044060b02e8000180080a764110182e7060022d811018a89fc2e8060602d85f1e0110182e80622d008b617c110182e8060602d85f044060b02e8060022d85f0446b0a82e800018008b6374110182e70001818002028110182e7
  | 8, 0, 5 => 0x6081009662d85f044068060022d85f044061642e8060022d85f044063b8a8806002454b6028110182e80001800997028110182e7030022d85f0440609c2e8008b617c1101827b0c2e8350022d85f0440609c2e8060022d897044062a02e86c818008b617c110182f8060022d85f0440635c2e806002454b617c11018eb803818008b617c51044068061cc008b617c062202e800018009f417c110182e703018008b617c110182e8
  | 8, 0, 6 => 0x61cc008b6374110182e8000180085f028110185e7060022d85f1e0110a82e800018008b60442a2a02e7060022f45f028110182e80603f0085f044067c82e8060022d85f0442a0b02e806002904b617c51044068060022d897028110182e806081008b617c110190e8060022d85f4d05104406806081008b68005f044068060022d85f028110182f8060022d85f044060a85e8008b617c510440609c2e8060b665c5f044060b02e8
  | 8, 0, 7 => 0xa6c18008b617c110182e84ac18008b617c110182e8000182d80a044060b02e7204022d85f0440609c2e8060024f05f0440681c2e8060022d9f517c110182e8060022da0117c110182e8062c5008b617c110182e8060022d85f1441101a0780001800878028110182e703818204022d85f044068000182d811018a80b02e7060022dac417c110182e800018008b6028110a82e7000180080a044060b02e706002a64b617c110182e8
  | 8, 0, 8 => 0x60022d85f044067c82f848818008b617c51044068060022da9d17c110182e8060022d85f1441128006806002058b617c110a82e8060022d85f0440695c2e8060022d85f0186b2202e8060022d85f044068242e8060022d85f04406a282e80608100a412d85f044068060022d85f830110a82e806002b18b617c110182e8060022da4817c110182e8061fe2d85f1e0110182e80600217c11828067c82e8060022d811018a88f42e8
  | 8, 0, 9 => 0x60022d85f0440d0a82e8000180085f044067c85e7060024f0b617c870182e8060022d811019312a02e8060022d85f0440609c2f806081008b617c1101a078060022f45f044067c82e8000180080a044060982e7060022d85f850110182e80001800816028110182e780c18008b617c110182f8060b617e0c044060b02e800018008b6800114c42e70001800a0c028110182e74fc18008b617c110182e80603f008b617c110185e8
  | 8, 0, 10 => 0x9662d85f0440609c2e80600297c5f028110182e8060b617c110180d0b02e8b1c18008b617c110182e8000180080a044060342e7061fe008b617c110187d8060022d85f0440650c2e8060022d80a044064c42e8060022d835028110182e8062260085f044067c82e8060022d85f044064382e8000180085f478110182e700018008b617c11018ee7000022d85f0440609c2f706002598b617c110182e806002808b6044062a02e8
  | 8, 0, 11 => 0x60024f0b6028110182e8060022d85f4d0110182e80f418008b617c11018a88038022d85f0440609c2e8060022d8bd17c110185e8060024545f028110182e8060022d85f2d4110182e800018008b6028062202e7060022d85f045c70a82e803818008b617c110182e8060024f0b6044062a02e800018008b617cf2044067060022d85f1e0062202e800018008b6018882a02e748818204022d85f044068060022d85f018880b02e8
  | 8, 0, 12 => 0x60022d85f044066ac2e800018008b6028110181070f418008b617c0a0440680000006002044060982e606002058b617c062202e8060022d85f830062202e80001840cb617c110182e7060022d85f04406a842e80f5b2060022d85f04406804818008b6028110182e8001b20089717c110182e7060b617c1171c060b02e800018008b63785f044067000180080a045c70182e780c1840cb617c110182e80600225c5f028110182e8
  | 8, 0, 13 => 0x60022d85f0180d2202e80603f2d85f044061ac2e8060022d85f33c110182e8060022d85fb20110182e8060022d851044062a02e80600297c5f044067c82e8060022d85f04406a982e803018008b6044062a02e835018008b6044062a02e8060b617c110182a0b02e8060600fcb617c110182e8060022d85f04406a942e8a9018008b617c110182e800a412d85f0440609c2e8000180080a044060a82e706002a8cb617c110182e8
  | 8, 0, 14 => 0x6c818008b617c11018c28060022d85f044061ac2f8488022d85f0440609c2e80603f008b617c110a82e8060022d85f04406aa42e835018180022d85f0182e8060022d85f764110182f80600225c5f044067c82e8060022d85f044069302e8060022d85f04406aa02e8060024545f044067c82e806060008b617c110182f8060022d85f04406a9c2e8060022d80a144110182e803018008b6028110182e835018008b6028110182e8
  | 8, 0, 15 => 0x60022d85f0182a2202e80f418008b617c11018278060022d85fb28110182e8060022d99717c110182f806081008b6028110182e80600217c0a044064c42e80603f2d85f044060b02e8000180fc02028110182e751018204022d85f04406800018008b617c89044067350022d85f830110182e8060022d85f71c062202e8060022d80a03c110182e8060028085f044062a02e8062c9008b617c110182e806081008b6044062a02e8
  | 8, 1, 0 => 0x60022d85f02851044068060022d85f044060b02f8060022d89717c110185e806081008b617cdc044068000180085f0440624df27ab818008b617c110182e800018008b6860110182e7060022d85f04406b2c2e8030022d85f044060342e8060b617c110182c9802e86c818008b617c51044068060022d85f044069742e8060022da6417c110a82e80003d008b617c11018277060022d85f14411018a88060ce008b617c51044068
  | 8, 1, 1 => 0x182d85f044060b05e76c818204022d85f0440680000006002028110185e60f418730022d85f0440680600217c11019317c82e806002598b6028110182e806081008b617c11018a8800018008b617c112d0067060ce204022d85f044068060022d85f04406ac02e800018008b617c110a85e7061fe008b617c110182f8060022da00044062a02e806002598b6044062a02e8060024f05f028110182e8000022a8b617c110182e7
  | 8, 1, 2 => 0xf418180022d85f044068062ce008b617c110182e8000180080a074110182e700018008b617c11018d77060022d85f14411018278060022d81917c110182e8060022d85f04406b342e8000187f8b61e0110182e7060022dacc17c110182e803818008b6028110182e8060022d85f52c110182e851018008b617c110182e806081008b617c0a044068060022d85f044067e82e803818008b6044062a02e80603f008b617c062202e8
  | 8, 1, 3 => 0x1800a5f028110182e748818008b6044062a02e8a5c180085f044067c82e800018008b617c062205e7060ce008b617c110182e8060022d85f04406ae02e8060022d8cf028110182e8060022da5f17c110a82e803802058b617c110182e80f418008b617c110186b80f418008b617dd90440680605c008b617c110182e8000022d85f14411018277060022d85f370110182e8060022d85f044064c45e8060024f0b617c11018e98
  | 8, 1, 4 => 0x81008b617c11018277060022d85f0442a4f82e848818008b6028110182e8008b617c11018a809c2e806002b40b617c110182e8038022d85f044060342e8060024f0b617c110185e86c818008b617c110182e8b3c18008b617c110182e800018204022d85f0440670f418008b665c5f044068060b697c5f044060b02e8008b68002217c110182e806081008b617c11018278060022d85f044062a02e8060022d85f044069cc2e8
  | 8, 1, 5 => 0x60022d85f04406b502e8060022d85fb4c110182e8060022dad217c110182e800101008b617c110182e7060022dad117c110182e80f418008b617c780440680003d060022d811018a87060022d91317c110182e80f418008b617c110182c8008b617c0a0440609c2e8ae818008b617c110182e8060022d85f04406ae42e8061cc008b617c51044068060b68002517c110182e86c8022d85f0440609c2e8060022d85f028110182e8
  | 8, 1, 6 => 0xf418008b617e0c044068000000600a044060b02e6060022d85f04406af02e8062d5008b617c110182e80600217c11019f28242e800018008b617c110190e700018009f517c110182e7061cc204022d85f04406806081008b617c11019c4880c18009f517c110182e8000182d85f0442a0b02e70000006002028110a82e603018008b617c110185e8060022d85f044064602e80003d060022d80a04406735018008b617c110185e8
  | 8, 1, 7 => 0x1800835028110182e706060204022d85f044068060022d85faf8110182e80600249cb617c110182e80001800a02044062a02e7000022d85f0440609c2e7060022d85f045310a82e8060022d85f04406b582e8008b617c1101827af42e80f418008b617c110180d8000180085f044067c82f7060022d85f144110186b8060022d85f144110182380f418008162d85f044068060022da5f17c062202e8000180fcb617c111ac2e7
  | 8, 1, 8 => 0x182d85f018880b02e70000006002028062202e6008b617c11018277cc2e8060024f0b617c110a82e803018180b617c110182e8060027d8b617c110182e8060022d85f1e05104406800018008b614411018a87060022d997800110182e8060022d85f144110182c8060022d85f044067cc2e800018008b617c2a2202e7060022d85f044061dc2e806081008b617dd9044068060b617c11019310b02e8000180080a044064c42e7
  | 8, 1, 9 => 0x60022d85f218110182e80001206002028110182e7730022d85f0440609c2e80613c2d85f044060b02e8000180093c028110182e70f418008b617c110182a8060022da0017c110185e8060022d85f1441157006806002598b617c110185e8060022d85f044067fc2e800018008b602851044067061cc008b617c110182e806081008b665c5f044068060022d85f044067e42e8060022d85f044067102e8060022d819028110182e8
  | 8, 1, 10 => 0x6c818008b6028110182e8060022d85f019312202e800018204022d80a044067060022d80a044062a02e8060022d85f144110a82e803018008b617c110a82e8061a2008b617c110182e835018008b617c110a82e803818008b617c110185e86c818008b6044062a02e806002058b617c5104406800018204022d811018a87060b617c110182c8342e8000000600202811018106060022d85f830510440680605c008b6028110182e8
  | 8, 1, 11 => 0x7f901008b617c110182e8060022d85f0440681c5e8008b617dd90440609c2e80f4180fc022d85f0440680600286cb617c110182e806081008b617e0c044068180022d85f0440609c2e8060022d85f0440608c2e8060b617c51044060b02e8000180080a144110182e7060022d85f144110180d8030182d85f044060b02e800018008b652c110182e70000c06002028110182e7350182d85f044060b02e8000d406002028110182e7
  | 8, 1, 12 => 0x60022d85f046280182e8060812d85f044060b02e8008b665c5f0440609c2e806002454b617c110182f80001820402028110182e706081008b617c110180d8060022d85f1441171c068060022da2117c110182e8060022d85f044068802e80600297c5f478110182e8000180080a03c110182e7060024f0b617c062202e8060022d85f878110182e806081008b617c110a82e887418008b617c110182e8008b617c110186b09c2e8
  | 8, 1, 13 => 0xe008b617c110342e7061c5204022d85f044068008b617c110182c09c2e8060022da2917c110182e8060022d80a044067c82e84fc18008b617c110a82e800018008b6044062a02e70000c058b617c110182e7060022d85f044068b02e8060022d811018a809c2e803818008b617c5b0182e880c18008b6044062a02e8060022d85f144110182a806081008692d85f044068060022d85f044066142e8060022d811018a87c82e8
  | 8, 1, 14 => 0x60022d80a044061dc2e880c022d85f830110182e8060022d85f044060982e8061662d85f044060b02e80001800966028110182e706081008b617c110182a8000022d80a0440609c2e7060022d85f90c110182e806002598b617c110a82e806081008b617c1171c06800018008b6028110182e7008b617c780440609c2e8060022d80a0440609c2e8000022d811018a809c2e780c18008b6028110182e803018008b617c062202e8
  | 8, 1, 15 => 0x18008cf028110182e706060008b6044062a02e80603f204022d85f044068061c5008b617c110182e8060022d85f0440624c2e8030d4008b617c110182e8061cc008b6028110182e8060022d85f044069002e88fc18008b617c110182e8038182d85f044060b02e80000e06002028110182e700018338022d85f044067061cc008b6044062a02e80603f008b617c5104406806081008b617c062202e803818008b617c110a82e8
  | 8, 2, 0 => 0x488182d85f044060b02e80012206002028110182e7008b617c110182a09c2e8060022d80a764110182e8060022d85f044063442e8060022d85f0442a9302e8060022d8110186b2a02e806060008b6028110182e8060022d85f044060a82e848818008b617c110a82e800018008b617c11019187060022d85f144111b8068060022d9d9044062a02e8008b617c1171c0609c2e8060024f0b645c110182e806002598b617c062202e8
  | 8, 2, 1 => 0xfc022d85f0440609c2e8060b617c110182c9742e8061fe008b6044062a02e8060022d80a044060b02e80603f008b617c110182e806002964b617c110182e800018009272d85f044067060022da5817c110182e80003d060b617c110182c7060ce180022d85f044068000000f4180080a044066060022d811018a80b02e80003d060022d85f0442a7060022d9f417c110182e803818008b617c062202e8060022d80a044061ac2e8
  | 8, 2, 2 => 0x60029b0b617c110182e80f4180093c2d85f04406800018008b617c510442a7060022d80a044060342e80003d060022d85f018887060022d80a044060982e806266008b617c110182e806002058b6028110182e803818008b617c110185a8060022da6417c110182e8000182d85f044060b0b3706002058b6044062a02e848818008b617c062202e8060022d85f044069802e83500e008b617c110182e8061cc0085f028110182e8
  | 8, 2, 3 => 0x627a204022d85f044068000180080a044062a02e76c818008b617c110a82e80f40c060022d85f04406800018204022d85f0442a70f4d4060022d85f044068060022d85f0442a2a02e8060022d85f046730a82e8060022d80a045c70182e80001817002028110182e706271008b617c110182e8000182d85f144110182c7060022d85f9c0110182e80000006002028510440669bc18008b617c110182e80001800819028110182e7
  | 8, 2, 4 => 0x22d85f0442a09c2e700018204022d85f01888700018008b617c110a82e7060022d85f0442a09c2e8060022d85f0442a6842e80600217c78044067c82e80001800811018a87c82e7060b617c0a044060b02e86c8182d85f044060b02e80601b008b617c110182e800018204b617c110182c7001b206002028110182e700000060810080a044066060b617c11018a80b02e8060022d85f028110a82e80627b008b617c110182e8
  | 8, 2, 5 => 0x1806c022d85f0182e7000b617c110182c09c2e7000000080a0440609c2e6060022d85f14411018d78000182d85f044060b02e703018008b617c510440680f418009662d85f044068060b617c110182c09c2e8060022d85f028062202e80000006002028110182e6000180080a0440609c2e7
  | 9, 0, 0 => 0x18204022d85f044067060022d85f044062a02e800018008b617c510440670003d060022d85f04406748818008b617c110182e806002904b617c110182e803818008b617c110182e806002598b617c110182e800018008b617c110182f706081008b617c110182e8060022d85f144110182e803018008b617c110182e835018008b617c110182e8060024f0b617c110182e800018008b617c062202e7060022d85f044064c42e8
  | 9, 0, 1 => 0x6002058b617c110182e8060022d85f830110182e800018008b6028110182e7060022d85f1e0110182e800018008b6044062a02e7060022d85f044060b02e8060022d99717c110182e8060022d85f044061ac2e8060022d85f764110182e806060008b617c110182e8061cc008b617c110182e8000022d85f0440609c2e700018008b617c110182e7060022d85f0440609c2e8060022d85f028110182e86c818008b617c110182e8
  | 9, 0, 2 => 0x182d85f044060b02e70000006002028110182e600018008b617c110a82e70603f008b617c110182e8060022d85f044060a82e8060022d85f045c70182e8060022d85f044060342e8
  | 10, 0, 0 => 0x18008b617c110182e7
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
  | 0, 0 => 0xaa25944b28d802a8fe204b28ca02aef3dde7b93feabf0efde7b9effff20856da9200ffd22256da9281ffffff79ef6fffffffff79ef7bfeeb7deefbdffff32b776e595f5fffe410bfffa401ffa444bfffa503ffffff6dabf48fffffff6dabf81dd6fbd596b6ffe656eed492b6bf
  | 0, 1 => 0xaa259400009002a8fe2000008007fffffde7bdbffffffffde7bdefd5779ee410800055f877e4108001ffffffffffb007ffffffffff940ffffffffffd803ffffffffffca05512ca25947e91547f1025947f015779eef3dc9ff55f877ed35cd7fffffffffffffffffffffebafebf
  | 0, 2 => 0xeeb7deefbdffffbaff76efbdfffffe41088210001ffa44488210003fffffe410a400ddfdffe410a000892cb5596a4ffa2542ad492a6bfeeb7de8000900332b77680008007fffffedb57e91ffffffedb57f0332cb2b96578b7cc89ddb965797f544b289651fa400120000000200
  | 0, 3 => 0xfffffffffffffffffffff5d7f5ffff6da88214801ffff5488214002a800012ca1200aa120012ca1281ffdb6ab6d5fa47ffb1122084200fffaebf5d7e2dfff6ffff5d7e5fffffffcc315a91ffffffcc315e03fffffffffffffffffffffffffffffffff20852007ffffff2085000
  | 0, 4 => 0x6fbd6ffc0000006fbd7ffaaed35da6b816eab80efda6b80ffff2085fffd200ffd2225fffd281ffffff20852006efefff208500055de7bbcf727fd12a156a49535fffffffc8214801ffffffc8214003ffffffffff600fffffffd75f001fffffffffffffffffffffffffff
  | 0, 5 => 0xaf25fc4bf8fd7000900000001007ffffffffffffe00480000000803badf7bbef7fffeebfddbbef7ffe006fbd00016ff8016eed00016bfeeb7deefbdffffbaff76efbdfffd510c221846c01540f1021846103fffed4410a400fffffa4410a000abbcf779ee4ffaafc3bf79ee7bf
  | 0, 6 => 0xeeb7deefbdffff32b776e595f5fffffffffffffff995bbb72cafaffbadf7bbef7fffeebfddbbef7fff544b289651fa44416c408201e80ffc8217f6a4803ff48897f6a4a000028a05140e9000480005140d03ffffff6dabf480024000000040000082010404a4001c0001040780
  | 0, 7 => 0xffde7bffff6fffffe9dfffff7fffff6dabffffe90abe8449e7b8c000000000000000ffdbfffffffbffffbcf7fffedfffffd3bffffefffffc821104227ffff4889104235ffff6dabffffe9000480000000802a896512ca3f48aa3f8812ca3f80abbcf7a6949002afc3bfa694840
  | 0, 8 => 0xccb2cae595e2df322776e595e5fd510402594740154371025947703fffffe410a400ffffffe410a001ffffffb6d5b007ffffffb6d5940ffedb57ffffd23ffd8897fff5a07ff6dabfffec01ffff54bfffe502a896512ca3f48aa360012ca1681fff5d7ffffd5bffedfffffffdff
  | 0, 9 => 0xffffffbcf7b7ff32b776a495b5fffffffffffffffbbfbfffefbfeffe8fe51fca3600fa3ff81fca3281544b28492b25bd51fc40492b03fffffff90429003ffffff90428005512ca04105a91547f1004105e02a8492b2ca12b7aa1255b2ca12ffff9042fffe9007fe9112fffe940
  | 0, 10 => 0x114821104200004500891042000775bef77deffff995bbb524adaffbadf7bbef7fffccadddb9657d7f996fbdcb2beffe656eedcb2bebf11482110420000cd48891a6a0a008a4108821000022804488210003fffffffffffffccadddb9657d7fdd6fbddf7bffff75feedcb2bebf
  | 0, 11 => 0xaf25fc4bf8fd72bcfe3c4bf8fe67d1fca3f947fd000480000000803ffffff6dabf48fff62256da9681ffdb6afffffa47fffd52fffffc0ccb2caa495a2df322776a495a5fffffffde7bdbfe0048000000080000000000009ff00000000000d7fdd6fbddf7bfffe656eedcb2bebf
  | 0, 12 => 0xfffbeff7dfdadfff1ffff7dfc3fffef3dffffb7fffff4efffffbffd5769aed35c0b777d277efbfc2ffffffff20852007ffffff208500055de7bbcf727fd57e1dfbcf73dfaaf4d29e7bc800abab549e7bc403ffffffffff600fffffffffff281fff5d7ffffd5bffedfffffffdff
  | 0, 13 => 0x44965aacb527fd12e156acb53dfffffffc8214801995bbb400040015779eef3dc9ff55f877ed35cd7fffdb6afffffa47fffd52fffffc055c8213cf700015740893cf708077596577def56fdd37bb77def7fffffffe410a400fff62244108001544b289651fa4551fc409651b40
  | 0, 14 => 0x4100820252000e00008203c02aed35da6b816eab80efda6b80fffffffef3dedffffffffed35ed7fffffffffffffffffffffebafebfffffffffffffff32b776e595f5fffffffc8214801ffff5488214003ba0001bef5200cc800019655001dd6fbddf7bfffe65eeeddb6bfbf
  | 0, 15 => 0xfffffffffffffc0090000000100001bef40005bfe005bbb40005affffb7f5fffff5c00240000000401ffffffffffffffffb112fffeb40fa3f947f28ffa3e8ffe07f28ff87fe410bfffa401ffa444bfffa503ffb7f5fffff5cfff6225fffd6815e004097f0900578901097f0940
  | 1, 0 => 0xccb2cae595e2df322776e595e5ff759e773cefd6fdd1fbb73cef3fffffff5ffffffcfff6225fffd681996595cb2bc5be644eedcb2bcbffffffffffffffc00900000001007ffffffffffffe00480000000803ffffffffffffffff6225fffd681fffffffffffffa872102680e200
  | 1, 1 => 0x55da6bb4d702dd5701dfb4d701ffffffffffffffe00480000000803ffffffffffffffff6225fffd681fffffffffffff80120000000200fffffffffffd2000900000001007fffffffffffffdd7fbb77defffffaff7bfef7fffccadddb9657d7e669a6a34d43a419bb11234d4340
  | 1, 2 => 0xfa3f9410009003e8ffe01000800665965524ad16f9913bb524ad2ff32cb2b96578b7fe9bfdbfef7bfe006fbd480b6ff8016eed480b6bffffffffffffffc17901f80d7107fff6febffffeb800480000000803fffffffffffffaa360012ca1680abbcf779ee4ffaafc3bf79ee7bf
  | 1, 3 => 0xffffffffffffffffd8897fff5a05792da25fc7e915e6c0425fc2d03ff69affffd2b7ffd277ffffd2feab904269ae0002ae011269ae000fffffffffffffd5791dfb4d711fffffda88214801fffff488214002bc97f12fe3f5caf3f8f12fe3f99fe7ff8fff1ffe7f9b110fff0b40
  | 1, 4 => 0xfffffd7ffffff000900000001007ffffffffffffe004800124a88fc0000000000000af1b8f12fe3b99fffffffffffffffffffffffffffffffffdbfafd7000900000001000000000000000000131000005203ffffff6febf5cccadddb0643d19f47f28fe51ff46416ec0ca01eb0
  | 1, 5 => 0x8c48080a680a0001bef40005bfe005bbb40005afffffffffffffff5034200f0806015e4bf896d1fa4579fc7896d1fc0fffffffffffffc17901f80d7107ffffffc8214801ffffffc821400000de500002de800240000000400a1b407680e051a860387680e033
  | 1, 6 => 0x3e86fe07f28ef87d1fca3f947fd1f47ff03f947fc2bc97f12fe3600af3f8f12fe32815e4bf897f1fae4616c688321e8c0037de8000b7fc00900000001007fffffffffffffffec44bfffad03fffffffffffffeebfddbbef7fffffffff20856fffffffff20856bf
  | 1, 7 => 0xccb2cae595e2df322776e595e5f80000037deb7fe00000037debfffe82001fca1200fa12201fca1281ffff6affffff400120000000200fa3f947f28ffa2a8fe204b28fe02aef3dde7b93feabf0efde7b9effe8fe51fca3fe800240000000401fffffffffffff80120000000200
  | 1, 8 => 0xffedfd7ffffd73fffebd7ffffe67fffffffffffffffec44adb52d004534d4410854811642244108401ffff6affffff47ffb112fffeb40ea37946f28ffa320b7606500f587fffffffb57fd0004800000008015779eef3dc9ff55f877ef3dcf7fff7ffdfffbfffe656eedcb2bebf
  | 1, 9 => 0xfffffffffffffea8fe204b28fe07ffffffffffffffffffffffffffffaff7bfef7ffffeb6201fef5681ffffff79ef6ff80120000000200ffffff90429003ffffff90428007fffffedb57e91ffffffedb57f03e8fe51fca3fe8fa362004000401fd7fbdff7bfffff5ffedff7bfff
  | 1, 10 => 0xcd48891a6a0a0001bef40005bfe005bbb40005afffffffffffffff05240700340419ffffffebafe5bfffffffebafcbffffaeb90428003ff6fff904280000000000000001543710259477015769aef3dc8b755d877ef3dcb7ffe7ff8fff1ffe00120000000200
  | 1, 11 => 0xfffffffffffffea8980043085207d1fca3f947fd1f46c403f942d02bc96d12fe3f48af3f8a12fe3f815e4bf897f1fae579b01097f0b40fffffffffffffffffea97ffffe00824008801000066a4448d3505000000000000000ffdbfa5ffffbe15e4bf897f1fae579fc7897f1b40
  | 1, 12 => 0x27600000a587fffffc8214801ffffffc8214003ffffffffffffffff677ffffd6ff5e4bf897f1fae579fc7897f1fccffc82175d74003ff488975d7400001bef40005bfe005bbb40005afffefffbfff7fff00240000000401ff9042fffe9007d09100fe50940
  | 1, 13 => 0xfffffffffffd23ffd8897fff5a07ffffffffffffea1c8e1da0388cffffffffffffff00240000000401ffff6affffff46656ec0cb2beb0febfdeffbdfffc00900000001005792fe25fc7eb80a480e00680833fffffffffffff00240000000401fffffffbefeffe656eedcb2bebf
  | 1, 14 => 0xfffffffffffffc0090000000100001bef40005ab8005bbb40005a3332cb2b96578b7cc89ddb965797ffffffffffffff88321022004200fffffffffffffd57908934d71007fffffffffffff5e6c0425fc2d03fffffffdabfe8fff6225fda9681ffffff208520bfffffff208500f
  | 1, 15 => 0xaf1222cbf84a8ebc494acbf84b9fffffffffffffeabc8efda6b88fffffffe618ad4800240000000401ffdb6a20852007fffd522085000ffc8217fff4803ff48897fff4a05792fe25fc7eb9546c0025942d03ff2085fffd200ffd22256fe9281fffffffffffae00120000000200
  | 2, 0 => 0xffc8215bfa4803ff48895bfa4a07ffffffffffffe00480000000800001450000054800240000000401fffffffffffffffffffffffffffffc8215bfa4803ff48895bfa4a0775bef77defffe00480000000803ffb7f4410a400ffffaf4410a001ff9042fffe9007fe9112fffe940
  | 2, 1 => 0xfffffffffffffc0090004308520000000000000000013bb400052ff32cb2b96578b7cc89ddb965797fff9042fffe9007fe9112fffe9400000004308480000000043084207fe410bfffa401ffa444bfffa502bf97ff2ffff5f05e407e035c41fff9042fffe9007fedd52ffffdc0
  | 2, 2 => 0xaf25fc4bf8fd72bcfe3c4bf8fe67fe410adb52401ffa444adb52503faff7bfef7ffffebffdbfef7ffffffffffffffff8012000df7ab40ffffffffffffffe8d8807f285a0000000124a816e000000124a80ff32cb2b96578b7cc89ddb965797fffffffffffffffffb112fed4b40
  | 2, 3 => 0xfffffffffffffc00900000001007d1fca3f947fd1547f1025947f000000000000000ffdbffef3deb7fffffffffffffffffb112fffeb40fffffffffffffc4590891042100280f081e1013d0a070e01e101ec2a896512ca3f4800240000000401fffffffffffffaafa11279ee300
  | 2, 4 => 0xffffffffffffffffd889104210000000000000001fd37fb7fdef7fffffffffffffff00240000000401ffffffffffffffffb112fffeb40efb7feeffdffff32b776e595f5fffffffffffffffffffffc821480000df7a0002d48002ddda0002d01ffd34a20852007febd522085000
  | 2, 5 => 0xae25dc4bb8fd72b8fe344bb8fe619a69a8d350e9066ec448d350d03fffffff7dfdff00240000000401fe7ff8fff1ffe6616ee8cb21ebcfffffffffffffffffffff5d7f5fffffffffffffffdf7fbf77fefffffffffffffffff05e407e0108401fffffffffffff8012000012a20f
  | 2, 6 => 0x4106fbd6ffc00e0006fbd7ff82e035c06b802e6fa44fcd7f853fbadf7b9657cb7eebfddb965797ffffffffffffffeefeffffbeffbf55de7bbcf727fd57e1dfbcf73dfffe410bfffa401ffa444bfffa5001411e023c095c053807023c0f18002495df7adff80002addf7afff
  | 2, 7 => 0xffffffd34ad803ffffffd34ac205510c200004801540f100000400332cb2b96578b7cc89ddb965797ffffffffffffffffffffffffffffaa25944b28fd22a8fe204b28fe02a8d341a680168aa00ee1a6800f3ffb7f56febf5c0024000000040000000000000007fedfffffffdff
  | 2, 8 => 0xffffffffffffff77b7fff5d7f5f8012ca00005a9000480000000803fcfff1fda3fe800240000000401ffffffffffffffffffffffffb400021840000900000162000008007fe410bfffa401ffa444bfffa503fffffe410a400ffffffe410a001ffffff20852007ffffff2085000
  | 2, 9 => 0xffffffffffffff32b776e595f5fffffffc8214801fffff488214003ff2085fffd200ffd2225fffd281ffffffa695b007ffffffa695840ae25dc4bb8fd72b8fe344bb8fe6775bef77deffffdd6c0037dead03e8fe51fca3fe8ea3fd81bca3fe0000000000000000000000000000
  | 2, 10 => 0xfffffffffffffc039003800710180000037deb7fe00000037debfffff2085fffd200ffd2225fffd2815408209650da4551d0009650fc0fffffffffffffd57f1dfbcf73dfffffffffffffff9bdbbff2ebfafea80001bef5bffaa12001bef5ffffffffffffffffe656eedcb2bebf
  | 2, 11 => 0xff3fb47ff8ffa0009000000010000000000000001ffb7ffedb57703ffefbe410a400ffc7ffe410a001ff9042fffe9006640000cb2a800fffffffffffffd5791df904210066596572caf16fdd37bb77def7fffffffe410a400ffffffe410a001f47f28212b20bfd1ffc0212b00f
  | 2, 12 => 0xffffffbcf7b7ffffffffbcf7bdfff9ffe3ffc7ff9fe7ffe3ffc7ff3fffffef3dedfffff6224f3dc601996595cb2bc5be644eedcb2bcbfaa21844b28d802a85e204b28ca077596573cef56fdd17bb73cef3febf97ff2ffff5f00240000000401fffffffffffffe656eedcb2bebf
  | 2, 13 => 0xee80006fbd4803ba48006fbd4a07fffffffffffff995bbb72cafafffffffffffff5cfff6225fffd681ffffff20852007fffd7a20850000000006fbd6ffc0000006fbd7ffffffffffffffff995bbb72cafaffffffff6dabf4800240000000401ff9042fffe9007fe91122084000
  | 2, 14 => 0xffffffffffffffffffff90429007fffffc8214801ffffffc821400332df7b9657dffccadddb9657d7fffdb6ab6d5fa400120000000200ffffffdbfafd7000900000001007ff6febffffeb8abe8449e7b8c03ffffffffffffffa3ff81fca3fe1ffffffffffffffffb112ebaea00
  | 2, 15 => 0x124a800002dc000156800001f800901400001460013bb400052fffffffffffffffccadddb9657d7ff47f28fe51ff4751fec0de51ff0fffffffffffffc009142800011980000000000000442400051405001701ae035c01705c9dfe035e97fffdb6afffffa400120000000200
  | 3, 0 => 0xfffffffffffffc00900000001005512ca25947e9000680004100c000000010c2120000000010c21081ffffff20852007ffffff2085000ffc8217ffa4803ff48897ffa4a066596573cef56f9913bb73cef3fffffffe63cad5c00240000000401ffffffffffffffffb112fffeb40
  | 3, 1 => 0xffffffffffffffffd89fffff5a7fffffffffd7ff80048000000080332db6bb6d79ffccb9ddbb6d7f7fd46f28de51ff4751fec0de51ff0ccb2caa495a2df322776a495a5f801bef524adbfe005bbb524adaffffb7f56febf5cfff62244108401ff9042fffe951ffe9112fffe973
  | 3, 2 => 0xefb7feeffdffffbeff7eeffdfffd712ee25dc7eb9185b1a20c87a33fffffffffffff002400000004015e4bf897f1fae579fc5097f1fc0ccb2cae595e2df322776a495a5fffffffffffffff547f1025947f000000000000000ff1bff1ffe3bf9996595cb2bc5be644eedcb2bcbf
  | 3, 3 => 0xaa25944308d802a8fe204308c207f9fda3ffc7fd15e6c0425fc2d03fffffe410a400ffffffe410a001544b289651fa4551b0000000200ffc8217fff4803ff48897fff4a07ffffffffffffe00480000000800008610000240000058800002000002405df7adff8000285df7afff
  | 3, 4 => 0xffc8217fff4803ff48897fff4a05572cbe597fe9755ff11e597ff0ffffffffffffffff36221ffe1681fffffa20852007fffffa2085000fffffffffffffc00900000001007ff4d2bfffec01ffaf54bfffe502a800010c21200aa020010c21080000000df7adf40000000df7aff0
  | 3, 5 => 0xccb2cae595e2df322776e595e5f82e035c06b802e0b800fc06b803f32cb2b96578b7cc89ddb965797e000000df7adff8000000df7afff55de7bb4d722dd57e1dfb4d725fff9ffe3ffc7ff8004800000008000000019e752b700000019e750ffff9042fffe9007fedfd2ffffdf0
  | 3, 6 => 0xffffffffffffffffd8893cf71807ffffffffffffffd6c403fdead03e8b651fca3f48fa3fa81fca3f81f5f70fee1fb51fd63fc7ee1f873000000249527fc000000249535fffffffffb57fd1ffffffffb57fc3fffffffffffffeeb6001bef5680000000000000000000000000000
  | 3, 7 => 0xffffffb4d792dfffffffb4d781faaed35c8210000ab80efc82100015779eef3dc9ff55f877ef3dcf7e669a6a30c42a419bb11230c430000000000000000002776efbdeffffffffedfd7eb9ffec44adfd2d02bc97f12da3f48af3f8f12da3f81fffffffffffff80122ad000023f
  | 3, 8 => 0xfffffffffffffd57f1dfbcf73dffff6dabffffe91995b1032cafa03ffffffffffffffffe77ffffdffeabbcf779ee4ffaaf811279ee300ffffffbcf7b7fc009000000010066596572caf16f9913bb72caf2fc00492a00000b70009dda000297e00000000000002ae4fff69af4bf
  | 3, 9 => 0xffffffffffffff32b776e595f5fffffffffffffffffec44bfffad03fffffffffffffddfdffff7dff7fffff6affffff47ffffd2ffffff0ffc8217fff4803ff48897fff4a07ffffffffffffe00480000000802bc96d12fe3f4800240000000401ff9042fffe9007fe9112b6d4940
  | 3, 10 => 0xffffff904292dfffffff904281faaef3dcc311290abf0efcc311e000000000000000ffdbffffdabbe1f47f28fe51ff4281a100784030000000000000003ff6fffffffeff801bef40005bfe005bbb40005affff2085fffd200ffd2225fffd281ffffff20852007ffffff2085000
  | 3, 11 => 0x3ba6f76efbdefffffdf7fbefed6fff8ffffbefe1ff32cb2b96578b7cc89ddb965797eabb4d769ae05baae4fff69af4bf00000000000002a82f76c308e7fffe410bfffa400aba0449e7b840377fbeff7df9ffddf9ffff7dff7fffffff20852007ffffff2085000
  | 3, 12 => 0xffc8217fff4802a848004b284a07fffffffffffffbbe844befbac03ff2085fffd2b7ffd2225fffd2ff544b289651fa4551fc409651fc0aa21844308d802a81e204308c2019a69a8d350e9066ec448d350d00000000000000005c9dfe035e97fff9862fffeda47ffd112fffefc0
  | 3, 13 => 0xffedfd5bfafd73fffebd5bfafe67f44003fdea401fd24403fdea503e8fe516ca3f48fa3ff816ca3f81ffffffffffffffffb112fffeb4000000000000003ff6ea97fffee07fffffc8214801ffffffc8214000000001bef5b480000001bef5f81ffffffb6d5fa46656eed8201e80
  | 3, 14 => 0xfa3f947f28ffa2a8d8004b285a07f9ffe3ffc7ff9fe7ffe3ffc7ff3e8fe516ca3f48fa3ff816ca3f81f47f28fe51ff47d1ffc0fe51ff00000002cb527fc0000002cb53df82e035c06b802e0b800fc06b803fe8fe51fca3fe8fa3ff804002401544b288201e00551fc408201c80
  | 3, 15 => 0x95005c0000000095007fff6febffffeb9ffff5ebfffff33ffffffffffffffa3ff804002401df6ffddffbfff80120000000200fffffffffffffd4091c03400118280d001a000140a000e01a0000c000000028a0348000000028a0681bbf5d7ebafc5beee4fffebafcbf
  | 4, 0 => 0x501e103c2027a140e1c03c203d82aef3dde7b93fea070e01e101ec01401a0034001405000700340019ffffff79ef6fffffffff79ef7bfffffffdbfafd73ffffffdbfafe67d7fcbff97ffd7f5fff1ff97ffcfffffff6febf5cfffffff6febf99fffffffffffffffffffffffffff
  | 4, 1 => 0xfaff97ff2fffad4391c3b407119d792fe25fc7eb95e7f1e25fc7f3000df7a0002400002ddda00020015e4bf80081200579fc78008100055de7bbcf727fd57e1dfbcf73dfaaef3dde7b93feabf0efde7b9efc1701ae035c01705c007e035c01f5fcbff97fffafd7ffc7f97fffcf
  | 4, 2 => 0xfafb87f70fda8feb1fe3f70fc39ec1f483e9073d1b073f03e907ec3ebfe5ffcbffeb002400000004015e41d097f1d0a578dc7897f1dccfa3f96ff28ffafe8ffe2ff28ff9fd1fca3f947e91f47ff03f947f01402000f0800005010200f080200a3b447688e051a8e0397688e033
  | 4, 3 => 0xfaff97ff2affa3ebffe3ff2aff86eff7dfaebf16fbbf3fffaebf2fffffffffffff5cffffffffffff99f47f28fe51ff47d1ffc0fe51ff0fffffffffffffffffffffffffffffe410bfffa4015e240425fc2502bc97f12fe3f5caf3f8f12fe3f995fcbff97fffafd7ffc7f97fffcf
  | 4, 4 => 0xffde317fff6fa3ffe9c97fff7f87fe435ffffa42fffa44fffffa53c170084035c00005c0024035c001f47f28fe51ff47d1ffc0fe51ff0af04784bf86d72bce81c4bf87e67d7fcbff97ffd7f5fff1ff97ffcfe8fe50f082de8fa3ff80f082f60028042008400000a00120084000
  | 4, 5 => 0xaf25fc4bf8fd72bcfe3c4bf8fe67d7fcabf97ffd1f5fff0bf97ffc3ffffffffffffffffffa5fffffe0018007000e0018060007000e003ffffb57fffffa157d0893cf71807d1fca3f947fd0a078e01e101ec3e8b651fca3f48fa3fa81fca3f80abbcf779ee4ffaafc3bf79ee7bf
  | 4, 6 => 0xffffb57fffffa3ffffe97fffff85512ca25947e91547f1025947f02bf87bf0f7f617afc78ff0f7f09e000000480a0518000000480a033fffffffffffffffffffffffffffffef3dffffb7fffff4efffffbffffffffffffffff002400000004015e4bf897f1fae579fc7897f1fcc
  | 4, 7 => 0xfffffffffffffffffffffffffffffffffda23c947ffffffda23c0cd43680e400800050c070e4008000000000000000019091003450140fa2d947f28fd23e8fea07f28fe05792fe25b47e9000480000000803ffb6d5fffff48ffffaa5fffff80006fbd00016f40016eed00016b0
  | 4, 8 => 0xfffffffffffffffffffffffffffa86d01da010140a180e1da0100c142680ad0140a3508070ad014067fffffffffffffffffffffffffffaf25fc4bf8fd72a8fe204b28fe05792fe25fc7eb95c7f1a25dc7f33ffffffffffffffa3ff81fca3fe0002405000005180002850000033
  | 4, 9 => 0xfa3f947f28ffa3e8ffe07f28ff8286d01da038146e7a4e5df3785cfffb7f5fffff5cccad8d19657d195443088611b005503c4086118400025940000b52000b6200000b406ee410befba001bba044befba402b897712ee3f5c00240000000401ffffffffffffff7dfefddffbfff
  | 4, 10 => 0x549e5abcb527fd52e1d6bcb53df82e935c06b816e0b80afc06b80fffffffffdab600ffffffffdab280abbcf731e44ae2afc3bf31e478c0000006f286fa00000006f287f87d16ca3f947e91f46c403f942d03ffffffffffffffebffdbfef7ffffffffffed5ff46656eedca01eb0
  | 4, 11 => 0xfffffffffffffebcfe3c4bf8fe67fffdabfffec01fffff4bfffe50000596a00009ff002855a0000d7ffffffffffffffff5ffedff7bfffffffff90429002a8fe2000008007d1fca3f947fd1f5fff1ff97ffcffcb7f1ffe3f5cff3faf1ffe3f99fffffffffffffffffffffffffff
  | 4, 12 => 0xffffffffffffffffd9cbffff5b9fffffebffffff9fffffebffffff3ff2084f3dc000ffd2224f3dc2015e4bf897f1fae579fc7897f1fcccdb6faedf5e7ff36e77eedf5fdffd16ca2d947e91f47f502d947f001701ae935c0b705c007e935c07e004bb800016ae0016c68000168c
  | 4, 13 => 0xffffffbcf79003ffffffbcf78807fffffffffffff5e7f1e25fc7f33fffffffffffff053c07023c0f19fffffffffffffff9fff8fff1ffcfffffffffffffffffffffffffffff5d657fdef56ffd37fb7fdef7fffffffffdabfe8ffffffffdabfe1fffffffffffff801e0001040780
  | 4, 14 => 0xfffffffffffffd4391c3b407119aaef3dde7b93feabf0efde7b9efffffffffffffffdcedfdfd65fd7e0b80d701ae00baae03bf69ae03ffffffffffffffea89e204308d202aef3dde7b93fe00700004101e03ff79effffd200fffa77ffffd2819be5d7cbafc5be6e4effcbafcbf
  | 4, 15 => 0x50c8013407000143008134070007fe410bfffa401ffa444bfffa5000000000000000ffdbfffffffbfea1b402680e0502860382680e030fffefbffffefffffeffffffffffffffffffffffffffff5ebfffff33fcfff1fda3fe8ff3fff1fda3fe1fffffffffffffffffffffffffff
  | 5, 0 => 0x3be6f7eeffdefffff6daadb57e91ffff54adb57f03e8fe51fca3fe8fa3ff816ca3f81f4ff2afe55ff47d3ffc2fe55ff0ffffff90429002bcfe3c00408007fffffc8214947ffffffc82140cc1701ae035c01705c007e035c01e0b80d701ae00b82e003f01ae00f
  | 5, 1 => 0xfffffffffffffffffffffffffffaae6189e7b9290abf0449e7b9e03fffffffffffffaa3f8800002401bbfdf720850006efcfff208500005c06b80d7005c14001c00d00060000000000000000000000000003fffffffffffff05e4024035c401df6ffddffbffff7db010dffab40
  | 5, 2 => 0xffffff90d7905fffffff90d7807d792fe25fefebf5e7f1e25feff3ffaff7bd657cb7febffdbd65797ffffffffffff5bfffffffffffdffaa25944b28fd2000f00008203c07fffffffffffffffffffedb57f03ff79eef3dc9fffffa77ef3dcf7fffffffffffffffffffffb7f5fcc
  | 5, 3 => 0xffffffffffffffffffffffffffffffffffffffe91ffffffffffff03e8fe51d403ca0fa3ff81d4039615e4bf897f1fae00120000000200fffffffdf7f7fffffffffdf7fdf80000000000000ab80efda6b80fffffffffffffffffffffffffffffdd6fbd0001200775feed0001000
  | 5, 4 => 0x55cc793cf7257157e09d3cf73c62aef3dde7b8000abf0efde7b8400000000000000050c070ed01c067ffffff31e56ae7ffffff31e578cffbffefffdfffffefffefffdfffff9ffe08204801fe7ffe082040015479e0f3c09fc5538770f3c0f79fd7fbd20012007f5ffed2001000
  | 5, 5 => 0x8824904920e52220e6204920fc07ffffffffd7ff9fffffffffd7ff3fffffe410a40055fc77e4108001544b289651fa4551fc400001200fffffffffffffffffffffffffff80020800000000007000000000000000000000000aa038810c23080000a2800002a400120000000200
  | 5, 6 => 0x4b286d200000004b287e07ffffffffffffffffffffffffffffc2081ffe1200ff12221ffe12815e4bf897f1fae579fc7897f1fccfa3f947f28ffa14091c034001187fffffffffffffffffffffffffffff79ee4108000fffa77e4108001fffffffffffffaafe3bf2084200
  | 5, 7 => 0xdcbedafdb5e7ff72e7f6fdb5fdfeefd75fefbf16fbbb3fffefbf6fc000001bef52000000001bef528000000000000000000000df7adfffa3f947f28ffa3e8ffe07f28ff87fffffffffffffffffffde7bdefc880410082060022060000820080abbcf779ee4ffaafc3bf2084200
  | 5, 8 => 0xffffffdbfad803ffffffdbfaca07f9ffe2dfc7eb9fe7ffe2dfc7f33ff688ffffd2a3ffd272ffffd2e7ffffff79ef6fffffffff79ef7bf0000004bb86d700000004bb87e66e7d65facbf16fb993fbfacbf2ffff31e5fffdb5cfffa275fffdf99ffff6afed5ff47ffffd2fed5ff0
  | 5, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffd5779eef3dc9ff053807023c0f19df65d5dffbd5bf7cdefddffbdff55de7bbc6227a157e1dfbc623d846927c24f872b91a731e24f87e33fffffffffffffffffffffffffff5e4bf897f1fae579fc780081200
  | 5, 10 => 0x7ffffffffffffea078e01e101ec3ffb7f5ffff600ffffaf5ffff2815e4bf897f1fae029e03811e078cfffffffffffffebcfe3c00409007d0f083f9437d1f474e03f943fc3ffb7f5fffff5cffffaf5fffff99ffbcf7fffedfffffd3bffffefff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000071cce3980da007066ce398e57ff00000000000ffc00000000000001c7338e6036801f99b38e6395ccb0c26184fe4b3203326184e157fe0003fff8001ff80003fff80000038e60003f00003f3360003f81996184000000066406640000000
  | 0, 1 => 0xfc0000000007fffffce3980dbffffffce398e540038e6000000000383360000001fffffffffe0007fffffffffe000fff0c27fff0003ff03327fff00000000000007e00007e0000007f000038e6000000000383360000001ffe184c309fc97fe0664c309c2a
  | 0, 2 => 0xfc000000000000e007fe00000000001ff80000000000332fbee0000000ccb8ffe0000000000000000000000000000000000ccb0c20000000332033200000007fffffc0007e01ffffffc0007f0332c3098613892cc80cc986138540000000001f8000000000000000
  | 0, 3 => 0xffffffe184fe4bffffffe184e157fe00000000001fffe0000000000000000000000000000000000001ff80000001f807fe00000000000fff0c26184e24bff03326184e157fffffc0000001ffffffc0000e000038e671cff6d003f33671cffabffffff00000007ffffff0000000
  | 0, 4 => 0x7ffffffc0000007ffffffffffffffff81ffff81ffffff80fc3c000077ec0000f0000077ec001ffffff0000000665c7ff0000000000e399c7301b4000000000000007877ec00000001e7e7ec0000003ffffff8610000fffffff8610001ffe184fffffc97fe0664ffffc2a
  | 0, 5 => 0xf00fc01f8fc7000000000000007ffffffffffffe000000000000000000000003f00003f0000003f80007fff0001fff801ffff0001fffccb0c26184fe4b3203326184e157ff8e331c67f25ff8f9931c671abfffc000000000fffff00000000000000038e6000000000038e6000
  | 0, 6 => 0xfc000000000000e007ff86130c27f2599019930c270ab32c3098613f92ccbfcc98613fd40000000001f8000000000001c00ffc0007e000003ff00007e0000000079ecf3d8eda007e66cf3d8f57fffffe0003f0000000000000001ffe38cc7180497ffc664c7183aa
  | 0, 7 => 0xffce39ffff01b7ffe0cdffff1ca8000000e39fe000000000e3980000000000000000ffffffffffffffff8000fffe0007fe0000fffe000ffc0000000ffffff00000000fffffe0003ffffe00000000000000000000000003f0000000000003800001c73c719fc9001c19bc719c6a
  | 0, 8 => 0xe0000000000000e0000000000007000000000000070000038e60000000003f3360000001ffffff00000007ffffff0000000ffc0007ffffc03ff00007fff0007fe0003fff8001fffe003fff80000000000003f0000000000000001ffe184c309c497fe0664c309c2a
  | 0, 9 => 0xffffff9c7301b73203320000000665f7dfefbffff9971fffefbfeffc0fc01f800000f03ff01f800000000000fffe07f801f800fffe03fffffff80000003ff0332000000000000000000000007e0000000e0000fffe00000ff0000ffe000007e00000038e6000000000038e6000
  | 0, 10 => 0x334f3d9e7b01b4cdfccd9e7b1eae6586100007e0199019900000003ffc7198e33f92cc80cc98613855996184c309fc96640664c309c2a334f3d9e7b01b4cdfccd9e7b1ea99a79ecf3d80da668066cf3d8057fffffffffffffcc80cc98613855996184c309fc96640664c309c2a
  | 0, 11 => 0xf00fc01f8fc703cfc3c01f8fe6781f803f007fc000000000000003fffffe0003f00ffc00000000001ff8000fffff807fff800fffffc0ccb0c20000000332033200000007fffffce3980da000000000000000000000003fff00000000003fff806000c001fc06000600c001c20
  | 0, 12 => 0xe399c73fdb4001ccd9c73e2a80071cce3980da007066ce398e57fffffffffc0ffffffffffffc7ffffe18400000007fe06640000000000e399c7301b40000001c730000018e30e39ff24000f990e39f1abffffff8610000fffffff8610001ffe184ffffc497fe0664ffffc2a
  | 0, 13 => 0xe00000001c07fffffc0000001990199000000000038e671cc06d00383360000001ff8000fffff807fe0000ffffc000000001c7300000000001c7300066586130c2712599019930c270abfffffe0000000ffc000000000000000000001f80001f8000000000
  | 0, 14 => 0xe00000001c07fffffffff81ffffffffffff8ffffffffe0000000ffffffe0000001fffffffffffffffe0664c309c2a000e399c73fdb40000000000e007fffffc0000001fffe00000000033200018610000cc800018610001996184c309fc96640664c309c2a
  | 0, 15 => 0xe399c73fdb4000000000000000071cc0007eda007e66c0007f57ff03f1fffff1c00000000000001fffffffffffff87800003bf6000f03f007e00ff83c003007e00e107800003f398001e000003f398003ff03f1fffff1cffc0001fffc0001e000003f0000078000003f0000
  | 1, 0 => 0xc030006000e2030003006000e107ff8e331c67f25ff8f9931c671abfffff1ffffffcffc0001fffc0001801800301c0806000600301c08ff3ffdfffbfff400000000000007fff9cffffffda00000000000003fffffffffffffffc0001fffc001ffffffffffffff860000fc0e000
  | 1, 1 => 0xe399c7301b40000cd9c7300afe5ffdfffbfffe000000000000003c3bf677eff7d0f0000077ec001997df7fbeffff80000000000000fffffffffffc0000000000000007fffffffffffff99019930c270abf2ff09fe13ff2cc80cc98613854669e7b3cf63b699bf99b3cf63d5
  | 1, 2 => 0xf03f0000000003c0ffc00000000601800000000018001800000000332c3098613892fcbffc9fe13ff4007ffffc0ffff801fffffc0fffffffffffffffffc3f003f81ff00787807e0efdfe3800000000000003fffffffffffff00000000000001fffffffffe07ffffc7fffffe3bf
  | 1, 3 => 0xffffc27fffffcbff00007fff00007800000fc7e001e000000fc0003fffffffffc0ffffc0ffffffc07fff8000fffe0007fe0000fffe000ffffffffffffffff03ffffff01ff81f8000000001e07fe0000000003c03f007e3f1c0f000c007e3811fe7ff8fff1ffe7f80000fff0000
  | 1, 4 => 0xfffffc7ffffff000000000000007ffffffffffffe0000003fff80fc00000000000000f3f0f007e3f98001c7338e6036801f99b38e6395ffffff81f8fc70000000000000000000000000000007e0000007f03fffffe07e3f1ccc80cc80603811e07e00fc01ff06000600c001c20
  | 1, 5 => 0xcfc0c00781e2001fffc0007ffe000199000070abfffffffffffff000000070000001e01f80001f80079f8780001fc0fffffffffffffc00000d8073002f81f9cc0000001e07fe6c000000000fc000003fe000000000000001e1fe07fc0e071f860787fc0e033
  | 1, 6 => 0x3c0ffc07e00ff8781f803f007fc1e07fe03f007fc03c03f007e00000f3f0f007e00001e01f803f1f8e06000600301c08003fff8000fffc00000000000007fe77efffffefbff80003fff8003fffffffffffffccbfcc98613fd5ffffff0000036fffffff0000395
  | 1, 7 => 0xccb0006184e2033203006184e100000003f39ffda0000003f39ffd7c00001f800000f000001f800001fffe00ffffff000000000000000f03f007e00ff800000000000e0000071cc0380018007066c0380e13ffff19fe33ff200000000000001ff9c73fffffb680000000000000
  | 1, 8 => 0xffc0fc7ffffc73ff00307fffe047fffffffffffffff800000000000cd3cf679ec76d337f33679ec7abfffe00ffffff07fe0000fffe000c030006000fe030003006000e107fffffff007fc0000000000000000000e071cc00c003803071cc709ff7ffcfff9fff6640664c309c2a
  | 1, 9 => 0xfffffffffffffc00fc000000fe07fffffffffffffff81993ffff0abf2ff09fe13ff2fc80001fe100001e1dfb38e603680000000000000ffffc200000003fffff200000007fffffc0000001ffffffc0000e03c0fc01f803fe0f0000000000001f97f84ff09ff97e40664ff09c2a
  | 1, 10 => 0xcdfccd9e7b1ea87ffffc0c67ffe1fffffc0c67ffffffffffffffff0f000f007e0019ffffffc309c497ffffffc309c2afff0c200000003ff0332000000000000000000000007e0000007f0000000071cc000000000071cc001fe7ff8fff1ffe00000000000000
  | 1, 11 => 0xffffffffffffffff0000638c000781f803f007fc1e000003f0000003c000007e3f000f3f00007e3f801e01f803f1f8e078000003f0000fffffffffffffffffc007ffffe0182780cf0180c266fe66cf3d8f540000000000000fffff01fffffe01e01f803f1f8e079f87803f0000
  | 1, 12 => 0xffc00000ff87fe71cc0000001fffe66c0000003fffffffffffffffc0ffffffc07e1e018003f1f88078006003f1c08ffc00061840003ff0000618400000077ec0007efa007e7ec0007f77fefff9fff3ffe00000000000001ff8000fffe0007800000fc00000
  | 1, 13 => 0xfffffffffffc03ff00007fff0007fffffffffffffe181e1ff0380cffffffe71cff6d00000000000001fffe00ffffff06640600c309c20fcbfc27f84ffc8000000000000007807e00fc7e381e001e00fc0033c0fce7f9cffed00000000000001fffffffbefc7fe640664c309c2a
  | 1, 14 => 0xffffffffffffffc303026204011001fffc0007e38007fffc0007f33f3c7098e13892fcc0cc98e13855fffffffffffff98201833c06011ffffffffffffffff00007fff0007ffffffffffffe1e000000fc0003fffffff803fe0ffc0001f800001ffffff000000ffffffff000000f
  | 1, 15 => 0xf3f0381f8038c3c03c381f8019fffffffffffffe000066ce398057fffffe0000000000000000000000000000000000001f8000000000ffc0c67fff004bff00327fff00507807e00fc7e3800000000000003ff0001fffc000ffc000007e0001fffffffffff8e00000000000000
  | 2, 0 => 0xf000001f800003c000001f800007877ecefdfefa00000000000000003cf6000076d00000000000001ffe1fcfffffcf7fe0664ffffc2affc00001f80003ff000001f800066586130c27f2400000000000003ff03f00000000ffff0f00000001ff8000fffe00007800003bf6000
  | 2, 1 => 0xfffffffffffffc000000638ce3500000000000000007fffc0007fff32c30986138920c000c006038119f0000fbfe00067c0000fbfe000fff1c6638cfe4bff0332638ce357fe0003fff8001fffe66ffff8f543f03fe07fff1f0fc00fe07fc01fff8000fffe0007fff800fffffc0
  | 2, 2 => 0x380070fc3000fc0c0070fe20000000000000000000000000003f2ff09fe13ff2fcbffc9fe13ff5fffffffffffff8000000fffe000ffffffffffffffc000007e000000000003fff81fe0000003fff80ff32c3098003880cc80cc98003841fffffffffffffffe0000fc00000
  | 2, 3 => 0xffffc27fffffc80000000000000781f803f007fc0007e0000007f000000000000000ffffffe71cc72bfffffffffffff800000038e6000fffffffffffffccd00cd9e7b00a87e7630ec600e41ff0790ec60e6bffc7198e33f9200000000000001fffffffffffff800000038e6000
  | 2, 4 => 0xffffffffffffffff0000000000000000000000001f97ff93fc27febfffffffe13ff200000000000001ff9c73fffffb6ffe0000fffe000cfb0fe61fcfe7b3203326184e157fffffffffffffffffffc000000000fffe0003f00003fffe0003f81ffe38c00000007fe3e640000000
  | 2, 5 => 0xc00c00180fc403000300180e0401871ece3d8eda067e66ce3d8f57fffffff7df8ff00000000000001fe7ff8fff1ffe6600660c301c28ffffffffffffffffffffe184e157fffffffffffff9f019930fe70abfffffffffffff0fc00fe0000001fffffffffffff800000003fe00f
  | 2, 6 => 0x7ffffffc00e0007ffffff87e07fc0ff803e7ffe7fcfff8f7f32c3098613892ccbfcc98613855fffffffffffffe65c7fffbeffbf0000001c73000000e0001c731c07fe0003f398001ff80003f3980000000e001c000c003803001c0708007ffffffffff80007fffffffff
  | 2, 7 => 0xffffffe38cfe4bffffffe38ce357ff8e300000001ff8f990000000330c3018603890cc00cc18603851e07e73fce7ff6f81ff9bfce7ff50000000000000000fc0000001c07f9ffe3ffc01f9fe01fe3ffc00f3ff03f007e3f1c000000000000000000000000000781ff9bfce7ff5
  | 2, 8 => 0xffffffffffffffff03ffffffe1f80000000007e0000000000000003fcfff1f803fe000000000000001fffffffffffffffffffffffe0000031c60000fe48001f320000e357fe00030c20001ff800030c20003ffc3080000000ffffcc80000001fe7ffb00000007f9fffb0000000
  | 2, 9 => 0xf0efd9dfbfdf43000300180e047fffffc0000001ffffe000000003ff0001fe10000ffc0001fe10001ffffffc7180007ffffffc7180000c00c00180fc4030fc300180fe466586130c27f2599000030c20003c0fc01f803fe0c000c0180038400000000000000001f99b00003d5
  | 2, 10 => 0xfffffffffffffc0300038007001fff8e33fffffffff81993fffffffff0001fffc000000000071cc0000000000000000001c0000000380fffffffffffffc0000001c730007fffffffffffff9f819ff0fff0bc000001fffffff0000001fffffffffffffff09ff96640664c309c2a
  | 2, 11 => 0xff3f007ff8ff80000000000000000000000000001ffffffc0007f03fffffe0000000ffc7ffe0000001ff8000fffe0006640000c308000ffffffffffffffff03ff800000066586130c27125997f9930c27fab3efbfe0000000cfbfffe0000001e07e0003fe00ff81ff8003fe00f
  | 2, 12 => 0xffffff80000003ffffff80001c07f9ffe3ffc7ff9fe7ffe3ffc7ff3fffffe71cc06dffc000071cc001996184c309c49665ffffc309ffffff1c6638cfe4bff1f32638ce357ff86131c67125ff819931c670a83f03fe07fff1f000000000000019f7dfffbfffffe640664c309c2a
  | 2, 13 => 0xcc80006184000332000061840007fffe13fffffe599019930c270abfffffffffff1cffc0001fffc001ffffff00000007fff87800000000000001c73fdb40000001c73feafffffff0c27f2599019930c270a80038e60003f0000000000000001ff8000fffe0007fe00000000000
  | 2, 14 => 0xffffffffffffffff033200000007ffffff1c60125fffffff1c600ab32ffff8613fffcc80cc98613855ff80000001f80000000000000000f0efd81f8fc70000000000000007807e0efdfe380000000e398003ffffffffffffff000c01f803841fffffffffffffffe0000c308000
  | 2, 15 => 0x3fff800003fc0003ff800001f801f81c00001c6007fffc0007fffffc309fffff92cc80cc98613855e07e00fc01ff0601fe00c001fe0fffffffffffffc0003c3800001980000000000000007e0000000f003f03fe07fc01f0fffffe07ffffe00000038e7f8000000000000000
  | 3, 0 => 0xffffffffffffffff0332638c01500000000007e00000000000000000000018e33f9200000018e338d5ffffff0000000001f99b0000000ffc0007ff80003ff00007ff800066586131c67f2599019931c671abfffffe01c000c00000000000001fffffffffe036ffe0000fffe000
  | 3, 1 => 0xffffffffffffffff003fffff007fffffffffc7ff80000000000000332c3098613892ccb8cc98613f55806000c001fc0601fe00c001fe0000000000000000000000000000001ffffffffffe007fffffffffffff03f007e3f1cffc00000000001ff8000fffe071ffe0000fffe033
  | 3, 2 => 0xcfb0fe61fcfe7b3eff3e61fcff706006000c07e2018001800c07023fffffffffc06d000000000000001e01f803f1f8e079f80003f1fc0ccb0c26184e24b32033200000007ffffffffffffe000000000070000000000000000ff3fff1ffe3ff99961840001c0066406640001c00
  | 3, 3 => 0xfff1c6638cfe4bffff32638ce357f9f803ffc7fc01e000000fc0003fffce60000000fffff3600000000000000001f8000000000000000fff1c67fff024bff03327fff0157fffffff39ffda00000000000003ffc7198e33f92ffc7cc98e338d4007e07fffffff8000787fffffff
  | 3, 4 => 0xff00007ffb0003fc00007ffb000006001c003fe0601fe01c003ff0ffffffffffffffff00001ffe0001fffff800000007fffff80000000fff0c27ffffe4800000000000007ff8e33fffff25ff8f993ffff1abff00018e30000ffc00018e30000000000ffffff00000000ffffff0
  | 3, 5 => 0xccb0c261840003320332618400007e07fc0ff803e1ffe7fc0ff8f7f3200018613800cc800018613801e1e204ffffffff860604fffffff000e398000000000e0cd8000000781f9c3f387fd800000000000000000001fffffff0000001ffff8ffff8000fffe0007ffff80ffffff0
  | 3, 6 => 0xffffffffffffffff00001c730007ffffffffffffff900003fc20003c00001f803f00f000001f8038001e1d8b3b17fb887839e33b17c590000007ffffffc0000007ffffffffffffff007fc1ffffffff007fc3fffffffffffffcc800018610001ffe38cc7180497fe0664c71802a
  | 3, 7 => 0xffffffffff03ffffffffffff01fffffffc0000001ff81ffc00000000038e6000000000383360000700669e7b38e603699bf99b38e63950000000000000000fffffffffffffffffc0fc7e39ff800000fc00000000e00003f00003f0300003f81fffffffffffff80007ff000003f
  | 3, 8 => 0xfffffffffffffc00e0cd9c731caffe0003ffffe0199000030c27003ffffffffffffffff8337fffc72a001c7338e6036800000038e6000000e399c7301b4000000000000066586130c271240000000000700000fffe00000ff003fffe0003ffe00000000000007fffffffffffff
  | 3, 9 => 0xccbefbfdf7ffff3203326184e157ff8613fffff25ff80003fff8003fffffffffffffcc80cc9f7df855fffe00ffffff07ffff80ffffff0cc80007df700033200007df70007ffffff0c27f24000000000000003c000007e3f0000000000000001ff8000fffe0007fe00000000000
  | 3, 10 => 0xffffff800003ffffffff800001f80071cc0000000007066c0000e000000000000000ffffffff803fe1e07e00fc01ff0000000038000000000000000000000fccd9c73feafffffff1c67ffffffffff1c67fffff000071cc000ffc000071cc001ffffffc4080417ffffffc408022
  | 3, 11 => 0x332ff326184ff57fffffffffffffff8ffffffff1ffffc7198e33892ffc0cc98e33855fffffffffe07fffffffffffffff00000000000003ffffffe38cfffffe0003fff80000000000e39800332fbeff7df8ffccb8ffff7dff7fffffff0000000079f9fb0000000
  | 3, 12 => 0xffc0007fff000000000000000007fffffffffffff9900003efb8003ff0001fffc0ffffc0001fffc07fffe38cc719fc97fffe64c719fea0000000000fc00001c000000e2000071cce398eda007e66ce398f5400000000000000fffffe07fffffff8000fffe0007ffc000fffe380
  | 3, 13 => 0xffc0fc01f8fc73fffc3c01f8fe67e40003fc20001f900003fc200000038000003f00003f3000003f80001c7338e7fb6800000038e600000000000000003fffc007ffffe0665f7dc0000001997fffc0000000000001fffff000000001fffff81ffffff0001f8066406640001c00
  | 3, 14 => 0xf03f007e00ff800000000000000781f9c3f387fd9e07fe63f387fd3c0fc000003f00f03ff000003f80001c003801fb0001f9803801fd00000001c7301b40000001c731ca87e07fc0ff803e1f801fc0ff803fc0fc01f803fe0f03ff0000000000000000001c00001f8000001c00
  | 3, 15 => 0x1ff007c00000001ff007ffe07e3ffffe39fffe1e3fffff33ffffffffffffff03ff0000000019f61fcc3f9fcf00000000000000ffffffffffffffc003c07e00018781f803f0001c1e001e03f0000c000000079ec76d000000079ec7abffffffffffc7fffe07ffffffc3f
  | 4, 0 => 0xe001c00018000e0c01c001c800071cce3980da0070600e000e403c03f007e001c0f000f007e0019e07e7338e6036f81ff9b38e6395ffffff81f8fc73ffffff81f8fe6787f81ff03ffc7e1ffe1ff03ffcc3c3bf607e3f1c0f3f3f607e3f981e1dfb3bf7fbe879f9fb3bf7fdd
  | 4, 1 => 0xf0ff03fe07ff8fc303c3fe0701987801c00fc7e181e7e0600fc7f1000fffe0000000003fffe00000001e01f80000000079f8780000000000e399c00018000e0cd9c001c807e77fceff80fe1ff07fceff8e7c0000e601cc00d000003601cc00a1e01fb03f7f8e879f87b03f7fcd
  | 4, 2 => 0xffffc7ff8fffcfff1ff3ff8fe3de01f003e0071c18071e03e007ec3c3fc0ff81ffe3000000000000001e018003f1c08078006003f1c08f03f03fe00ff8fc0ffc3fe00ff9f81f803f007e01e07fe03f007f00000000700000000000007000001e7fe7ffcfe077f9e079ffcfe037
  | 4, 3 => 0xf0ff03fe00ff83c3ffc3fe00ff8665f7df0c271259971fff0c270abfffffffffff1cffffffffffff99e1fe04fc09ff1787ff84fc09ff2ffffffffffffffc0ffcdfe73ffaffe0003fff80001e000000fc00003c03f00603f100f3f0f00603f901f81ff03fff8f87ff87f03fffcf
  | 4, 4 => 0xffce007fff0183ffe0c07fff1c87fe07fffff803fff801fffff803c3f000007fc0000fc000007fc001e07e00fc01ff0001f9803801fd00f003801f800303ce00c01f81c2781f80ff01ffc3e07fe0ff01ffc7c0fc007000060f03ff00700072006807b00f600681a001b00f6005
  | 4, 5 => 0xf00fc01f800303cfc3c01f81c2787f803f03ffc1e1ffe03f03ffc3ffffffffffffffffff01fffffe0018007000e0018060007000e003f03f007e73ff800000001c73000781f803f007fc00070600e000e43c00001f803f00f03f001f803f81e1fe77fcee077f87c79ffcee3b7
  | 4, 6 => 0xf03f007e73ff83c0ffc07e73ff807806200c47e201e7e1800c47f23ffc7ff8ffff9fffc7cff8fff8de000000fc0e0718000000fc0e033ffffffff84ffcbffffffff84ffd07871ccefd80da1e7066cefd8e57fffffffffffff0fc00c806300141e018003f1f88079f86003f1fc8
  | 4, 7 => 0xffffffffff01b7ffffffffff1caffffffff0381c7ffffffff0380cfc3fc0e0000000f0c0f0e00000000000000000000181f9803c003d00000001c00fc0000fc001c00fe007807e00007e000000000000000000000071cff00003f00071cff80007fff0001ff0001ffff0001ff0
  | 4, 8 => 0xffffffe184fe4bffffffe184ff5787f81ff0001c1e181e1ff0000c3c2fc09f8100e2f080f09f810065ff9dfbfffffbeffff9fbfffffdd0f00fc01f8fc7000fc000000fe007807e00fc7e38187e1800c07f23ffffffffffffff03ff01f803fe0007e07000007180007870000033
  | 4, 9 => 0xffffc67f8cffcbfffff27f8cffd787f81ff0381c7e7ffe7ff3f8fdfff03f1fffff1ccc800c18613811e06200c401fc07803e00c401c600000000000fc0000fc000000fe06640003efb80019900003efb80003003000603f1000000000000001fffffffffffffe7dfe7cc3f9fee
  | 4, 10 => 0xe001c00018000e0c01c001c807ffffc0ff81fe1f81ffc0ff80fffffffff800000ffffffff800000001c7300e0006001c19b00e03840000007e00ff800000007e00ff87800003f007e01e000003f000003ffffffffffffffcbffc9fe13ff5fffffffc01ff06640664c001c20
  | 4, 11 => 0xfffffffffffffc3cfc3c01f8fe67fff803fff8001ffffe03fff80000038e6000006d0038336000072bffffffffffffffe40664ff09c2affffff8000000000fc000000000781f803f007fc1e1ffe1ff03ffcffc03f1ffe3f1cff3f0f1ffe3f999f7dfffbfffffe7dfffffbfffff
  | 4, 12 => 0xffffffffffffffff03c3ffff019fffffe3ffffff9fffffe3ffffff3ff000071cc000ffc000071cc001ffe3fcc7f9fcf7fffe7cc7f9feeccb0fa61f4e27b32e33e61f4fd778000000007e01e07e0000007f003f03fffffc0ff0fc00fffffc07e0001f80001f8e001f8780001fcc
  | 4, 13 => 0xffffff9c730003ffffff9c730007ffffffffffffe1e001800fc7023fffffffffffff003803001c0709fffffffffffffff9fff8fff1ffcfff0fe7ffffe7bffff3e7fffff77e58613fc27125f901993fc270abc0fce7f803fe0f03ff37f803fe1fffffffffffff801c0000000380
  | 4, 14 => 0xfffffffffffffc0000c19c030088007000e3980c00070600e398e43ffffffffffffffcc0fcffe1f8761f81ff03fe00fffe07fffffe03fffffffffffffffff1f32638ce3500071cce3980da00700000000e03ff38e7fffc000fff8337fffc0019fe1ffc3ffc4fe7e067fc3ffc2f
  | 4, 15 => 0xf0c0007e070003c300007e070007ff8813fff8105ff81813fff808800000000000000f3f3f677effbbe1fe00fc0e0707860780fc0e030fffefbffffe3ffffe3fffffffdffffffffffffffffffe1e3fffff33fcfff1f803fe0ff3fff1f803fe1ffe184fffffc97fffe64fffffea
  | 5, 0 => 0x33eff3e61fcff77fe00000007e01fffe0000007f03c0fc01f803fe0f03ff000003f81e0fe03fc07ff0f83ff83fc07ff1ffffff800000003cfc3c00000007fffffc00001c7ffffffc00000cfffc7ff8ffc09fffc0cff8ffc05e1e01fb03f600e878007b03f600d
  | 5, 1 => 0xfffffffe73ffb7fffffffe73ffa8000000e3980000070000e398e03fffffffffffff003f0000000001997df70000000665c7ff00000000fc0ff81ff007c3c003c01f800607e06300c600241f801900c6002bfffffffffffff0fc000007fc0019f61fcc3f9fcf67c0000c3f8000
  | 5, 2 => 0xffffff81ff007fffffff81ff00787807e00fffe3e1e7e1e00ffff3ff2ff098613892fcbffc98613855ffffffffffc497ffffffffffc2a0000000000fc0000e00000001c07fffffffffffffffffffc0007f03ff38e671cc06dfff833671cc72bffffffffffffffffffff03f1fcc
  | 5, 3 => 0xffffff9c73fdb7ffffff9c73feafffffffffffe01ffffffffffff03c0fc018003880f03ff01800384000007000e1f8600000000000000fffffffdf7e3fffffffffdf7fdf80000000000001ff81ffffff80fffcfff7ffefffdff3fff7ffefffb9961840000000665fe640000000
  | 5, 4 => 0x381c73003000e00c1c731c200071cce398000007066ce3980000000000000000f0c0f0ff81c067ffffff00e00067ffffff00e0384ffbffe7ffcfffbfefffe7ffcfff7f9ffe00000001fe7ffe000000000038e071c006c003833071c0729f97f8400000007e5ffe40000000
  | 5, 5 => 0xe00000e0000000fc07ffffffffc7ff9fffffffffc7ff3fffffe0000000003833600000000000000001f80001f8000000000ccbefbfdf7ffff32fffffdf7fff80000000000000007000000000000000000000000ffc7cc98e338d4001e7b00003b6801f99b00003d5
  | 5, 6 => 0xfc000000000000fe07ffffffffffffe007e66ce39ff57fc0001ffe0000ff00001ffe00001801f003e1f8e061f87803e1fccf03f007e00ff83c003c07e000187fe71cfffffedbfffe66ffffff57ff38e60000000fff83360000001fffffffffffff801c19b0000000
  | 5, 7 => 0xccbec27d84e3cb32e3f27d84fdd6658613efbf1259901993efbf0a8000001fffc0000000001fffc00000000000000000000000ffffffff03f001c00fd83c0ffc01c00fe87fffffffffffffffffffce398e54cd0410082070033470000820080001c7338e6036801c19b0000000
  | 5, 8 => 0xffffff81f80003ffffff81f80007f9ffe00fc7e39fe7ffe00fc7f33fffc0ffffc0e3ffc0f0ffffc0661e1dfb38e6036879f9fb38e639500000001f8fc7000000001f8fe67e7fe1ffc3f1e7f981f9ffc3f0efff00e1fffc00cfff8031fffc709fffe00fc01ff07ffff80fc01ff0
  | 5, 9 => 0xffffffe1fcfe7bffffffe1fcff77fffe13fffffe5fffff93fffffe80038e671cc06d003803001c07099f6184c3f9c4967c0664c3f9c2a000e399c00018000e0cd9c001c806007c00f8703818701e00f87e33fffce7fffffedfffff37fffffea1e01f803f1f8e079f8780000000
  | 5, 10 => 0x7ffffffffffffe0070600e000e43ff03f1fffc000ffff0f1fffc0001e01f803f1f8e001c01800e0384fffffffffffffc3cfc3c00000007807003f0000c1e070603f000e403c03f077eff1c0f3f0f077eff99e01c73fce6036f81c19bfce6395
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 727 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 727 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 727 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 727 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 318
  | 7 => 749
  | 8 => 370
  | 9 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc4fc3ccfbfd734d6b0c74fe6a6b3a0aa545eda0448eedde0423ae7fc14a31da9028bc19c
  | 6, 0 => 0x26602c67264a6a20262554192617943e243ebf6e225ae857221eb557217e72e520f6e40b20cbb34620a69c4d204248b31ffb25cd1f8db2521de2fcf31de160261dd8e2cb1d9a27241ceedcb91c91fcf91c77dcf11bdeb3fe1bb6be8b1ae50916197bca6e195469ca192470f7172d497815d6e59f151a36b414f444c3144d0d6e13e89c4d13e6929d12f453b8110c46de0ef128d80e814ffa0e20d3d70d41db1c0cd290910c8e46190be4f5a70b8b91460b47ad4e0a97301009bc26bb0909765c090824cf06b4f4f40633b2cc06080028049206410490396b0340ac6503205282030ec3cf0269470a015a61e500c070a400b2dabf0079813e00465837004236d5
  | 6, 1 => 0x4ff356684f34676b4f0d29cd4e8443974de0abcc4bebd0164b4c47544b0f1d6c49bc808349bb21f449ba29654840cc8f47d23b1c4776e37545f1492445e14c004523f7bf451dd3d043a98a6343556d8e42b8f92c4226dd6241f402cf41a3225f40a261754070a731403a374c3ef6dc033df1fbb43daef1fe3c32c3523c322a6e3b0869c73a519711393fa4c33908ea7537a9a675372281bc36a092e0364f107a35f5805235c3d07133d4e3fb313fa16a30d4260130cf9a0e3031a9a030064d9f2f0ce0542f0bbcfb2ef2bad42e1b36a92cf7f9902cae49212c48fc062b9bd01e2b624d822b4274922ae0a5402aa5b19d292e475028106f0c27c9f17c26bf12d6
  | 6, 2 => 0x80315d3f80050b537f1b9d9d7ef64b2d7ecb2dce7e8b46ce7e0dd98d7ddbeac37daa87a97d0336be7cc055b47c5908967bef016a7acc10c17ac0db0c7a5977f07a248d9879990fe178e1567e752281037498151272b56c3f71ed582371211e72710057787088cd2f70351a886fbf4b736f62903c6e871ea16c61dde26c2b35916a9a0b8869795e9469619c63681be14267d1251a66e19a7a66cf9fc666a04b506563149b6511d052623c4fae6219e7256020b05c5fa8f4a45f4689bf5dd08a995d20bd755c326fa859d9754f586803e6574432be568ef27c565d4da5540b2bb9531991d152f258e2519a62c850bafd3550740dcf503b65b3501fc73550065be5
  | 6, 3 => 0xb939312cb81834b2b7f7843eb7d70dc9b6be5867b5e1a104b412c5f6b3b5b95cb3905d55b14c62a2b1347445afe0dfbcafbfe980af9bc6e1af5166faaf4fa4ddae61915aad8bdecfac943c7aac199beaabb2921eab86fb38a8a9e186a7b1b2cba622349ca59aa877a4f7c466a257c8daa19dffaaa17259baa08ba62b9edd17299ed7d0a09e4cf6699ca506199be02d089bbf1d679b0f970f9a7f50e59a2ca4719a2a1d4f995cc33e9865425296c21b2b96bfb87f95ade10d937ed42591560d929153689e908176188fb71a408f4157108f3116ea8ec0cb018e70d6b78d88fcdc8ab72fcd8aa66af5899d56d68821ed3c87feb5e086e7f40085d2eb1483830e5c
  | 6, 4 => 0xfea0f567fe85a1f8fd9f0a98fc94bb96fc1cc8e5fb3a7863fa72ce2cf64893c0f63fcc74f4e51ef0f3a2d036f1c74757f0bbd0d2eed260f8ee31ef3eed55d68cecfa19bbea03a1a0e906431ce6d4e174e65ed5f8e63935dee4c65c84e340603be2d659cfe29d004ee1f13931e0d06b5ee0b5eca9de9dcd37dde1a634dd966a24dd6a8f8edc8414a1db16654fda17e0ffd9cbfe62d3f49a7ad3bac345d28749b4d1f49655d0ba6880ced69c93ce81810fce752360cd6bbc93caa4d048ca74c625c7d6fb40c69df443c5390382c536ac64c4b58ea2c3047410c25ee6c7c2378aaac1b2d5e6c16e97c0bbec68a1bb3d3ef5bb3a3c69b9cb343a
  | 7, 0 => 0x107dd1c6105f11271026ed63101f71301009093d0f8fc13c0f8e1f060f7cb2390f6cefdf0f306a0f0e4eeb900e36f7590dd14e320dbd16440d9d8d900d31d6730cc5d6040ca3d8200ca37a270c7466bf0c17fd7c0babc8750b8b91460b50f2370b137ef80adbde0a0ab0a7090a9c93e20a8b346709b62faf08d5a48208a42986084d91ba081b647807a05cb606f920800655d65b060ee6f505fdb50205f7518405a094ae05727b03053fe2dd047ae98a046aa3af036a810b02ffe70c02d30d22028c3968027fb1f90263bd6a01fa756d0170f1d3011e10e30105ed7400e330e700bf5cee00a84278007f34ae0079813e005691690032cc240029ea8f00252e4f
  | 7, 1 => 0x22e4a0ab22ad003c2223bc6021902a2d2157bdcf2122d396209cf9c9203df4b1203ba3921fb879ec1fb224de1f73d2f81f4a150c1f16cd491eae6d5e1e6b1b741e5ad3ae1e39c40d1dee42fe1db510b51d6839571d0aba241ca4c3f51c85ca441bd769e41baf04121b440a661b3f32ce1b277f651adfe8f81acff4491a64eb8d1a0fd1fa19969f0e197e020419554efa193cc1d118f5b44b18bdefdb1824ff1017c6504f1780b6741684d66b1677692f166071ba158ba5a114ed3463149806e713f8469213f6b17213d0b4381341a30e12fc1cbe12efa57b12ba6f1112230eb511c80d8611abbd901186f7ed117a5b5e116496bf11583c2b113b71a710cc39ea
  | 7, 2 => 0x3420e4ac33d8438833b0c7a033af1aeb33067aad32b42363323a902631ef03c031cc0da031778a5d3160daa6313fa16a313f2d9430d7da4930d662363026c29e300685752fbc9cd22f7b6ec62f2992cb2f0fea322f0976232ee068bd2eb1fa662ea9eb032e9442902e3fcd8b2e01a1de2df4a6252d7f43e22d6c985e2d2377c02ce825862c6fcd2b2c1985352c163aae2b4474312b3447412b24882c2b08ebfa2a92cb2f2a8e352f2a7c5fb329d2cdd7298442a429837e702873a96928106f0c27e71d2227a64a9a27a5bd43275488b326a9d8d8265227c5262718fa25c54dd22505860724bf78ff246642802418a65023ed006023c5a894238a1cf1235ea414
  | 7, 3 => 0x4a5a2a3a4a51a1e64a3707544a35588549ed45e949d1db0248dcb8344848d22d48302a4447c3067f47b3aa2847b1530a47273df24706bae746e1ec8b469052d7466b110046060ce845cf9d0345b38f9c457f1ab644d98d6d446c0ae4442d7c8c43e93e6643d5ce6f4368d4ce42d641f841ef583041e1d42b3ff3008a3f160a173e9e502c3e895bb23e67c23a3e670f473db7e59b3db4e30f3d9a79673ac2c9913a92db583a62640e3a51b46f3a4fa5653a18b2a33901a25c382705ca3804f24037fee23c379402af374cbf2d3713f51b3702a21136ec213a36d0e66f36c5a0633687c38736511db836306002361a82a1360b03fb34d6029834a2460b342f6020
  | 7, 4 => 0x5d70a6395c89f5285c8904595c3e1da75adb63a85aaf18d75a91010d5a45810159a4918e59857e3958fff02658c66f7158ad2ebc5860e17c585db4c657d09ef45796fe8d575ebe65574432be56c6b345566f41205557309b5541597f5501f05a54e4d19a54ca250a549675ba547f8099546f3cfb544d79675406333253b2462f5352b92c5304d1ca51fc4b2151f58a8051ddada951ae7603518135cd5160cf3751514339514e4a8a511ce1ea50da02fc509e2a72508c4f974fe663394f8e47ce4f42e8924e70bda14e33c3014e056ed14df7ad674df63b4a4dbf5d874cef6ccb4cd3beb04c8bd2b14c132a294c06e6eb4be198a24b5ac0864ac453bc4a6bf18d
  | 7, 5 => 0x718741c7714d079e71464d5c70ac95e4702029ae6fe458f66fa32e156f74c0616d81f2fc6d31783f6c7e48466c7700316bf313d76bf1dc106bd2dbf66ad101ad6a32a53a6a1bdda569d88cac69cbf5b169670c7d694f881a68f8fb3768d97c9e68b3dc8468204de467eddf5f67d1b565674ef45466f57e0166b2ae1b66287c276625aa3f65e81ec565bb06e1655100756517a6f464603b7063d74ab96389cadc638488926330934f63025e6f62a2370362618c2b6257541c61c5f90261aa80436176476c61332f3a60a226b8609b50be605d96da602024665fe536345fd4c1365f84a4945f717f435efebb475ef968145e9468005e87d58e5e71d2875e5a2cbf
  | 7, 6 => 0x88ae59728882a6ce887e51278861a1258821ed3c870cace78675351f86257f7a85c6c2f685a3e0ac859af92885896a75857445aa84e3edb084df6af08420ac8583d5088b83b337508396847d838fc26c833b174a832d816582f427e482c0fedd8270780b8255bb6b819ea14381678ac0811b9c0d807d24a6805640c37f60a47b7ed2482f7eba08087e976f8b7e169ba37ced74d27ccb61ea7c13cffc7af5a303795858ae78c33a6678ba731a78abbd1878a59a81786060727836ce30778ee7097722fc307665546676586e34761d76dc75a926d2759dceaf75342c1b74e669b67441edfd741c845873734364736e5df872db4f6472673a2671e7cc2671d362ed
  | 7, 7 => 0x9e4413a69e23a9789dda8f829dca3f7c9d511e989c8f0fb39c0829519bf671149b9f179d9b8e66e79ac0df2a9a7ef6b29a606f4f99e2e1759817205c97fd7ee39794dd5a977e632e976eeb699736da289700020996cc9285967c0674966342f3964356ea962bb4bb957744dc95136eb394dbce4494c69202948d1b5a945d542993df98b493bef835939d6b31921a002291faa564916bcf7e910de24e90db42a1909b7a7d8f6ba8f98f4d37378f1bfa888f17fef78f08ecbf8eda5b1f8ec0cb018e0637ec8e038a2d8dc872cc8d9a02e58d3e8d668d12b1f78c48bce98bfc18dc8bbf67bd8bbc94508b95d7ae8b82cb758a72bb5c89af847c897ed25388e75af0
  | 7, 8 => 0xb568fd90b4c89064b4b69504b43bce8db42c4831b3ba4810b386ef1ab26fd448b18786fab147f7d5b108cdbcb0fb1ac4b0f331dbb095dd4faf28efc7af24ac88aed65ff6aec1da61ae9186a4ae3a0de2ae1676c4adbd1b38ac085ba2abd805b4ab948ffcaa449822a98c4a47a942c323a939a3eaa8dad30da8bf2f05a87e56a0a8406e7ca7960834a76e910ca767d106a7363479a624c961a5bfb4a6a4a0f1e8a4995bfda420f17ea3dec6b3a39c011fa39379d5a3911442a37b0a93a3718ab1a2bcef59a2a70716a2308323a20858f8a1c9788aa0c945e9a02e36639f993f7e9f69835f9f6696019f289b159f0ca39f9ef283979edd17299eaebf599e595aa4
  | 7, 9 => 0xd2b60c59d281028bd235a186d187d073d0fa5d0ed05b5272d03a35ffce6676bccdc9d655cd44fa2bcd435891cd25b0e9cc372729cc34d00bcb5c30f7cad67a02ca99b735ca4ce1c2c99f8d7ac9583f17c86befcac7df8394c7987a76c74fafb3c69f0476c5480c75c51ad16fc4a18408c46ea975c3c896c8c3c5552cc3217d95c28e5921c2391bd3c1e793ffc074c1ddc02998a4bffae96abed07d72be92fe3dbe51f1d1be1f0ac0be1d283dbe04c61abdcbdc82bd4a1502bccc3db7bcae7affbc8115c8bbedeb8bbb546370bad2d8d5bab4d271b94b1f13b925c30cb91a78efb8bf20dfb87026f8b7a7ef2bb76c45d9b710844db690807bb64f8aa1b5c12e55
  | 7, 10 => 0xee6ad997ed14b22eec8845f8ec69c973ec446d90ebf4053aebdc4309ebd18b1debce9b95ebbe1926eac6d720ea9687e8ea251af9e9ded5c9e9805deae9556476e94a466ce9037931e88d38c8e7ddbb41e7d48176e4b6f654e48c9ce6e326d59de2720100e0600cf7e00a9e16dffe2733df9b641bdf8bd2b9df44f4cadead164edeac79abdea7953ede4278b6de20aa18dce45e7ddcce7bcedc204676db5bf7f3db195366dae2aa8cda4f1becd9a5763dd9876637d90b37ded8d7f44bd8713780d84f3235d845de2cd6c85aebd56cff88d55cc773d521a773d415096ed3d4b0efd39f4970d39daf45d384c194d335a3dbd2efa183d2ef7eb4d2eeb475d2d17899
  | 7, 11 => 0xffe61c2cff7ddd64fedbaf42fe1a028dfd50d99bfd46b767fd3b81b2fce40dbffcd41e96fca6f799fc9f343efadd277af9de15c7f9c465b2f9bda439f9b591fdf982879ef919a1fdf9072395f8db2efdf8d1e9a0f8d04b2df87fd6edf7c83566f79d27a9f78c091ff717ae09f6513689f5debebbf597fc5af53012e5f5123675f3566a22f320daedf30f7abcf239f219f1dd36e2f1b4f540f101c547ef990757ef432793ef3204c6ef1fb2afeedc8488eea5dc37
  | 8, 0 => 0x2213e62421a341bb2157bdcf212965ff20beba4c2044e6221fcbc53e1f5d2c9a1f09b6591e82cff71e090d8d1d161c2b1cdb15f51ca4c3f51bd6b75f19db7d5a198c1729197ed52818f6ad1a18bdfd9017f1eb8217d60fe2178e1559174138a816d7facf165a3f5a16399edb161811d71494a6c814754c0a1196a12e1192a59d113b71a7111a75c6107e30d31014a98b0fef15d40fb9340c0f8d589d0f382b650ec3638f0e36f7590e107e540d675e970c5d9fdc0b6201960af8f7cd0a9c93e20a952d880a7fdeaf0a6fdf3f081e8752070b2886069b532b060ee6f505d0668d05a094ae056b7ee30474703303e2316602d0e76902295c86014ceed50134aeae
  | 8, 1 => 0x4508ffc744fcf8ba44623aa543d5ce6f42ef68834099b1664097cee3404683283fc4bba83f2921a53dcf0a163d2f79173bc5c5b93ba069b23b39c7853a4c1ff739e6ec7f398b2af33968f36a390b272138419e3d383bd4fb3743370a37313baa36b6753336a6eed7364c60e0348c1aa13429a847338374623375c16a3306949732c0d74c3151069c30b4b4883094a5c22e52ac5a2e2a94bb2e0f36a22ddb037e2da8b60e2bc32bd22bbd69c92b39d5ab2abb15222a8e352f2a6122932a10aeda29ff701e29e937b229e277ac289f7007283a5b4c27c9830a27b38b4226d71d91260bbae825f5b13925b063642521adbc24d9c7bf24ab29c924441f302343ec8f
  | 8, 2 => 0x7213adfd71acab6c71a4242b719a5955718741c76f0ee19a6f02ec9e6ebf14366e4c31c36e49423b6e3e654e6c597c6f6bfb04906ae6157c6923e33b675703f26707438c6506e4fa64603b70644dfb43639d08a462dab39d628544bc6278cdd9621f5adf6137c16e6127205160c3f641609b50be5fe536345f5f05235ef7a1445ee104db5e9aed1c5e9555dd5dd69e995da438325cc9c2925c201ce35aebde265ac9d8db58c66f71561855eb55731af6556a482954d19d87546f3cfb546303ad53f6bcea5147988550f55fe74fbdff374e46627c4d5120a84d145ddb4aed26ff4ac453bc4a5a2a3a49ca56594919ab1c48671957484659664795781545b38f9c
  | 8, 3 => 0x9c1145b49bf8a8aa9aae8d1398ff7d1198064c47972488119672ed38953515b79442b42c93df3d659346e0909283afe390b19dff901834368f1e20cd8eef0d658e266f1b8e0637ec8dcb98dd8d2b4daf8b1ed02c8a960b1e8a1b035c897f297d8973c72688d07d0188898d9b87ed21a98708458e86f5903085ddf6508506e00e8322e91e82fa5e6f82f427e48260c2d28253f14e81a428498094a9337fe134887fcb80417f5eb4657ed2482f7db231c67ccb61ea7c9bf2567c6906087c58bc6d7bfd2e447bfd091d7b9448a37b4c90467a42dc0c7a06afc5799254af7911b9ed785965617812a30075d110c8759b8193758a216274818cd374656899742f9be6
  | 8, 4 => 0xd306f63dd28c64e2d0fa5d0ec9a1e498c90af97dc8e5b7a6c82e3642c6507515c5e37b74c190b0bdc0e268e0bcdd0ab4bc74804cbaa1ac70b98e9bc1b966c7e0b94b8d15b8cbc45eb8bf20dfb8952947b71cecb1b69b8b52b690807bb5812153b3c6505ab3ba4810b3b9d43ab35280efb35108dcb30ee269b2374378b1a43971b19dc159b18a90d8b12491a9af62cc2cae942bdbae13bc57add55705ad8392a0acf70659abfee94aaaee500faa61c3c8aa2063e9a9cf2f59a942c323a92c63f7a8ccce6ba67a87d0a604c397a5d94abaa5a25ef5a55f4751a40ad0d3a3f9198ba31ae383a317a06fa2332092a1ee799ea19173ef9fe2dffd9f90de819f0070ea
  | 8, 5 => 0xfd7049a9fcf944a8fadb0718fab174d6fa098daff8d314daf823cd78f8187555f78c091ff6972afef4e1e0ccf46272ccf44e0993f401e86df29ad054f21dd4bbf1f3a2fbefac1ee5ef1fb2afee6c82b6ee4d829ced1d65efec533352ebe1b323ea9af48aea9687e8ea688605ea4c5c0be6dae216e51cdda9e3add5e0e10f0ea6e1027c34e0ec792ddfeb4cdfdd560a4edcc027a7dc0024dfdadb8822da4f1becd94159ebd88dad14d7d1d741d7bc0025d7111c60d5cd5fd2d3fbdc73d3978890d354a9a2d3524d73
  | 9, 0 => 0xf401e86dc650751590b19dff88898d9b7a06afc5719a59555cc9c2923b39c785390b27212bbd69c9014ceed5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x230c5201ec1aa4218000194210800004221a401d835484300003024210000084434803b06a908601c4620d5300
  | 6, 0 => 0x22a4210000000320408000b1904020023012201000006408180194210800000b190402002300220100024641008000032040800ca90840000028c8201003106a9000001a21080000a499040200250482000011801100800811208000007108400003200620100108809000019421080000c21aa4000032002201000244210000002210800000019020400210d52000002c421000014021080000001902060035484200
  | 6, 1 => 0x6408100041210800000919040200000c81030032842100000c800880400001902060025048200001900b1008008c0188040000190206000388420000034641008000032040800420a8400000688420000202421000010d23080400091904020032006201000044210000119320804000019020600000c810100000640810018132080400011904020023016201000244210000084008800000910840000000c8103
  | 6, 2 => 0x30242100000c8414804000d108400001205520000000640810018532080400ca10840000000c8103000006408100041210800006402c402000588420000000460810010121080000a499040200000c81030001c4210000194210800000d1904020035484200000006408100006320804000d19040200000c8103000904a10000084008800000019020600058c820100000000000001a320804002412840000000c8102
  | 6, 3 => 0xa8421000000032040800640044020060084200001086090000101210800000d19040200204c82010002442100000c85348040000190206000688c201000044210000000000004000919040200000c8102000006408100084008800000d1904020065084200000a84210000002320804000019020600000c810200000460818001a210800000d10840000000c810300202421000001621080000ca10840000000c8102
  | 6, 4 => 0x19009100800023208040000190204004048420000034641008018532080400640044020020448200000006408100054210800006090840000058c8201001082a1000000032040800ca10840000504c8201001aa421000000e210800004602c4020000884200001900110080054210800000019020400610d520000128241000015032080400869084000035484200001aa4210000084054800000d1904020032012201
  | 6, 5 => 0x34421000000032040c00c090840000000c810300000640810000e21080000001902040021094200001088690000006320804000010820000000c81030030a64100800c8058804004200440000018c82010001c4210000181210800008c19040200210d520000004241000008404880000a091840200604c820100034641008008c430804004a090400002101620000000640818001221080000001902040005884200
  | 6, 6 => 0x2024210000000320408000019020400230c5201001900910080000320408006410a402006508420000282641008008c018804004202c40000000c8102003086a90000000320408000019020600230162010001c421000001223080400ca10840000504c8201001086a9000008c314804000919040200008842000002442100000023208040046024402003608420000000640810001a210800004600440200000c8102
  | 6, 7 => 0x344210000000320408000d190402003548420000190649008000632080400001902040021015200001080910000000320408004202c4000006884200002b264100801193208040064024402002504820000328421000000032040c000d190402002104120000034421000000232080400091904020065084200000246410080159320804000019020400008c82010000064081000c8058804000019020600048c8201
  | 6, 8 => 0x640810001232080400649904020045084200000246410080194210800000119040200000c81030030242100000842548000009190402006508420000024641008001a32080400ca1084000021012200003024210000016320804006a908401d8354843000001c42100000003204080000000000002110120000200641008019421080000c09904020000884200001aa4210000000320408004221a4000065084200
  | 6, 9 => 0x421aa40000614c8201000006408100194210800006402440200000c81030000064081000c8048804000019020400000000020021842100000c8058804000d10840000210c12000001c421000000632080400421aa40000038842000000064081001812108000086108400000088420000328421000000032040800031904020032006201000344210000016210800000910840000068c8201
  | 7, 0 => 0x108080012210800008610840000048c8201001086a90000000210400000000000400650842000000000000800c1230804000001c20200000c81010000064080800000000040000108200000008c10100000640810000000000c00000000020000000002000000000180081120800000001c200000000000300000420800000032040800000000060000084100000004a0800001212080000000000020000000000
  | 7, 1 => 0x232421000000032040400001082000000000003002906410080000320408000000000600000000020000000001000000284040000014200000008c10100000420800000000000c00001902040000012100000000000080000150400000319040200000c8102000000908080000320408000019020200000c81020000046080800000284000009108400000000000000118601008000023040400000000040004884200
  | 7, 2 => 0x346410080000210400008a908400000009410000000000010000032040c00000000020000006100000004608080000120400000019020400000c81010000064081800003204080000190202000008c101000004208000000018400000002c202000008410000000000008000000000800001182020015084200000004208000000354400000000000400654842000002c42100000002304040000000002000588c201
  | 7, 3 => 0x42080000001204000000014202000008410000000000008000000000400001902040000000003000000508080000320408000000000200000c8102000a8421000000032040c000001c202000000000300000000008000000000400001182020000084100000004608080000000004000000000200000c810300000030808000012040000000000020000000000000000508000000058400000000000400000c8101
  | 7, 4 => 0x1c421000000005840000001902060000000001000000708080118210800000002420200000c8103000004608080000000004000b1904020000000002000006408100000320404000019020600000c81010002c6410080000320404000010820000048c8201000000000100151320804000000000200000c810100000000010000000000c00001902020000000002000000b08080000230404000119040200000c8101
  | 7, 5 => 0x42080000000000040000090200000001610000004641008000032040400000000020005884200000000908080000000000000000000400000c8101000006408180002210800006a9084000000006100000000000180000320404006409040000000c8101000044210000000150400000d10840000000c81020000064081800000000000000000006000000210100000640810000023040400001082000000016101
  | 7, 6 => 0xaa4210000000320404000019020200000d51000000000001000000000000000190206000000a10000000000010000032040c00001aa200000008c1010021264100800000000040000190206000000000200000000008000000000c000d10840000018c82010000000001000003204040009190402000000a101000006408080000210400000000000000000c81020000009080000000000080007108400000008c103
  | 7, 7 => 0x8000035440000001182020000006100000006408080000000004000000000400058c8201000004208000000250400000001c2000000000002000004208000104210800000001420200018c820100024421000001a210800000d10840000000c810100000000000000000000400000000040000000001000000108000000210400000019020200000c810100000000018000000000000001902040005884200
  | 7, 8 => 0x2184610080000150400000010820000000000020000024080000003204080080908400003548420000000000008000000000c00a099040200540c8201000000908080140320804000002420000000941000000064080800003204040000190204000000000100034461008000032040400000902000000016101000000108080000320408004a09040000000c8101000006a880000000000080000000000000008c101
  | 7, 9 => 0x64081800001204000000000004000000000200000640818000032040c004a09040000008c8201000006408080000210400000000c2000000000001001b242100000123208040000190204000001210100000460810000000000000001182020005884200000000000180000210400000019020400000000000000064080800001504000001190402001209420000000000008000000000800000042020000094100
  | 7, 10 => 0x420800010521080000000000040000006101000000000080000210400000000000200000c8101000000108000000048400004a09040000000c81010000000000000000000040000000004000009410000000090800000032040800ac190402000000000000000030808000000000c000000000200000c8103000006408080000000000000000000000000000030000046080800d521080000001182040000000002
  | 7, 11 => 0x42080000000000000000000006000000e10000000420800000002840400640824020000000000001b0421000000e210800000001c20000614c8201000000000080000210400000019020200000c81010018a421000000025040000001082000000000001000044210000000000000000011820200000000000000001080000063208040000108200003048420000000070800001221080000ac990402000000e101
  | 7, 12 => 0x640808000032040800000242020000000002000000000100000000000000001c20200000c81030000000000000000484040000000004000004810000302641008000032040c00001902020000084100000002a080000001204000000190204000000000000000640810000e210800004601c40200000c8103000000b080800122108000000190202000008c10100000030800010032080400001082000000884200
  | 7, 13 => 0x708000000018404000111840200000c8101000004208000000000000000000000200000061000003442100000840188000000004202000001210000034641008000000840000000000020003884200000000000100000320404000d108400006508420000000000000000005840000000000000000000003000000000100000210400000012820000058c8201000006a8800011832080400011084000000000003
  | 7, 14 => 0x46080800002104000000190204003008420000000460810000000000c00000242020000000001000000b080800000000080000024202002108520000000460808000000000800c41aa40000000c8101000000000080000320404000019020400000c81020029a46100800003204040009118402006508420000000000010000000000c00001082000000002101000004608080000120400000000000200048c8201
  | 7, 15 => 0x640808000032040c000000000200000c81020000064081000003204040003118402000000000200000010808000032040c0000118202006508420000000420800000032040c0000118202000000000000000010800000000000c0000024200000000a101000002a08000194210800002a108400000000000000000640808000021040000241004000000084100000004208000000320408000001420200320c9201
  | 7, 16 => 0x420800000032040800001902020000084100000006408180000320404000019020200000c810300000000018001a210800000000000400000000010000000001000843548000000190202000001610100000070800000023040400001082000000000002000004208000094120800000000000600000841000000009080800003204040000108200000000610100000010800000032040400001902040000000001
  | 7, 17 => 0x640810000221080000a299040200000841000000064081000000584000000118202000000000100000070800001a21080000001182020000084100000004208000000354400000000c20200000c81010001c4210000000000008000000000200404c8201000000000180000008400000009020000058c8201000006408100000250400000000000400000c810100000640818000000000800001902040000006100
  | 7, 18 => 0x6408080000000004000710840000000c8101000000b08000002320804000009020000068c8201000004208000000320404000110840000000c810200000640808000032040c00000000020005884200000000000100000230404000b19040200000c8101000006408180015210800000910840000068c820100000640808000000000800000000000000084100002004210000000210400000002c20200000c8101
  | 7, 19 => 0x484040000190202000000210100000000008000000000000c090840000000000000000064081800000000040000108200000000e10100000090800000000000c000019020200000841000021a421000000000840000000000040000000001000000908080000320404000000420000000c810100000640810000000000c000b108400000000210100000000018000000000c00091904020000000002
  | 7, 20 => 0x6408080002210800000000000200000841000002c6410080000230404006a908400000008410000000000018000000840000001902020000084100000000000000000120400000000000400230c52010000042080001942108000000000002000000000100000640810000005840400000000000000000003000004608080016210800000319040200000d510000000420800000032040c00001aa20000464c8201
  | 7, 21 => 0x6408180000048404000019020200000000020000064080800000084040000000004000008410000004421000018021080000000000060000000000000006408080000210400000019020200000c810200000010808001a32080400000000060000000002000004208000000000000006a90840000000000030001c4210000000230408000019020400008c8201000006a880000000384040000190204000000e100
  | 7, 22 => 0x6408080000320404000000000400000c8101000046410080000320408000d190402000008410000328421000001a320804000010820000000d5100000004208000000320408000d1084000000084100000004208000000048400000019020200354842000020a64100800d5210800000002c2000000000003000244210000000048400000710840000600c820100000640808000021040000000000040000016100
  | 7, 23 => 0xc8103000000308080000000008000010820000000c8103000000b0808000000840000091904020000006101000004208000000038400000002420200000c8103
  | 8, 0 => 0x8000000000c0000000002000000000200000240800000000000400000000020000000002000000908080000230404000000000000000000000000064080800000000040000004202000000000000000640808000021040000000000000000000000000000508080000038400000010820000000000010000000000800000000080000000002000001610100000010800000000000400000000020000000002
  | 8, 1 => 0x2000000000200000000008000000000800000000040000054100000000000080000018404000000000600000481000000000000000000000040000000004000000000000000030800000000000400000a82000000000001000000000000000028400000000000000000000020000000000800000000040000000000000000000200000000000000000000800000000000000000001
  | 8, 2 => 0x8000000000000000000020000000003000000b08080000000008000000000400000541000000003080000000000040000000002000000000200000000000000000000400001182020000000002000000000180000000004000000000000000000010000000000800001504000000014202000000a101000006a880000000000040000190202000000000100000000018000000000000000000000000094100
  | 8, 3 => 0x80000000008000001c200000008410000000000008000000000400000042000000000001000000000180000058400000002c202000000000300000000000000004840000000000020000000003000000000000000000000000000000000000000000000000000800000000040000000000000000000100000000000000000000800000a820000000000030000000000000000000040000000000000000e101
  | 8, 4 => 0x354400000000c200000000000000000000010000000000400000000000000000001000000000000000000004000002c200000000000000000000000000023040400000000020000000003000000000100000028404000012820000000000000000000001800000000000000000000000000000300000000000000000000400000000020000000002000000000080000000000000002c20000000c8101
  | 8, 5 => 0x7080000000000040000000006000000000000000420800000000000c000000000200000000010000000000000000084000000000006000000000000000000008000000000c00000000020000000000000006a880000000000000000108200000008c1010000000001000000000080000000004000000000100000240800000000000c0000000002000000a101000000000000000000004000002c2020000000002
  | 8, 6 => 0x1000000000080000000000000000000300000050808000000000c000000000000000000000000000001800000484040000190202000000000100000000000000004840000000000040000000003000000000080000000008000000420200000000000000000000000000000000000000004000000000100000000000000000000000001aa2000000000001000006a8800000000000400000000020000012100
  | 8, 7 => 0x90200000000000200000000010000001840000000000000000000001000000000000000058400000002c2020000000001000000000080000000008000000c202000000000200000000010000000000400000000040000012100000000908000000000000000000000000000000010000009080800000000000000000000000000000100000000010000000000400001182020000000002
  | 8, 8 => 0x24080000000084000000000006000000e10000000000018000001840000000000040000000003000000b080800000000080000000006000000000100000000000000004840400001902020000048100000000000080000000008000000420200000000010000003080000000000000000000000000000000100000420800000000000800000000040000000002000000000180000000004000000c2000000000003
  | 8, 9 => 0x8000000000400000000020000000000000000308080000048400000000000200000000000000000000800000584000000000002000000000300000000010000000000c000000c2020000000001000000908080000000000000019020200000000020000007080000000000000000108200000000210100000000010000000000400000000060000002100000006a8800000000000c00000000020000000001
  | 8, 10 => 0x420800000000000000000000020000000003000000000000000008400000000c20200000000000000000000000000000000000000000000000000100000000010000000000400001aa200000000000200000000018000000000c00000042020000000000000000908080000320404000002c20000000000030000000000000000000080000004202000000000100000000000000000000400000000020000000002
  | 8, 11 => 0x600000000030000000001800000000040000000000000000000200000000010000003840000001082000000012100000000000080000000000000000420000000000000000000000000000000040000000006000000e100
  | 9, 0 => 0x10000000000000000000000000000000000000000100000000008000000000000000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 137 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 137 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1003 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 992 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1003 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608))) (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)))) (range_split (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992))))))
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
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1461 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1456 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1461 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456)))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 603 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 603 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (7087636619229274754807653862884210551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95950__k11_aux

theorem PEqualNP.Outside.V_meta_95950__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087636619229274754807653862884210551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087636619229274754807653862884210551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95950__k11_aux.upper, PEqualNP.Outside.V_meta_95950__k11_aux.lower⟩
