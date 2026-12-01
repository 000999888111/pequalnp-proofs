import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97304__k12_aux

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

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x11117777ffffffff11117777ffffffff11117777ffffffff11117777ffffffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x111f153f111f153f111f153f111f153f111f153f111f153f111f153f111f153f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x15371537153f153f15371537153f153f15371537153f153f15371537153f153f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x111137371f1f3f3f111137371f1f3f3f111137371f1f3f3f111137371f1f3f3f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x13131f1f13131f1f1f1f3f3f1f1f3f3f13131f1f13131f1f1f1f3f3f1f1f3f3f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0x113355ff113355ff11ff55ff11ff55ff113355ff113355ff11ff55ff11ff55ff
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0x151515151f1f1f1f373737373f3f3f3f151515151f1f1f1f373737373f3f3f3f
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0x111155553333ffff11117777ffffffff111155553333ffff11117777ffffffff
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1111557711ff55ff1111557711ff55ff1111557711ff55ff1111557711ff55ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x151f151f151f151f153f153f153f153f151f151f151f151f153f153f153f153f
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x11111537111f153f11111537111f153f11111537111f153f11111537111f153f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1113151f1113151f111f153f111f153f1113151f1113151f111f153f111f153f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x15151515151f151f15371537153f153f15151515151f151f15371537153f153f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1111151513131f1f111137371f1f3f3f1111151513131f1f111137371f1f3f3f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x11115555113355ff1111557711ff55ff11115555113355ff1111557711ff55ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x111115151113151f11111537111f153f111115151113151f11111537111f153f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(35, 3), (49, 17), (50, 18), (51, 19), (35, 33), (49, 33), (35, 34), (50, 34), (49, 48), (50, 48)]
def r1sG : List Nat := [35, 49, 50, 51, 35, 49, 35, 50, 49, 50]
def r2sG : List Nat := [3, 17, 18, 19, 33, 33, 34, 34, 48, 48]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [56294992184067]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x41559478
  | 4, 0 => 0xcc3cd03a33c1537129c5ac2a23682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ff000f00000000f0000000f0000c000c000c000c5000500050005f000000000000c000c00000000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xb074d484d604d634
  | 5, 0, 0 => 0xd604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffebadda13aeb757b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0c38cdf13003003b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (6, 4), (7, 5), (13, 5), (21, 5), (9, 8), (11, 10), (14, 10), (26, 10), (13, 12), (14, 12), (21, 17), (25, 17), (22, 18), (26, 18), (23, 19), (27, 19), (21, 20), (22, 20), (25, 24), (26, 24), (29, 28), (30, 28)]
def r1sG : List Nat := [9, 6, 7, 11, 6, 7, 13, 21, 9, 11, 14, 26, 13, 14, 21, 25, 22, 26, 23, 27, 21, 22, 25, 26, 29, 30]
def r2sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 17, 17, 18, 18, 19, 19, 20, 20, 24, 24, 28, 28]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb41bdfa31f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaaaaaffff0000ff00ff00f0f0f0f0cccccccc55555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd1b96346ac6885
  | 6, 0, 0 => 0x468d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x377f5734fb7ffc880f2afd273574f6abcb8faa32c12
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fff03303b7ffc000f00fc033030f003c383bf33f12
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (35, 3), (6, 4), (7, 5), (13, 5), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (35, 33), (41, 33), (35, 34), (38, 34), (38, 36), (39, 37), (45, 37), (41, 40), (43, 42), (46, 42), (45, 44), (46, 44)]
def r1sG : List Nat := [9, 6, 7, 11, 35, 6, 7, 13, 9, 11, 14, 13, 14, 35, 41, 35, 38, 38, 39, 45, 41, 43, 46, 45, 46]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 8, 10, 10, 12, 12, 33, 33, 34, 34, 36, 37, 37, 40, 42, 42, 44, 44]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe010fc2fc4f3c739acf6cfcbcebdd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe000f80f806386380c30c3c0c60dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_51

namespace S_87
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (6, 4), (7, 5), (21, 5), (69, 5), (21, 17), (22, 18), (82, 18), (23, 19), (83, 19), (21, 20), (22, 20), (69, 65), (70, 66), (82, 66), (71, 67), (83, 67), (69, 68), (70, 68), (82, 80), (83, 81), (85, 81), (85, 84), (86, 84)]
def r1sG : List Nat := [6, 7, 6, 7, 21, 69, 21, 22, 82, 23, 83, 21, 22, 69, 70, 82, 71, 83, 69, 70, 82, 83, 85, 85, 86]
def r2sG : List Nat := [2, 3, 4, 5, 5, 5, 17, 18, 18, 19, 19, 20, 20, 65, 66, 66, 67, 67, 68, 68, 80, 81, 81, 84, 84]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6059ac40
  | 5, 0 => 0xa0a83da6a038f1748ffc98085470604536f05f182c3d6bee046a9a77
  | 6, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500550000000000550055a000a00000000000a000a0f000f00000000000f000f0ee00ee0000000000ee00eeff00000000000000ff0000e000e00000000000e000e0cc00cc0000000000cc00ccff00ff0000000000000000
  | 0, 1 => 0xff00000000000000ff3300330000000000330033aa00aa0000000000aa00aa0f000f00000000000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x519b05351905359a05319805351705351605354105
  | 6, 0, 0 => 0x351905
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8c68c2b14a9eb9af5fffffffff94fe8735ebfe77af1fffe520
  | 0, 1 => 0x6b017b10a1c1ce5cf4328500
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce6cc280000e318307863e7fbf80fe000000e0078f07ffe000
  | 0, 1 => 0x7f01fff0e1f0c64cf473e7c3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 7 := S_87.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(9, 1), (11, 3), (9, 8), (11, 10), (26, 10), (25, 17), (26, 18), (82, 18), (27, 19), (83, 19), (25, 24), (26, 24), (73, 65), (82, 66), (75, 67), (83, 67), (73, 72), (75, 74), (90, 74), (82, 80), (83, 81), (89, 81), (89, 88), (90, 88)]
def r1sG : List Nat := [9, 11, 9, 11, 26, 25, 26, 82, 27, 83, 25, 26, 73, 82, 75, 83, 73, 75, 90, 82, 83, 89, 89, 90]
def r2sG : List Nat := [1, 3, 8, 10, 10, 17, 18, 18, 19, 19, 24, 24, 65, 66, 67, 67, 72, 74, 74, 80, 81, 81, 88, 88]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x923554ba
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000c0c0c0c000000000c0c0c0cf000f00000000000f000f00c0c0000000000000c0c0000a0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcaff09eebdae75d7f9cabd073d72ffff280
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe006e3dac70c1c0003c030d323fff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (35, 3), (6, 4), (7, 5), (69, 5), (35, 33), (97, 33), (35, 34), (38, 34), (38, 36), (39, 37), (101, 37), (69, 65), (97, 65), (70, 66), (71, 67), (99, 67), (69, 68), (70, 68), (97, 96), (99, 98), (102, 98), (101, 100), (102, 100)]
def r1sG : List Nat := [6, 7, 35, 6, 7, 69, 35, 97, 35, 38, 38, 39, 101, 69, 97, 70, 71, 99, 69, 70, 97, 99, 102, 101, 102]
def r2sG : List Nat := [2, 3, 3, 4, 5, 5, 33, 33, 34, 34, 36, 37, 37, 65, 65, 66, 67, 67, 68, 68, 96, 98, 98, 100, 100]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [43049111650818]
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
  | 0, 0 => 0x1f25fc4e6df1ddae3d7d6ef3edfff0a0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f01fc0c60e1c18e0c1c06f1edffe000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_115
def pairsG : List (Nat × Nat) := [(35, 3), (49, 17), (50, 18), (82, 18), (51, 19), (83, 19), (35, 33), (49, 33), (97, 33), (35, 34), (50, 34), (49, 48), (50, 48), (97, 65), (82, 66), (83, 67), (99, 67), (82, 80), (83, 81), (113, 81), (97, 96), (99, 98), (114, 98), (113, 112), (114, 112)]
def r1sG : List Nat := [35, 49, 50, 82, 51, 83, 35, 49, 97, 35, 50, 49, 50, 97, 82, 83, 99, 82, 83, 113, 97, 99, 114, 113, 114]
def r2sG : List Nat := [3, 17, 18, 18, 19, 19, 33, 33, 33, 34, 34, 48, 48, 65, 66, 67, 67, 80, 81, 81, 96, 98, 98, 112, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [56294992184067]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 2
  | 5 => 21
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa0ebfe871f38f81
  | 5, 0 => 0xea0dac83d88da51bce156683a865c942a614bcc1a20dc38f9918f32192db12008a471bf4670fa48466ed8fa461043e705e69d15551a345e839a9a8e92c7e1ce61e4d090b18bafdce1066cb650be11d370504b4a8
  | 6, 0 => 0xfeab89dee339ab53d568ac5aca06959db9f6cdcfb0bb7565a62de1c99b7c06387969229277f8159c4bcd8d253de8bd833d4ca4722fe7c3d20ab470f3
  | 7, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f00000000f000f00000000000f000ff000f000f000f000c000c00000000a000a00000000000a000a00000000f0000000f0000000f0000000f0000e000a00000000000e000a00000000c000c000c000c000c000c000c000cf000f000f000f0000000000000000
  | 0, 1 => 0xf000a00000000000f000a00000000c000c000c0000000c000c000c0000c000c00000000000c000c00000000e000e000e000e000e000e000e000e8000800080008000800080008000850005000500050005000500050005f000f00000000000f000f00000000a000a000a000a000a000a000a000a
  | 0, 2 => 0xf000c000f000c000f000c000f000cc0000000c0000000c0000000c000050005000f000f00050005000f000f50005000000000005000500000000a000a000f000f000a000a000f000f30003000300030003000300030003f000f000f0000000f000f000f0000f000000000000000f000000000000
  | 0, 3 => 0xa0000000a0000000a0000000a0000f000a000f000a000f000a000f000ae000a000e000a000e000a000e000aa000a00080008000a000a00080008f000f000a000a000f000f000a000ac0008000c0008000c0008000c0008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x184a44188204
  | 5, 0, 0 => 0x1866602a461a815230d00a9090e0548c3302a51238152151c0b180500578c28028c243015237200a30b480548d8b028c2a3015230950a141cc05
  | 5, 0, 1 => 0x91ec20548c3a02e461201523c200a9bd9005
  | 6, 0, 0 => 0x918480548c28201809185405024283815230a140648c289019230d900648c283018030a0c058a4614019230a3a0648e0140193c185006ca461401937185006
  | 7, 0, 0 => 0x9185005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1891a081b00a3ffeefab92bd3e76e5f7e4ff5ecfacfbffe128
  | 0, 1 => 0xfc9febd9f59f6c22cabffffff12c138d095033f27faebdabf3
  | 0, 2 => 0xf7ef7fd1b50f28da8594014045ff5fda60a60bffffffc81c96
  | 0, 3 => 0x1191165ffffffffffffaf6afcffb7fef67d67d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f3e083f80ffffcc000001c0c70c1f0000700c38c7bffe000
  | 0, 1 => 0xc00ce018018f0c00c006de7ff00c018fc97833e03f800da1f3
  | 0, 2 => 0xf7ef1f80000f3fffc7ff01e0007f0ffe78e70bfc3ffd801800
  | 0, 3 => 0x1800658fb9ff06d0ff80607c7fb7fe601803d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 8
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe80be82d9c6e3f795df151583c325ce5a80484a5825c9ba4f1e318d3e6b0387
  | 6, 0 => 0xfa992db6c3829f776f5b383369a72e8644f3e1c03e6b03873b994146374d38352eea0b6f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xe100c010000000c010002100000000a10000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 8 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 8 := S_115.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_79 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_iso isoMv_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (35, 3), (6, 4), (7, 5), (13, 5), (21, 5), (9, 8), (11, 10), (14, 10), (26, 10), (13, 12), (14, 12), (21, 17), (25, 17), (49, 17), (22, 18), (26, 18), (50, 18), (23, 19), (27, 19), (51, 19), (21, 20), (22, 20), (25, 24), (26, 24), (29, 28), (30, 28), (35, 33), (41, 33), (49, 33), (35, 34), (38, 34), (50, 34), (38, 36), (39, 37), (45, 37), (53, 37), (41, 40), (43, 42), (46, 42), (58, 42), (45, 44), (46, 44), (49, 48), (50, 48), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [9, 6, 7, 11, 35, 6, 7, 13, 21, 9, 11, 14, 26, 13, 14, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 25, 26, 29, 30, 35, 41, 49, 35, 38, 50, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 49, 50, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 24, 24, 28, 28, 33, 33, 33, 34, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 48, 48, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | 7 => 6
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x93edcbdc
  | 6, 0 => 0xc9ac6cde8c0b847c84fccbd10eccb740
  | 7, 0 => 0xba47a138b03b1c5f448b58423e51fe3b242a74e0196926bf
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffffff0000ffff00008888888888888888ffffffff00000000ffff8888ffff8888ff00ff00ff00ff00f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeee
  | 0, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa3333333333333333cccccccccccccccc5555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x43219b646218a642198764621056
  | 7, 0, 0 => 0x462109b704219b7646219b57046219864c6219b746219b87
  | 8, 0, 0 => 0x46219b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 32
  | 8 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdddb0001bbfffc8893fff910000088903801173fffffc0920010ff2aadfffe5573c3f40bc497e89ccd3d0cc93a79bfffffffffffff
  | 0, 1 => 0x3fdbebffffb7dd554f8f578e9f75551c19503a381aab8f9abf171faaac1c2a1c5822
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff0001fffffc0003fff800000000003800073fffffc0000000ff0000fffe0073c3f003c007e00ccc3c0cc01878000eefc0ff9ddf
  | 0, 1 => 0x3fc0e1ffff81dd000387038e0777ff1f1ff03e3e100383803f0707bfff1e3f1c7e22
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 15
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xa1eb846069904ec961ede0565d3edab743cfd02243a4ce573d7b1e3a3bcc4b8e34bd92e33002663c21f40ce02039fdd71ae554351658ec5600f8abef
  | 7, 0 => 0xee12c54dd43a869fc708d5a6c68acfd0c43bc065bc1d1430b40748eea42346309437159c8f8b65ae77cbd18269904ec95b40b6ca4e31041e46d9577144efaef63d084ce73ba45360358f846f1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x3840000062103000098400000000013081484084200610300003840c00040002
  | 7, 0 => 0x4000300000000c000200020000000000006000300018000c0000000200010000c0006000000010000800000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 6 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (6, 4), (7, 5), (13, 5), (21, 5), (69, 5), (9, 8), (11, 10), (14, 10), (26, 10), (13, 12), (14, 12), (21, 17), (25, 17), (22, 18), (26, 18), (82, 18), (23, 19), (27, 19), (83, 19), (21, 20), (22, 20), (25, 24), (26, 24), (29, 28), (30, 28), (69, 65), (73, 65), (70, 66), (82, 66), (71, 67), (75, 67), (83, 67), (69, 68), (70, 68), (73, 72), (75, 74), (78, 74), (90, 74), (77, 76), (78, 76), (82, 80), (83, 81), (85, 81), (89, 81), (85, 84), (86, 84), (89, 88), (90, 88), (93, 92), (94, 92)]
def r1sG : List Nat := [9, 6, 7, 11, 6, 7, 13, 21, 69, 9, 11, 14, 26, 13, 14, 21, 25, 22, 26, 82, 23, 27, 83, 21, 22, 25, 26, 29, 30, 69, 73, 70, 82, 71, 75, 83, 69, 70, 73, 75, 78, 90, 77, 78, 82, 83, 85, 89, 85, 86, 89, 90, 93, 94]
def r2sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 5, 8, 10, 10, 10, 12, 12, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 24, 24, 28, 28, 65, 65, 66, 66, 67, 67, 67, 68, 68, 72, 74, 74, 74, 76, 76, 80, 81, 81, 81, 84, 84, 88, 88, 92, 92]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [102655573688577]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 3
  | 5 => 37
  | 6 => 306
  | 7 => 365
  | 8 => 33
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9eda2dd867439cf54f7093ff
  | 5, 0 => 0xf0fef789f07e1c49eb0c1416e13854ebdd3f39dedcb49b75d64f7e0acc1d8666c86d5f07ad2baef5a172020497c82fce89b10b0c88e5862585524543834ee60a7d7cfae874b374e673de759f728366b570c02e3569fe2516639d0bf160428ad34328f99f429f7ce833529b6e3331a9f22fdb623e2faaabd829962dee28a86a4f1be381bd1939194f1651bc4515b6115d0412021b
  | 6, 0 => 0x3443b6e933c49d0933a2c3153313c03e32035969313ac4b32faf4e862f04f22b2e7887a62dbe9fd22c041ad42ae559552aa84ae72a6af578286b7a0327b1050a277a7194259b228824163a0b23985da123823642227f07bc218a939920c7c16320b9cd2120a173012099b7e51ec132e71ebf63d41de87d871daaf7f61bcfa8b11ac5c5e218d3c4001852089e169e1ce715c0fd301589300e14d7e99813f27ec21367fd08127ff0bd11cdb67f10dfdf6e10dce11c10c079e20e7176650e02e6510d479ca10c80440c0c5bae4c0c4e72860bedfaab0b47cd740b3291f90a3becf909e566f0091c6f410711dcb205fbcbb802a9cfdb021df671007e7b07005d1e8d
  | 6, 1 => 0x6f6e5ddf6df4d0dc6deb9cba6ddbbd746d87aad46cab9b576c5a68516bcc1b1b69e4ddc3688b6a076800cb9e647893d563dd58df631961d4627f50166175f99e6108c22c5f61e1475e3447fb5dcc7d775dc037fd5d5cc2525b07a0395ac6b5645981826e58ffa948587a04165836f9ce55c51bfd54c1e933548144285474112a5407fcba532ffb93530157a85267b6cb504d1b664f961c714eb8e1eb4db954264bb5f4ed4a266cb649a02d4b4973fe20486f99fb4792e60e45423bd442d540704256ac53411ec915410dca3741046a9d40a70d51407aacc53fe831e63fc0c04c3d647af13afc04b73aea75983ac003173a0741f03827e51d373bc21036e2cd5f
  | 6, 2 => 0xa3d8d91ba30a4a51a2ef5d5ea24a2d1ba08a740f9f876d8e9eb68ced9e4d6cfb9d966e069aa988399975571f9960fc1d98a705a3976e850d9581607a94cfe62194780a02935db7509159b77f90ce8ddb90aa2c849076f7619044caa6900951398f4a50668f1f1aaa8db0706988bbcd4f886c48eb86bb9f948647dee9851e05258519bfaf8434896882e263ee82982cd581ffa40581f2d4e5813a240c80f2d7c5806b32867fab780c7f57c8767e3b3e7f7c4c1c3878f44ee778ae3dd17869ca667732a0f476fd411c76b6c75576a26c5376832bbd764a5ee075bd360c74b690fa737cbd2972f21ec072c2d0b07234d1807213b9e57200a27b713424b070ab7778
  | 6, 3 => 0xd9aa8b3ad9667cead95c3714d94c6222d888180fd7f451ccd46023b8d39697c6d23a53e0d138c86ad0ad74aecf57c054cf547898cf471622ce7529c8cb072a16cacf2f68c9ce69b4c8d0a4cdc8848d78c58e126dc4c96abac33b0809c2bac0a3c2a82ee4c2261b30c183b889c0352315bf51953dbea6bc5ebe424184bd65b97fbbc625e4baaba8f4ba2f7b50b8302b15b73699ccb5d74e3cb4e56c45b37322f9b36d4485b31e69b7b315ac70b30ef0d1b3036be4b2ad8870b1fa03f8b1ddaa74b19e67f7b1744d91b148803caf65eb93af65007aad4ed288ad100b66acf59726a7b874bea71b6b7ba6d33e77a5e5d869a548d238a502b2dfa4be33cfa47a3b4c
  | 6, 4 => 0xffe9b549fef02400fe8ed414fe6ec937fe0435abfcc8ef4dfbb9aa51fb5bcf11fb1bb63cfa977f8afa839386fa6712a4f8073618f747e952f71e8aaef5e6e234f5b02357f51aa718f452573af205a5ecf10f7932f0d7dcbdf02a631aeec83648ecbc3d13ec8cf97eeaa8e792e9bcf93de8757cdce86fb43fe76735efe56ff2bfe509eb59e462fae6e44a90a0e3967cbde247a5cbe019cb57e00b1accdf4a45c9de64daf3de1d2040ddbe697edda6ff1edceb80afdc60e246dc319436dc08ba15dbb8eccbdb45a5e1
  | 7, 0 => 0x26902afb26720a592661c305263adc02258025e124675ead2435fb0223f96a1122bb8fd92247231220f270ef2045feb6202dbc6d1fe26bd31f7580731ec8a14c1d317e921b40aeae1a9ed4b01a3de146190cc45518e1eb8417fbcf32174e6b56160eed0415db4d2015a1f17015742f59148a4573146653b113f27ec21337def3131f0c0012f5508c12cfd515129a63661256497e1096be08102d7ff90feebe940f114c8d0da4b7a20d8c9dfd0d6233760cab34810c3db0a10b817cc60b7766c70b314bd10998f2510974d91a07d55705076b4d0c06bfde460426ea1e03ad0bbb032711fa0211eb8001776b38015ab502011e2fd601109388010656870091e9c0
  | 7, 1 => 0x52ead605518f7ded50338ef64f999d244f5c83374cb0a02c4c722d774c4c7ffa4c1223b34bd03ee84ba55e744b1424ae4a22ccc049fb344e492052cf48d2416948ca1dbc4812457b4598d9b84587c39642f0cef842d5407041e9521b41e17bd8414ba75e41154cb43ff00e5c3fad44e53eb16dc33e3054693d56bdcb3d2e166a3c9cd1523c494b563bcb541f3b5260b639b48ded39a2473c3912865b386d1a45386a8eda383773aa35eac25c34d9166134aa89de340b82d033ee3954328d73a3323162b33178bb00305acc802f49e9902f003c332e89c77e2e88f3c52e42afd62dccf9142d5eb8f52cdb0d5a2c88163d2b2af3e02ad4eded281d78b0276bf294
  | 7, 2 => 0x81f5d0b581b6bb1f8149976180241ab47e98d0997e1635127df908f97c164f9a7b83743f7add976c77d36893775efc72775efbcc76d2553175a04151744e3c4c73aac67373558dd272f21ec0719a8c956f0f66f46e5f80a26e54711a6e49b52f6e2787b06dee302d6db588ec6db2d9bd6d8cab316d3410946ca457a06c6644106b25f4286a7f570e693ce3df681b177267ee7c7167db26c56767c1cc673c37d164d78d5f6493153463476b1e628ec36b606291bc5f5b611c5ee34fbc5eaae2525df115c55c43cfa75c40fc4b5bb31a575a86281558c4e4755890b4b75777cb70574253cc56650d2d564ccae454eff27d547a1eb6543796e853eb07ff53a74003
  | 7, 3 => 0xafc39c3daf9a8edaaf94b0f9ae166edfad67c6cbac80f262ac5f927eabe1eb54aa4e1628a91c086ba8e970fea880da3aa8750437a7c2754fa79f17efa7352f85a7340ddba6646c86a3407d8ca2e17a9ba23fb249a21f03699d7c4c7b9cc7329b9b53526c9a91f85d9a6431699a1d8b9698a705a39839b5f4981c673a980424f197ed192a97d73f9a979aaee696c4d50f95756ef6937eb994936e38f991cea01a914c46aa90abafd68ffeee818f24d3da8f0f263d8cdbff108bda6eb38aaa592c8a07c28589daece088c15f1d88b31d988766cf19873c58ee86a95067867d7b0985e9de9d85d64f288590226a858be26384d31cc882b448c382968a33828fb82e
  | 7, 4 => 0xdcc1b1aadc60e246db75ec66d9667cead946ee51d92f6d67d82f3b6dd7d7d0ead7c334a0d6b9b840d6131b26d55b2a88d4d22553d3621606d310e1b3d30b6548d20849b8d1d2fc04d18a09cad0a5b099ce62da9bce5562d0ce0e8324cb3bc658cb10debecab81a0bca9cbf4ac9b7e811c9032195c819a5d8c7f93595c5f3703ec4d7f435c4a31d34c3f4eb9bc2dac1d6c2727bd2bfaef835bf972fc8bf42f287bdf2077bbc8e4b0dbb6450a7bb4418e2bb17bd64baaba8f4b9f4a67bb9a2527cb94ccc53b8d85f8cb8a236eab6d73b30b6bef8e7b60dfb4eb5f8d655b5315adcb51099dab5099d4cb45de1d4b44eceddb3fb2876b1fd89f4b03fe7b0b030e20e
  | 7, 5 => 0xfe90c564fe78831bfe609585fe33e125fe123147fcb6f0a9fbce2276fb1bb63cfacdf07cf852e3b6f82cccb8f7c46a27f65a0fe6f5e2a664f5cf717df5c2c6e4f5993204f5748c36f487fdd5f38e1a97f2e361a6f14413a5f134a5bef0ad3833f08d1eeaf01813eded76a9d5ec7677dbeab85ae7ea97411be8a3503fe8a06e58e784f898e51130e1e36c89fee255bf92e1f7d269e188350fdfdbb9f7df1d8cc7dedd25f3de02a806dd5a738fdd46188ddd1989f9
  | 8, 0 => 0xfe90c564f37fab4af0660ed2efc707c4de7714cdde02a806dc0183aadbe94161d309f04abf6890afb6d73b30abd398e1a673dfdba3407d8c98d50eed981c673a937eb99491cea01a8d056f3f83d52acc7fb0708f755dd770681b177264d78d5f635a9ce359870de04bba737539b48ded315bc645305b944b263adc022045feb61a9ed4b0
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ffffffff00000000ff00ff00eae0eae000000000eae0eae0cccccccc00000000ccccccccfff0ff0000000000fff0ff00ccccc0c000000000ccccc0c0aaaaaaaa00000000aaaaaaaafffff0f00000000000000000
  | 0, 1 => 0xaaaa000000000000aaaa0000ffffaaaa0000000000000000f0f0f0f000000000f0f0f0f0555f555f00000000555f555fff00ff0000000000ff00ff00c3c3c3c300000000c3c3c3c3fff0fff000000000fff0ff00ffffffff0000000000000000
  | 0, 2 => 0xaaaaaaaa00000000aa00aa00cccc333300000000cccc3333c0c0c0c000000000c0c0c0c0aaa0aaa000000000aaa0aaa00000ffff000000000000ffffffff000000000000ff000000aaaaaaaa00000000aaaaaa00ff00aa0000000000ff00aa00
  | 0, 3 => 0xaaaa555500000000aaaa5555fffff0f000000000fffff000fffff0f000000000fffff0f0333333330000000033333333999999990000000099999999fff0fff000000000fff0fff000000f0f0000000000000f0fffff000000000000ffaa0000
  | 0, 4 => 0xf0f0f0f000000000f0f000000f0f0f0f000000000f0f0f0fffffc0c000000000ffffc0c0f0f00f0f00000000f0f00f0fffffff0000000000ffffff00ffffaaaa00000000ff00aa00eaeaeaea00000000eaeaeaeaf0f0000000000000f0f00000
  | 0, 5 => 0x555555550000000055555555fafafafa00000000fafafafa6666666600000000666666660000000000000000ffffffff000f00ff00000000000f00fffffff0f000000000ff00f000ffffffff00000000fff0ff00a5a5a5a500000000a5a5a5a5
  | 0, 6 => 0xeeeeeeee00000000eeeeeeeeee00ee0000000000ee00ee00888888880000000088888888ffffaaaa00000000ffffaaaae0e0e0e000000000e0e0e0e0000000000000000000ff00fffcfc000000000000fcfc0000fcfcfcfc0000000000000000
  | 0, 7 => 0xdddd555500000000dddd555500ee00ee0000000000ee00eeeeeeeeee00000000000000000000eeee000000000000eeee151515150000000015151515eeeeaaaa00000000eeeeaaaaeeee000000000000eeee000000ff00ff0000000000ff00ff
  | 0, 8 => 0xffffcccc00000000ffffccccd5d5d5d500000000d5d5d5d50000000000000000fcfcfcfccccc000000000000cccc0000000033330000000000003333cccccccc00000000ccc0ccc0f3f3f3f300000000f3f3f3f3303030300000000030303030
  | 0, 9 => 0x33333f3f0000000033333f3f0e0e0e0e000000000e0e0e0ea0a0a0a000000000a0a0a0a0ffffffff00000000fff0fff0f0f0f0f000000000f000f000ffff030300000000ffff0303ccccc8c800000000ccccc8c8ffffffff00000000ffffff00
  | 0, 10 => 0xffffffff00000000ccccccccffffffff00000000ffccffcccccccccc00000000cc00cc00ffffffff00000000ffff0000eeeeeaea00000000eeeeeaeaaa88aa8800000000aa88aa88aaafaaaf00000000aaafaaaf0000000000000000fffff0f0
  | 0, 11 => 0xffff505000000000ffff5050c8c8c8c800000000c8c8c8c8ff00ff5500000000ff00ff55ffff000000000000fff00000cccccccc00000000ccccc0c0fcfcfcfc00000000fcfcfcfc0000000000000000ffffaaaaffffffff0000000033330000
  | 0, 12 => 0xff11ff1100000000ff11ff11cccc888800000000cccc8888ffc0ffc000000000ffc0ffc01111555500000000111155555550555000000000555055500000fcfc000000000000fcfccccccfcf00000000cccccfcfffffffff00000000f0f00000
  | 0, 13 => 0xf1f1f1f100000000f1f1f1f1ffffffff00000000c0c0c0c0ff55ff5500000000ff55ff55000f000f00000000000f000f11111111000000001111111100000000000000000f0fffffffffffff00000000aaaaaaaaf0f0c0c000000000f0f0c0c0
  | 0, 14 => 0xffffffff0000000011111111aaaaaaa000000000aaaaaaa0ffffffff00000000ccc0ccc0ccccccc000000000ccccccc0333330300000000033333030aaaaaaaa00000000aaa0aaa0aaaaaa0000000000aaaaaa00ffffffff0000000000005555
  | 0, 15 => 0xffffffff0000000000000f0f050505050000000005050505ffffffff00000000ffaaffaaffffffff000000000000cccc777777770000000077777777ffffffff0000000050505050fcfcfcfc00000000fc00fc000000000000000000eeeeeeee
  | 1, 0 => 0xffff111100000000ffff111100000000000000003f3f3f3ff5f5f5f500000000f5f5f5f5505050500000000050505050ffffffff00000000ffc0ffc0cccccccc00000000c0c0c0c0eeeeaaaa0000000000000000ee00aa0000000000ee00aa00
  | 1, 1 => 0xbbbbbbbb00000000bbbbbbbb222222220000000022222222dddddddd00000000dddddddd44444444000000004444444400ff00aa0000000000ff00aaffff33330000000000000000aa22aa2200000000aa22aa22030303030000000003030303
  | 1, 2 => 0x3f003f00000000003f003fffccffcc00000000ffccffccccc0ccc000000000ccc0ccc0fcfcf0f000000000fcfcf0f0000055550000000000005555eeeeeeee00000000ee00ee0000003f3f0000000000003f3fffa0ffa000000000ffa0ffa0
  | 1, 3 => 0xff50ff5000000000ff50ff50aaa8aaa800000000aaa8aaa8ffff333300000000ffff3333333300000000000033330000ffccff0000000000ffccff00ffff555500000000ffff5555555500000000000055550000ffffffff0000000003030303
  | 1, 4 => 0xffffffff0000000088888888ffaaffaa00000000ffaaffaaffffffff00000000aaaa0000ffffffff00000000cccc00000c0c0c0c000000000c0c0c0ca8a8a8a800000000a8a8a8a8f8f8f8f800000000f8f8f8f8ffffffff00000000f0f0f0f0
  | 1, 5 => 0xcccccccc00000000cccc0000fffffafa00000000fffffafa00000000000000000000ffffffeeffee00000000ffeeffeeffffffff00000000fcfcfcfc0000f0f0000000000000f0f000000000000000000f0f0f0ffafaaaaa00000000fafaaaaa
  | 1, 6 => 0xffffffff00000000ffffcccccccccccc00000000888888880a0a0a0a000000000a0a0a0a000000000000000033333333ffffffff00000000fffff0f0fffffff000000000fffffff0ff88ff8800000000ff88ff88aaaa888800000000aaaa8888
  | 1, 7 => 0xffff888800000000ffff8888fffcfffc00000000fffcfffcfafaf0f000000000fafaf0f0fffffcfc00000000fffffcfcaaaaa0a000000000aaaaa0a0aaaaaaaa00000000a0a0a0a0ffffffff0000000033333333ffffeeee00000000ffffeeee
  | 1, 8 => 0xffffffff00000000eeeeeeee000000000000000055555555fefefefe00000000fefefefe0000aaaa000000000000aaaafffafffa00000000fffafffaaaaaaaaa00000000aaaa0000cccccc0000000000cccccc00eeeecccc00000000eeeecccc
  | 1, 9 => 0xffffffff00000000a0a0a0a00000cccc000000000000ccccffffffff00000000ffffaaaacc88cc8800000000cc88cc88aaaaaaaa0000000088888888ecececec00000000ecececec0f0f0000000000000f0f0000ffffffff0000000055555555
  | 1, 10 => 0x5500550000000000550055fcfccccc00000000fcfccccc003300330000000000330033ffffffaa00000000ffffffaaffffa0a000000000ffffa0a0ff33ff3300000000ff33ff33ffffffcc00000000ffffffccffaaff0000000000ffaaff00
  | 1, 11 => 0xff00000000000000ffffffffff00000000fafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x90201084070605044030201004
  | 5, 0, 0 => 0xb0d041f08507060d141c51e1a06040151d03011c085070b0d1b085071a060201503040119085180b0d04175070b05040850b0d160108507060415145060d04141350b120d04115100d040f0e507060d040c5070b0a01085
  | 5, 0, 1 => 0x1d03042f08507062e04145070b0d2d0852c1d03040151d04012b085071a2a040151d290304015070b04280850b27020108507060414265251a06040150b240401085231a02010850b220d040f5071a06210450b200201005
  | 5, 0, 2 => 0x70d04143251d0304010051d0306040150b3115013051d030201085
  | 6, 0, 0 => 0x7060b011c266070b0d37353d61d060b20040160d042f38130860b0d04013c0860b0d0401130e6250b0d011c086070b0d043b086230b0d3a040860b39040126086340d040f38086071a060d011c60703060d04016070d37363508634100d040f08607060b3304016
  | 6, 0, 1 => 0x2c0b0d042f136070b0401263d60b310d011c0862c07100d04016231d1a04010862c340b0d040f6070b0d4201086070b0d3735086070b410140086070b0d042f3261d0b200401006071a060d04146070b0d3f040860b330401130860736040126086070d04013e086
  | 6, 0, 2 => 0x74c0b4b0401618060b0d0401607363304010864a0b0d0401086070b0d4901086480b120d04016470b440126086070b220d04016070b0d4604086070b0d3a1c086001d0304010850b39330401086070b450d04016070d0401383060b011c26130860b0d440143086
  | 6, 0, 3 => 0x7560b0d55016540b0d0201086070b0d5302086070b0d3752086070d0201380860b0d040132136070b0d045108650070b0d04016070b3304013d6070b0d014f086070b0d141c08607100d042f086070b0d0411086070b04014e086072e044d38086071a060401266
  | 6, 0, 4 => 0x70b3a0426086075a1501380860007060d0414559070b0d04016070b0d042f3062c070b0d02016070b0d011c5862c070d011c386060b0d042f136250b0d4401086071a0b210408607060d04011460b3104012608634060b0d040f6070b0d57550162c070b2e044d6
  | 6, 0, 5 => 0x70d2f1c3808607290b0d04016070b0d011c0e65f0b0d042f086070b5a15013062c070b5a15016070b0d375e086070b041426086251a0b0401086075d0d0401086100d0401130865c060b0d04016070b0d5b01086470b0d0201086070d040138006070b011c26086
  | 6, 0, 6 => 0x70b0d37660860b0d0401133060d390401380862c07650d04016070b0d0464086070b0d04630860b0d04016208607030d011c08607060b2e044d6070b0d6101086070b33011c086070b373526086071a064b04016070b0d022f0860b20040119086070d600401386
  | 6, 0, 7 => 0x70b0d356b086070b0d04016a6070d0401383d6070b373335086070b0d04691762c0b0d39040160b0d68440108607670d04010860b2e044d13086070b0d0201006070b0d042f0061d0b20011c086070b5a152f08607060b0d020162c070b0d2f1c62c07040126386
  | 6, 0, 8 => 0x70b0d60042f6070b0d5304086070d046e01386470d44013808607060d0414086076d060d042f607042f2638086070b0401260e60b0d0201130860b0d042f130860d011c381308607060b5a1501607650d042f0862c070d3604016070d21043808607060d04016c6
  | 6, 0, 9 => 0x2c470b0d440162c070b042f266070b0d74010860b5a150113086250d040138086070b0d01730862c0b0d011c1360b0d39042f0860765060d040162c070b0d2104607060b0d04726340b0d0471086070b0d0401706070b0d011c326071a062e04016070b6f0401086
  | 6, 0, 10 => 0x401263813086071a0d040132607100d011c086650d040113086070b0d042f3d62c250b0d04016340b0d0f1c0861e060b0d04016060b0d3904016310d040138086070b0d0401776070b0d0476086070b0d04750160b0d040113006070d36042f08607060b0d2f1c6
  | 6, 0, 11 => 0x60b0d011c136070b0d042f7a62c0b04012613607060b0d21046070b790d04016071a060d042f6070b2e04140860b310d04013062c0b310d04016070b040126326070b0d046e2f6470b0d442f086070b0d0201086070d3a04380860b0d2f1c13086070b0d7804016
  | 6, 0, 12 => 0x70b2e4d1c086077d0b0d041762c070b0d041460729030d040160b0d0401133d6070d3735380860b0d0401137c6070b0d377b08647060b0d44016070b0d011c30607060b042f2662c070b0d3a046250b0d02010860d36040113086250b0d042f086230b0d0201086
  | 6, 0, 13 => 0x2c070b0d37356070b0d2f1c086076d060d040160b0d046e011360b042f2613086070d3a8004086070b0d04720861d030b0401086070b0d04017f6070b044d7e08625060b0d0401607100401260860d393604010860b0d210413086340b040f260860b310d042f086
  | 6, 0, 14 => 0x783650d04016070d0401380e6070b04012630607060b0d3a046060b040126136070d04012b08607100d04010e6070d3604013d6070b0d5782016340b0d040f0e60b5a311501086060b310d0401607100d3704086070b0d3a048161a060d04011360b0d3904013d6
  | 6, 0, 15 => 0x70d04018b0860b0d011c13086070b0d011c8a62c070d042f38607650d011c086070b0d04890861d071a0604016070b150188086070b0d04017c6070b2a0d04016870b0d0401086070b0d0401866070b8504840860733040138086070b0d011c006071a060415016
  | 6, 1, 0 => 0xb0d041413086070b0d92040160b0d0401910860790060d040162c07030d0401607060b0d4201607060b0d37356070b0d040c0862c070b3304016070b0d60011c6070b020126086070b042f2608607011c2638086070b0d8f8e086070b0d8d8c0861d20040138086
  | 6, 1, 1 => 0x7030d042f086070b33042f086070b04151408607830b0d04016070b0401260060b0d373513086070d36011c086070b0d042f0e62c070b011c2662c1d0b2004016070d04019708607960d95010860b0d39011c0860b0d02010f086070b9415010860b0d040f93086
  | 6, 1, 2 => 0x1d0b200201086079f0d042f0861d0b20042f0860b0d373935086071a0b0201086070b0d049e0860b040126130869d0b0d019c086070b0d891c086070b0d211c0862c0d040138136079b060d04016070b0d011c3d69a0b0d0499086070b0d040198607060b0d04116
  | 6, 1, 3 => 0x70b0d6e011c6070b2f1c26086
  | 7, 0, 0 => 0xb0d041501130871d070b0d040100700070b0d041408607960b0d042f087070ba10d0401087070b0d04018c0871d07060b0d04017070b04012613087070b0d040114087070b0d04017e087070d040135380872c070b0d2004017070b0d04017b0870b0d37040113087070ba00d011c087070b2e0d011c087
  | 7, 0, 1 => 0x70ba80d040108723070b0d011c087070b0d046e01087070b0d0401a708707a60b0d011c087070b0d0401a5087070b0d04a4010872c070b0d04013570b0d37390401087070b0d370135087070b0d011c40087070b5a0d04013072c070b5a0d04017070b040126a3087070b0d0401a2087070b0d8d042f087
  | 7, 0, 2 => 0x2c070d040138607ac0b0d040108734070b0d0401087070bab0d040108754070d040138087071a060d04010870b0d040113aa087070b04440126087070b0d014d1c087070b410d0401087070b0d20042f087070b0d0482010871d0b0d040113087070d3736040108700070b0d3735086070b0d0401a9087
  | 7, 0, 3 => 0x960b0d04011308723340b0d0401087070d04012638087070b0d370401087070b0d04af01087ae070b0d0401087070b0d04352f08707060b0d2004017070ba0040126087070b2e040126087070b5a0d042f08700070b04012608607060b040126087070b0d0401ad087070b0d57042f087070b0d3704013d7
  | 7, 0, 4 => 0x70d0469013808700070d042f38086070ba00d570401707060b5a0d04017070b0d048f01087070b2e0d3704087b3070b0d0401087b2070b0d040108707060b0d570401723071a0d040108747070d04013808707b10b0d0401087070d04012f380870756060b0d04017070b0d0401b0087070b0d04018e087
  | 7, 0, 5 => 0x70d04011c38087070b0d0401b408754070b0d042f0872c47070b0d040171d070b0d04010872c070b0d04012f7070b0d04016c087070b850d0401087070b410d011c0870007030d040108600070b3304010862c070b0d040126723070b04012608707a60b04012608748070b0d040108707060b0d0401357
  | 7, 0, 6 => 0x70b0d37011c087b7070b0d0401087070b0d0401b6087231d0b0d04010870b0d0401351308700070b011c26086001d0b200401086070b0d040171087070b0d0401b5087071a0b2e0401087002c070b0d042f60b5a0d040113087076d0b0d042f0870b0d57040113087070b0d04020108734070b0d011c087
  | 7, 0, 7 => 0x70b0d15011c087070b0d8f011c087000d0401381308647070b0d042f087070b0d8d040108754070ba00d04017070b5a041501087070b0d040119087070b0d0401ba087070b0d0401b9087b8070b0d04010872c070b0d04011c75407060b0d04017070b0d011c8e087070b0d042f2608707650b0d0401087
  | 7, 0, 8 => 0x4707060b0d040171d070b0d011c08707060b0d04012f707be0b0d0401087540b0d040113087070d04013813087070bbd0d040108707060b0d0401267bc070b0d040108700070b0d040132607060b0d0401327070b0d04692f08707060b0d0455017070b0d0401bb087070b0d010f1c0872c071a0b0d04017
  | 7, 0, 9 => 0x34070b0d3704087070b37040126087070b0dc00401087070b0d040135087071a0b0d042f0870b0d04012613087340b0d04010f0872c070b0d0401137070b5a0d0401087bf070b0d040108707060b0d04690170007060b0d042f607560b0d0401087070b0d042f1c08734070b040126087002c0b0d0401136
  | 7, 0, 10 => 0xb0d04690113087070bc50d0401087000b0d042f130860b0d040113c408734070b0d04010e7070b0d01b91c087470b0d04011308707960b0d011c087540b0d04440108707c30b0d040108700340b0d040f08607060b0d04011c7070b0d0401c2087070b0d04c1010870b0d04012f13087070d04440138087
  | 7, 0, 11 => 0x470b0d044401087070b0d04016b08700060b0d0401136070b373304010870b5a310d04010870b0d04011c130871d070b040126087070b0d20011c087070b0d042f130872c070b0d044401707a00d040138087070b0d04c82f087072e0d040138087070b0dc70401087070b04010f26087070b0d0401c6087
  | 7, 0, 12 => 0x70b0d04550108707060b0d0401137070b2e04014d087071a960d0401087070b5a0d011c087070b0d0401520871a0b0d0401130871d0b0d04010f087070b0d57011c0872c070b2e0d04017070b040126b508707060b0d4b04017070b0dca0401087070b0d441501087076d0b0d0401087070b040126c9087
  | 7, 0, 13 => 0x70d011c38086070b0d0401cb0872c07a60b0d04017070b0d0401c4087070b0d042f8408747070b0d0401087071a0b041501087070b0d04012f087070b0d040193087070b0d04018808707960b040126087070b0d04442f08700070b2e044d086070d04014d38087070b0d040132087070b0d01351c087
  | 7, 0, 14 => 0x77d060b0d04017002c070b0d011c6070b0d04011c087070b0d045e0108754070b0d011c087070b940d040108707060b0d04440171d071a0b04010872c070b0d04014d7070ba00d042f087070b0d042f99087070b2e0d042f08700070b0d02010862c23070b0d0401700070b0d042f08607060b0d042f087
  | 7, 0, 15 => 0xcd070b0d0401087070b0d044d2f087070b0d011c260879d070b0d04010873407100d040108723070b0d042f087070b0401352608707a60b0d042f08707060b0d0401177070b5a04012608707060ba00d0401707900b0d040108707060b2e0d0401700070b5a1501086070b57040126087070b0d04cc01087
  | 7, 1, 0 => 0xba00d0401130870b2e0d040113087070b0d370435087000b0d040113086060b0d04011308747070b0d011c0870007650d0401086070b0d04660108707d00b0d0401087074c060b0d04017070b0d012f1c087070b0d0401cf08734070d0401380879a070b0d042f087070b0d0495010870b0d040113ce087
  | 7, 1, 1 => 0xb0d390401086d4070b0d040108754070b040126087070b0d042f8c0872c34070b0d04017079b0b0d0401087070d37040138087d3070b0d040108707060b0d04014d707d20b0d0401087070b0d69011c087070b0d0401c808700070b0d600401600070b0d2f1c086d1070b0d0401087000704012638086
  | 7, 1, 2 => 0x70b0d040143087070bd60d0401087070b0d2104010879d070b0d011c087071a0b0d011c0870b0d04014d130872c070b0d3704017230b0d04011308707030b0d0401087070d04010f38087a60b0d040113087070d041501380870007060b0d011c6002c070b0401266070b0d0401a3087070b0d0401d5087
  | 7, 1, 3 => 0x77d0b0d040108700070b042f26086070bd80d0401087000b0d011c13086071a0b0d04140872c070b0d04010f72c070b0d041501700070b0d210408647070b04012608734070b0d042f087070b04012f26087070b0d0401ce0871d540b0d0401087070b0d0401d70871d070d04013808707060b120d04017
  | 7, 1, 4 => 0x74c0b0d040108700250b0d04010861d470b0d0401087070b04011c260873407060b0d0401700071a060d04016070b0d37042f087070b0d011c130872c1d070b0d04017070b0d04011708707d20b0d011c087230b0d044401087070b2e0d040108700070b0d046e01600470b0d4401086070b04690126087
  | 7, 1, 5 => 0x9a070b0d04010871d070b0d042f087000b310d0401086070b0d44011c087340b0d040113087070b850d042f0872c07960b0d04017070d2004013808707960b0d370108725070b0d040108707060b0d3704017070b0d600401087071a0b040126087070b0d040f2f087070b0d04152f0870007060b0401266
  | 7, 1, 6 => 0x70b0d011c08607060b0d011c0874807060b0d04017075a0d04013808700070b0d3a04086070d5704013808707060b0d04010f7000b0401261308607060b0d0415017070b0d011c9c087070b0d0401d9087070b0d3a04010871d070b0d0201087
  | 8, 0, 0 => 0x70b0d04012f087070b0d040126087002c070b0d0401654070b0d040108700070d040138086070b0d040135087070b5a0d0401087070b0d570401087070b0d20040108707960b0d04010871d070b0d0401087070b0d04010f087070b0d041501087070b0d37040108700070b04012608634070b0d0401087
  | 8, 0, 1 => 0x70b0d04014d08723070b0d040108707a60b0d0401087070ba00d0401087070b2e0d040108700070b0d040108607060b0d0401087070b0d044401087070b0d040113087000b0d040113086071a0b0d04010870007060b0d04016070b0d04011c087070b0d04690108700070b0d042f08647070b0d0401087
  | 8, 0, 2 => 0x70b0d011c086
  | 9, 0, 0 => 0x70b0d0401086
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc8247ffe4203ffffffe6d7f49df37dbeecfbffea3baf957e5c3eff3f117edffb26a3b2b957e5836579379abc69fb7fff3ba0480100
  | 0, 1 => 0x5780202bc60203ff6df60480100cd34cae64ba7daa3b29954e5812f23f117895f92668962d3134a37ff3fdbfedfff27fffffe0480100
  | 0, 2 => 0x579379a9849d26a3659757e334188248a444920d95c4d66ab1a7ed0037db8001bdffff2091e6d1000579379abc69f27c86c45e253649
  | 0, 3 => 0x57a4a22bc7224bfff3bbffff9c0fffceeffffe7d95c4506a81a3c100823801c010b3fcff6ffb7ffff00031100001827ff2091efd9080
  | 0, 4 => 0xcd34cae64a0600cb2cd466d1609ffecae7fff62db340c459928689ffff357ffffb27ff6df7e6d3749dfb7fbefcfbfff3400019928080
  | 0, 5 => 0xa86c865439604b7edfefbf3efffff7dc7fe3fef4c000001fb7feff00c0ee812004dbfff3bbe6d7940ffffffffffff25956132c9cb1e4
  | 0, 6 => 0xffffffffffffffc8fc45e257e4900823801c010b3ff6df7fffb7edcd34cae64ba7d800000019280b6edc82477fa4203b7fbfa0480100
  | 0, 7 => 0xa8eca655f960483703ba1da81b6ffffff8120040000df6e0006f7f20480410304003ff6df7fffb7edffc8247ffe42003703ba1da81b6
  | 0, 8 => 0xffeebe7fff72faa1b23951e583600000076dbf3faa3209157e100000114180008d06a3baf957e5c3edf35cbee4fafdd144102880a1c0
  | 0, 9 => 0x571351aa069f24cb2cd466d1609451048a2428793fffffffffffffcd34cae001a503ff2495fff9281a8eebe55f970fbfffffffffffc9
  | 0, 10 => 0xffffffd5f974fbfffffff7f7f7fa8eebe51b17023fffffffff9180fffffffffffffd4a4ce4a71266d57d37dabe69fb4000001fb7f8f6
  | 0, 11 => 0xffeca67fff624a229ae91724c3ef23f937895f96fff2091fff9080a8eebe55f960dbb7fbfbdfefdfe0000007ededbb7fffffeac98180
  | 0, 12 => 0xf23f117895f926a328f157e142cfa3f9b7cddf9fc0092080004812a82c825419604800db6a0006d7ea8efbf55f978ffffffff9da8180
  | 0, 13 => 0xcd34cae64ba7dbffffff15a4936fa7f977cbdf96c0300900480000000000000000000000006257e7fffffffabe69fb7349229992c8b6
  | 0, 14 => 0xffffff812004015e4de6af1a7edffffffd5f974faa3baf957e5c3e571040aa0687015e4de6af1a7ed5793312bc69b27fffffe0484912
  | 0, 15 => 0xffffff81201c2481201040c1000fffffffbf7ffb7fffffe0484d3eff7dc7fe3fef4fffffff14a4912edfefef1b1f520000001fb7feff
  | 1, 0 => 0xffc8247ffe4200000000ea5b6c9ed7ccef67be7da2092091024812fffffffdfdfdfea3baf915a4836ffdb7d81200403c86c45e253649
  | 1, 1 => 0x579379abc69fb55c4506a81a3c1a8eebe55f970faa1b21950e58120dc06c876a0693ff65960480100571351aa869f244804042010201
  | 1, 2 => 0x5c06483220603ebfefdf7f7e7fa82e9a54d970fbb7f3bbdfef9f60024820001204bffffffe6d7f4900135180009d27dcfd67eb5ffed
  | 1, 3 => 0xfa3f937c9df96d5e4de6af1a7edffd965fffecf055c0000a818080faff357dfdf927ffb299fffd892a8480454384003fffffe2490301
  | 1, 4 => 0xffffff81e014b3defde7ef5ffedffffffabe60603ffffff57e110020ca3411b050211649e28f0a5eccdb6fae7cbb7fbffffff9dae9f6
  | 1, 5 => 0xa8eebe55f84003fffffffffffff0000000001b9ffffffffffffffffffffff7fbf7f800d32a0006976000000189458277e4de7bf3a7ed
  | 1, 6 => 0xffffffffff76faa3baf8078042c12833109841824000000a81a2c1ffffffffffe7dbffffffffffffff2bf3979d5f9b55e08e0af184ac
  | 1, 7 => 0xffca3c7ffe52b3fffffffffffffdfb4eaefcfa7dbfffbfbffffdfe579068abc687915e4de68d0a1e4ffffffab268f07fffffffffffff
  | 1, 8 => 0xfffffffffffffc0000015065812fffffffffffffc004d66000276dffbffbffdffffd5e4de6af18180a8ee3455f97023ffbaf9fffdcbe
  | 1, 9 => 0xffffffa3628790009a680004c3efffffffffedfb682b8e14745c2c57937981c014b3b7fbfbdfefdfe32c82419b44003ffffff54e5912
  | 1, 10 => 0x840860428004bb7baf9dfedcbe05004082020603fffdf7fffffedffd86cfffec793dcfd47ea5ffc9ffffbf7ffffbffdefcc5ef5fec9
  | 1, 11 => 0xca800004dbffffffbfbefff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007ffe0003ffffffe007e00000000000007800038f807e1c0efc3f007e01f80000000007e000003803981c607b7ffc3000000000
  | 0, 1 => 0x3800001c60003ff00e60000000cc30c0660187c3ffffffffffe1ff03f007801f800cf04066018201fc3fc07e01f803fffffe0000000
  | 0, 2 => 0x380398000000000c70607e63f10000000000000000000000001e0003fff8001ffffff0001e00000003803981c60003c00001e000000
  | 0, 3 => 0x3bfc601c7f84bffc301fffe000fff0c07fff87c3ffc707f81e3f1fc71f87fc18873f0ff01f807ff0000f3f8000783fff0001e718000
  | 0, 4 => 0xcc30c066000000cf3cfe67f9e0fffc0007ffe0003303cff9801e0fffff007ffff803ff00e7e00000003803981c607b73000019800000
  | 0, 5 => 0xfc7fc67e39f84b3ec3e79f1e1fd038e07803e778c000001fffffff03c0ff81fe07ffffc301e006000fffffffe01f800c13c1860e1fe2
  | 0, 6 => 0x38e3f81fe77bc0038000001c0000003801c00033ff00e7fff81ed000000000007800000001ff81ffcc000067f8000330fbf80000000
  | 0, 7 => 0xfc7fc67ff9f8480e00fe07f81ef038e3f800000000038fe0001deffc7fc67e39f8480e00e607f81ed03800001fe00003f03fe1ff81ff
  | 0, 8 => 0xffce3e7ffe703bf1ff19f8e7e1200000067f9f7f800000007e00000031c180018fc40038f80001c00fff1c1fe078fc730c30198061f0
  | 0, 9 => 0xfffffffe07fffc0e38fe07f9c0f00000000000783fffffff807ff0cc30c060018003ff0407fff820100003801f80033ffffffffffe00
  | 0, 10 => 0xffffff81f8703bffffffe7e7e0e000e3e00007003fffffffff800003803981fe07b40000e0070000c03c03f81fe07bc000001fffe1f0
  | 0, 11 => 0xfff0c07fff80400000e0070000cf03fc67801f84bff0001f800000000e3e01f8000330fbf99fe7dfe0000007ffe07b7fffffff818000
  | 0, 12 => 0xfc7fc07e01f8400000e007e000cf03f007801f803f1ff19f807e12fc3fc07e01f84000fbf80007dfe000f3f81f8783fffffff9800000
  | 0, 13 => 0xfc71c07e018fc3fffffe0000000fc7fc67e39f8480f00fe07f800ffc71c07e01884000000067fffffffffff81c607b73000019800000
  | 0, 14 => 0xfffffffe0188400e000007181e0ffffff8000700000380007e1c00fff0c07e0787c00e00e600001e003800001c60003fffffe0007e12
  | 0, 15 => 0xffffff8000783cc13c1860e1e02fffffff9c7ffb7fffffe0001c0effffc7fe3fffcfffffff9806010cc3efe6001f00000000007f9def
  | 1, 0 => 0xfff1c07fff8840000001ffffffffc7fc67e39ffcb30c3019806010fffffff801f8000038f80000000038039800000000000000000000
  | 1, 1 => 0xfff1f9ffc78ff40e000600181e1fc7ffe7ff9f87800381800e1c020fc03987fe07b7ffc706000000003800180060784cf04066018201
  | 1, 2 => 0xfc0ff87fe07ffc0fcf9e7e7e0e000e000000700330c3019fe61f0003fc60001f8480e38fe0001c00003fff8001ffffc0fc01e007fe0
  | 1, 3 => 0xfc3fc07e01f8400000e007001ecfff1c1ffff8fc7ff0001f818000f03f0079f9f803ffff19ffffe12fc40007e380003fffffe6018201
  | 1, 4 => 0xffffff81c00033cefce7e71ffedffffff81c60003fffffe07e0000000e3e01f870380000e007001eccc30f867c187f3ffffff98061f0
  | 1, 5 => 0xe3e01f80003ffc3e7fffe1fd0000000001ffffcefcffe7fffefffffffe7f9f7f800c30000061f000000019fe783f3e00e79f181ed
  | 1, 6 => 0xfffffffffe70380038f8070000c03803981c60034000001f81e3f1ffffffffff87c3ffff01ffffff0f03f3879c1f8300e00e0071800c
  | 1, 7 => 0xffc0387ffe0033f0fff9ffe7ffecfb0c067c787c3fffbf9ffffdfe03800001c607800e00e600001e0fffffffe078fc7ff38fffff9def
  | 1, 8 => 0xffffff81fe77bc000001f8e7e12cfbeffe7fff7fc0000e600001edffbff9ffc7fff40e00e60718000000e0001f870000e38f807f9c0e
  | 1, 9 => 0xffffff800007800038f80001c0efffffffffe07b40038e00701c0c03803981c000300038f807e1dee33c00019fe0003fffffff8e7e12
  | 1, 10 => 0xc40c60638004b3038f99fe1c0e0fc0c1860607c7fffce7fffffedffc0007ffe0783ffff07f81fff1ffff3e7ffff83bcefc01e71fe00
  | 1, 11 => 0xff800007ffffffff9f1e1fd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 218 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 218 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 218 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 218 then wireAt i else 0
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
  | 5 => 7
  | 6 => 246
  | 7 => 297
  | 8 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x706c02be410dca373a0b12ff3899cfc32099b7e50c97bd8f07612230
  | 6, 0 => 0x41e9521b41db393940663ffe401ac5c73ff00e5c3fc656a93e39add83bc5c0fb3aaba37b393cd1f638d311a1383773aa360e344e35eac25c35e154fc3469646d32c43ea631c10f9c3178bb003143446c307215ee2e00ebac2dbb1c112d9aa6282d07f6ce2ce7cb4b2bb4e0152b7f1a3b29f30e6f29784a0a292b0d6426ae8acb241c446a219eee9b20ff8bd52045feb61fc670f41d5c35fd1c1c4bf61b9a5afd1b5a45461aa5eb27188fbe6b1819ae8b1650c09a130d2b301082c09c103972281034fcec0dce4c490d9b3a5a0b9f8cd60af54d930a1ed7d509c30c5b0974d91a07e28b4807cf958907a99317053b3adc04f8e6f604d550b60405cf05027221e2
  | 6, 1 => 0x8b52bfcc867c0df58506683c848c29c18414aead83d52acc8375f55a83612bb28296880182652daf81b9c7fa814997617fc45dc07f01a1ef7ccf4f7a7c7beeb67a9dab6e79b37cc0755dd7707538c6ce7442aa7373dba5a2739570d0733110017234d1877204c12b71d085746eca75c56e413ef76db588ec6d8f0b716c67e7e06b9523a36af1adca6860962964a9967263af9dce628ec36b625f755b621b795061c122a9613ea6e860bc1c645fd338bf5ed599bd5eaae2525d8b8fbf5cee90aa5b28c6575a978a1657a017df54cd3d9b547977f8541fc46b51b40dff51939673506be08f50338ef64dd4e1c74bde64694adb1e6347037f744370fa3742a28073
  | 6, 2 => 0xc75b11cac4d7f435c48cc2f4c44c588bc11d5d39c0262a3ebc92f95cbc1a7008bb17bd64b9a2527cb887e1c1b7d9ebdcb6d73b30b6ccf55ab5f8d655b46441e4b30442d8b2ab37feb16974afaf2f8a87adfbabaeacdbc776abe5e80eaa53c797a98ed485a91b6534a7c2754fa673dfdba6646c86a63ab4d3a5918495a56d1f5da536e1eba41a6701a398c28fa2d12ce0a25921f0a2377242a230c950a1d18948a01844da9e1f421b9c960ec19b8a23709ae5e984996b0ffc993dbab498fd0b2b981c673a97ed192a95f7e3c595ed74ea953632fc949f578a93c6a09f9255715b925413f0914a4827909c97c98f0f263d8e67579b8d59286e8b7bfbed8b7230ff
  | 6, 3 => 0xff5c3870ff56c62afe90c564fe123147fc6a3ed2fbeb1731fb7c33c1fa3d5161f9bb783cf95eda95f8acb5caf859b5fbf7d47fd5f5c2c6e4f4356bf3f1e563fdefc160f3ede024b8ed1c273decf06c1fec7c6d3deb0fbc7feb0ab472eab85ae7ea376652e9ea5384e8a3503fe72031b5e6e8a1d2e45a91bfe343ada4dd5a738fdd46188ddcf78517dc0183aad9f1e1d4d8e7e8cdd7d7d0ead6a04acbd4fecc72d48f48f4d4607150d3e7354bcdc82b96cc4fe07ccb1b14a7cab36f25ca2cfb59c9032195c8605e4ac8445d43c819a5d8c7efee25c7be04b8
  | 7, 0 => 0x3bfc7fb33b981ee439e59e3b38feec04389d479a37c4265637209aee352057f3345cc56633cb7f3232b06b5f31b48430315bc645307215ee305b944b304fade52fa9eda22ee77eef2e63b11b2d40ea3e2cad3b7b2c31e18b2ac6843e2a82883329232b4728af9a5f28207c61278417b126569c1025f2d2ef24ff4721229309582147b2fd1fd2dd661e376b501dd6fe441ce086db1cb732851c86d34e1b105db816a42e161684de2d162ccfa61594b5f2157f099d1481e5d81034fcec100b99e30f714b620e9a74930c317dcb0b2e44050ab1a8840a67b3180a52e6f60a04aa7a08cd4ee108990917084ef3d50837428406bfb2000270056701a3e0d900c88a75
  | 7, 1 => 0x7a5445877a44b461799caff5765f8bb77646de6b7645f51275656fe2755dd770754595277504c40274a00f5773e7d5d772b9588b724e37d1707f123a702836726f8c1d706eca75c56d61b8066c476c936945d5c368fcf8f568341ff06824fd2965e77774635a9ce362662c9d5fd5ebf55d3a95795d06666d5c8a06e65a6d6e2f5a44be38598824d559870de05978f4fe591a7b9853e30ad053b5c66e534c5fca52a6e01851b368b94fda7b884ef623904c7bbd904bba73754a7aa79a47fe250146b4807345aa5e72452feca745056e0b43f025864190ca3440a8b60f3fd033a13e6c6bd73e4b3d223e03ce1d3deeea8c3d43f7053d2617ac3cfd60e03c809ff1
  | 7, 2 => 0xabe5e80eabd398e1abc8c376aaa2a43aaa03678ea8261669a789cb4da7759422a72643bba6aaa7a9a673dfdba4a41a72a41c08bfa30e6800a2aa32e5a258f0b7a1fb97eda1c42cbba13e3edda0c8261d9dcb88ec9cc284059bcc592d9af29443991e1b8198d50eed983930379707c628952d4d4c94b6ef5f942043d8931a7e0892e6c63c9119d44c910650fa901bf6448e26592d8d373c838d056f3f8cdb68298c3cc8988c1c8bfc8bf8850189ce2f2489c2629889235b8a884e22da8728ca3f864abbef8567869f84970201848c29c183ffe23783d52acc83bce88383ab7319826b27478085d470806fb2f18040fabf7fb0708f7d4367107c500c197bb930a7
  | 7, 3 => 0xdbe94161dbd9ce0cdb1a4b62d9d450ead95a8b66d89c0bcfd6e48293d6cbe2acd640fc17d606fc28d5c3a1fcd52404b5d4fda851d4eb6d6ad48f48f4d3d61630d309f04ad2a99eb5d17bb78fcf703504cda249bfcd6949b4cce26198ccb413c7ca612a65ca2cfb59c9465139c75b11cac6e0ea5fc6cc8c14c59157cac4e4473ac49a4cfcc4522614c113c4adc0b46beabffa5c0dbf6890afbe8ae8f7be892f6dbc320ea2bc0a6c6fbb198632bad86b03ba3963f5ba018b47b97543bdb94a8c52b8108679b7d8ef77b67d8f0ab642d45bb5bcfde0b50bed72b4aa0870b371c355b2854fa6b1a19a32b146d476b0b06958b00ae9a6aea8c2a4addfa7d0ac697835
  | 7, 4 => 0xff9279abfe541c63fd8f075efbce96c6fb2b4d89fae1db0dfa69a470fa27f0cbf95b2466f667fa8ff629cd70f58b4f82f51a9de7f4e981c5f49540dcf37fab4af2af5709f0660ed2efe662c2efc707c4ee2e736eec0b32d9eafd5c43e976a105e82d7fd7e63e0d27e5d76e0ce587600ae53d6a9ee516c73be4776b9de30cfa0ae15b4994e117a08be102880ade99ae29de7714cdde494dd9dd45bceddd0337f1dc0183aa
  | 8, 0 => 0xfa27f0cbec0b32d9e63e0d27dd0337f1d89c0bcfd6cbe2acb94a8c52b146d4760ab1a8840837428402700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x25041200002004000080100000000000000001000000000000000
  | 6, 0 => 0x100000004000000100000000000e10200000004000000300000004000e10000200400001210200000008000000300000004000000100000000000210200310404000a1020000000400000010000000c0080100000000080000002000484000000000000284000000001000000000080100
  | 6, 1 => 0x4000000100018400000210200008408000210000000004000000300038400000000094104800000000100000000000000100000008000000200018400000000100008400000000300000008008010000028400000610000000000000000100000000001210000000004000e1020000000c0000003
  | 6, 2 => 0x8408001210200000000000000300018400000210000018400000a1000000000c00000010010440000061020004840800121020000000800061020000000c000000200028400000000100028400000000000018408000000200000004000e1000000840000000020000000c0000002000084000000003
  | 6, 3 => 0x4000210000008408000000200028400000000200008408000000200000004000610000000004000e1000000000c000000300008400000000100000000000000000000000000000000018408000000000000000000000000048400000a1020000000400000000000000c00000030000000c0000002
  | 6, 4 => 0x38400000a1000000000400801000000000c000000200048408000000100000008000000100000008000e1000000000c00000020000000400000020000840000061000002840800000030000000000000000000000000000030000000c001210000000004000000100000000000000100000000000e100
  | 6, 5 => 0x48400000000300000000000e1000000000c001210000000000000000300000004000a1000000000c000a1000000000c00000020000000400000010000000c00061020000000c00000000000000800000000000000800000030000000c00000010000000400000000001840800061000000840000c4101
  | 6, 6 => 0x38400000a1000000000400061020000000400000020000000c000e1020001840000000010000000c00000030000000000021000000000c000000100038408000000000000008000a10200200400001210000008400000000000000008000000000018400000000100028408000a102000284000000001
  | 6, 7 => 0x400000030001840800000030000000400021000000000800000010000000000021020003840000000010020040000000030000000c001210200048400000000000000004000610000000000000e102
  | 7, 0 => 0x28408000000300000000000000000028400000610000000000000a1020000000400000000000000000000000000000400000010000000000000020000000400061020000000c000000200000000000000200000004000000200018400000000300000000000000000000008000000200000000000e100
  | 7, 1 => 0x400000020000000400000010000000000000020000000c00000000000000800000010000000c000000200000004000a1020000000800000000000000800061000000000c000000100018400000a100001044000000002000000040000002000000080000000000184080000001
  | 7, 2 => 0x800000000000000400000010004840000000000000000400000000003840800000020000000c000a1000002840000000000000000c0000003000284080000000000000000000002000000000000001000000080000000000284000000003000000000000002000000080000001000000040000000
  | 7, 3 => 0xc000000100000008000e1020000000c000000000008408000000000000000000000300000004000000000000008000000200000008000e102000000000000000000084000000002000000040000000000484000000001000000080000002000000040000000000000000000000000000000000003
  | 7, 4 => 0x8408000000000008408000000200000000000000100000004000000100000000000e10000000008000000200000000000000000000000000000200000008000e10200000000000000200000008000000200000008000000000000008000000200048400000a10000000008000a102000000000000000
  | 7, 5 => 0x800000000000000400000020000000800021020000000c00000020001840000000010000000000000020000000c0000000000000040002100000484000000000000000080000001000000040000000000384080000003000084080000002000000080000003000000080002100000484080000002
  | 7, 6 => 0x21000003840000000000000000400000030000840800000010000000c00000020000000400000000000000000000020000000800000020000000c00121020000000800021000000000400000030000000c000e1000004840000121020000000000000000004840000000010000000c0000001
  | 7, 7 => 0x61020000000400000030000000400000000000000c00000020000000400000000000000c00000000003840000000020000000800061000000000c00000000000000400000020000000000000030000000800000030000000000000000000000c0000002000484080002100000000080000000
  | 7, 8 => 0x20040000000000002840000000030000000c00000030000000400000000000000000021000000000000000030000000800000010000000000000000000000000000030003840000121020000000000000020003840000000020000000800000000001840800000020000000c0012102000000080000000
  | 7, 9 => 0x61020000000c000a102000000040006100000000000000001000000000006102
  | 8, 0 => 0x80000000000000080000000000000080000002000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 7 s ws hint
  | 1 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_79 roots_79 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 37 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 37 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 306 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 306 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 365 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 365 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 33 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 33 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 10 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 10 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (35, 3), (6, 4), (7, 5), (13, 5), (69, 5), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (35, 33), (41, 33), (97, 33), (35, 34), (38, 34), (38, 36), (39, 37), (45, 37), (101, 37), (41, 40), (43, 42), (46, 42), (45, 44), (46, 44), (69, 65), (73, 65), (97, 65), (70, 66), (71, 67), (75, 67), (99, 67), (69, 68), (70, 68), (73, 72), (75, 74), (78, 74), (77, 76), (78, 76), (97, 96), (99, 98), (102, 98), (101, 100), (102, 100), (105, 104), (107, 106), (110, 106), (109, 108), (110, 108)]
def r1sG : List Nat := [9, 6, 7, 11, 35, 6, 7, 13, 69, 9, 11, 14, 13, 14, 35, 41, 97, 35, 38, 38, 39, 45, 101, 41, 43, 46, 45, 46, 69, 73, 97, 70, 71, 75, 99, 69, 70, 73, 75, 78, 77, 78, 97, 99, 102, 101, 102, 105, 107, 110, 109, 110]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 5, 8, 10, 10, 12, 12, 33, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 44, 44, 65, 65, 65, 66, 67, 67, 67, 68, 68, 72, 74, 74, 76, 76, 96, 98, 98, 100, 100, 104, 106, 106, 108, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [118109100900609]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 3
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb002867463b4bd2f1a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0ffff0000ffff0000cccc0000ccccffff000000000000ffff00000000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fffff0000ffff0000000000000000
  | 0, 1 => 0x5555000055550000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x547380654763265432106
  | 7, 0, 0 => 0x5473206
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe73999e7c39e6ffffffb5f6d7effc044fffc010f83e22fa0be89b5ad78b1e6c7e5ad6f75f3d7dd18c666183c619ffffff0410100
  | 0, 1 => 0xa52908a0c2822
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc63180c7831e0ffffff3060c1effc000fffc000f83e00f803e00318c783060c1e000077071c1dd39ce7f387ce1fffffff0000000
  | 0, 1 => 0xffff88f8e3e22
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf430afe8166842f6bd497412ec1dd0a2c92a7900e741013
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x81
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_79 roots_79 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (35, 3), (6, 4), (7, 5), (21, 5), (69, 5), (21, 17), (49, 17), (22, 18), (50, 18), (82, 18), (23, 19), (51, 19), (83, 19), (21, 20), (22, 20), (35, 33), (49, 33), (97, 33), (35, 34), (38, 34), (50, 34), (38, 36), (39, 37), (53, 37), (101, 37), (49, 48), (50, 48), (53, 52), (54, 52), (69, 65), (97, 65), (70, 66), (82, 66), (71, 67), (83, 67), (99, 67), (69, 68), (70, 68), (82, 80), (83, 81), (85, 81), (113, 81), (85, 84), (86, 84), (97, 96), (99, 98), (102, 98), (114, 98), (101, 100), (102, 100), (113, 112), (114, 112), (117, 116), (118, 116)]
def r1sG : List Nat := [6, 7, 35, 6, 7, 21, 69, 21, 49, 22, 50, 82, 23, 51, 83, 21, 22, 35, 49, 97, 35, 38, 50, 38, 39, 53, 101, 49, 50, 53, 54, 69, 97, 70, 82, 71, 83, 99, 69, 70, 82, 83, 85, 113, 85, 86, 97, 99, 102, 114, 101, 102, 113, 114, 117, 118]
def r2sG : List Nat := [2, 3, 3, 4, 5, 5, 5, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 33, 33, 33, 34, 34, 34, 36, 37, 37, 37, 48, 48, 52, 52, 65, 65, 66, 66, 67, 67, 67, 68, 68, 80, 81, 81, 81, 84, 84, 96, 98, 98, 98, 100, 100, 112, 112, 116, 116]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [130251141415938]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 2
  | 5 => 13
  | 6 => 86
  | 7 => 163
  | 8 => 21
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x68aa929f4d4933e8
  | 5, 0 => 0xdddbd830c666b72bbc9e0c5fb7eac119b52011299c5e8b3083c8ec397c512ae273609fc025840517198663c70ba4497706ddbbb1
  | 6, 0 => 0xc294dff8c27a8a11c1fe6304bf357cd6b95118feb74e947ab6f2b729b6973ea8b358ab00afc0815da8d3ec479c6796779a1ec2b38a2afb258839ed5086483e0a834029a382eec2df7fcc528e7cf134437ac059917a00a73c77428853749def687489770e73e907257058efe5704db97c69606e03682e6a40667594706606ecd56499e03d632bce8a622aba9a5ad889af58937a20582af3175649d6c4547c48775345307951efe2f34ddff5794d36be974cb02eb74c3470dc472c71b93ffddb293c2940673bbf85aa396f661135e6ddb6341a8fc03231c1c5303a12382393a17021fa1ff120d9c71a0ff6b8db0f14369e0c39185307b12371058669c90565e53d
  | 6, 1 => 0xfa1aafbcf7e83228f3e61043ea0617d8e78d391ae66e9462e28b1830e1c4a80ee18510c5df8b0a1dde2b8f97dbc3c8bdd5bb52b7d2fd2c71d11cc44cd0b81ce2d07d1d74cfe07d54cda1ff29c8628c63c5346467c4d4d179
  | 7, 0 => 0x6d82d35e6d2c3f376ca80bac6b141e5169eef55068dcad7868a91a6068a04e18658e96d0658ad44c64d18cb46401fe6f6129d14d60c8090a5f1461785ea706175e23572d5d9190a25abe33c858f7489f58a4851454e35e65526be69851e7b30d51e18ea05159565950b4b16550137b694edae85f4ec1a13e4db40bfd49d7b28a4894325644fbf1ab43aae4364061a9a83f67a3c23a3271b73885bb833847de3e355751373156816d2e91f75f2c6492d52c18afd32b62c2a7293808ff284b994b231af6911ffb6b321f7219181edcd1541e82788519bbeabf1737ab28169bafda169628ce122985dc0e3e04a80d8b40ac09e4a63d05cfc8b405a2c1660047c90e
  | 7, 1 => 0xda118067d934b397d89513fbd7eed8a7d69cfe7cd61f2136d525f279d329a4ced2e2d68ad1cbb570d1b30fc8d06f8f94cff66a26cd4aed19cccef40dc6ff8b21c236661cbb948494ba768e7eb91d70d1b62eca5ab59dcfffb4df1b52b48d1143b3aecde6af3cba3eacac4225a6c1234ba4fe4c439d1b52099a0fd29196a71b479340e5b993133d3992fbfafd91b10985917c1da58f515e738df636c48d16c1828b82cc898b4bf2108ad2a9c58abff85e894d077c88413b2f870c7ed484d9840a82ee0ddf8241fd60817a339a816f44237fe9432a7f53fc897ed387667c979d667c78e71c792a648478f638a1788e7f3973da1a367370b12071af608e713a240b
  | 7, 2 => 0xfe42d25df993e6e5f8ebe836f68df75ef648d889f610c9ebf4647da5f2fa1950f1b43e60f14f0746f0626435ef9ab1c5ee61fca2edbd8510ecec2e1cec7dc5a4ebdd5badeb787581eaaaabf5ea12bcc9e9d46dc5e716cde7e69cb4a2e6826355e5d0f2f7e590e7f5e531045ce47f18cce338c113e2026c9fdf952a18de51a9e4ddb33992dcc891a5dab96939
  | 8, 0 => 0xfdf919b2f8739231eda32f29e1bfe3c0d3ddc970b16773e69c3a8c397ec2570e79675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd64980b2963548af55fbc4a4a5b2202474c026c3214543f840c0f5fe5
  | 9, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xee00ee00ee00ee00ee00ee00ee00eeff00fa00f000f000ff00fa00f000f0aa000000aa000000aa000000aa0000ff00aa00ff00aa0000000000000000ff000000ff000000ff000000ff0000ee00ea00e000e000ee00ea00e000e0cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 1 => 0x330033003300330033003300330033ff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0990099009900990099009900990099ff00aa00ff00aa00ff00aa00ff00aa5500550055005500550055005500550000000000000000ff00ff00ff00ffaa00aa00aa00aa00aa00aa00aa00aa
  | 0, 2 => 0xff00ff00ff00ff0000005500000055fe00fa00f000f000fe00fa00f000f0ee00aa00ee00aa00ee00aa00ee00aaff00aa0000000000ff00aa00000000aa005500aa005500aa005500aa0055660066006600660066006600660066cc003300cc003300cc003300cc00330000ff000000ff000000ff000000ff
  | 0, 3 => 0xbb00bb00bb00bb00bb00bb00bb00bb220022002200220022002200220022ee00ee00ee00ee0000000000000000ff00ff00ff00ff0011001100110011ee000000ee000000ee000000ee0000ee00ee0000000000ee00ee00000000880088008800880088008800880088ff00ff00ff00ff000000cc000000cc
  | 0, 4 => 0xee00aa0000000000ee00aa0000000000000000ff00aa0000000000ff00aadd00dd00dd00dd00dd00dd00dd00dd440044004400440044004400440044dd005500dd005500dd005500dd005511005500110055001100550011005500000000ff00ff0000000000ff00ffaa00aa00aa00aa00aa008800aa0088
  | 0, 5 => 0x770077007700770077007700770077ff003300ff003300ff003300ff0033330000003300000033000000330000f100f100f100f100f100f100f100f1ff00ff0000005500ff00ff00000055aa00aa0022002200aa00aa00220022ff001100ff001100ff001100ff0011ff00ff00ff00ff0033000000330000
  | 0, 6 => 0x33000000330000003300000033ff00ff0011001100ff00ff00110011ee00aa00ee00aa00000000000000000000550000005500000055000000551100110011001100110011001100110000ee000000ee000000ee000000ee0000000000000000ee00ee00ee00ee00000000ee00ee0000000000ee00ee
  | 0, 7 => 0xff00aa00ff00aaff003300ff00330000000000000000cc008800cc008800cc008800cc0088ff005500ff005500ff005500ff0055550000005500000055000000550000aa00aa00aa00aa00aa00aa00aa0000ff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc0000
  | 0, 8 => 0xff00ff00ff00ff0055005500550055ff00ff0033003300ff00ff00330033ff00ff00ff00ff00aa00aa00aa00aa000000000000000000000000ff00ffff00ff00aa00aa00ff00ff00aa00aaff00ff00cc00cc00ff00ff00cc00ccff00ff00ff00ff00cc00cc00cc00cccc00cc00cc00cc00cc00cc00000000
  | 0, 9 => 0xff00ff00ff00ff00ff00cc00ff00ccff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff000000ff0000aa00aa00aa00aa00aa00aa00000000ff00ff00aa000000ff00ff00aa0000ee00cc00ee00cc00ee00cc00ee00ccff00ff00ff00ff00880088008800880000aa000000aa000000aa000000aa
  | 0, 10 => 0xaa00aa00aa00aa00880088008800880000cc000000cc000000cc000000ccaa00aa0088008800aa00aa00880088ff00ff0055005500ff00ff00550055000000005500550000000000550055ff00ff00ff00ff00ff00ff00000000ff00ff00ff00ff0033003300330033000000003300330000000000330033
  | 0, 11 => 0xcc00cc00cc00cc00cc000000cc0000ff00ff00ff00aa00ff00ff00ff00aaff00ff00ff00ff00aa000000aa0000ff00ff00ff00ff00ff00ff00cc00ccaa00aa00aa00aa00aa000000aa0000ff00ff00ee00ee00ff00ff00ee00ee000000000000ff00000000000000ffff00ff00ff00cc00ff00ff00ff00cc
  | 0, 12 => 0xcc00cc0088008800cc00cc00880088000000000000000055005500550055cc00cc00cc000000cc00cc00cc0000ff008800ff008800ff008800ff0088aa008800aa008800aa008800aa0088aa00aa00aa000000aa00aa00aa0000ff00ff00ff00ff00ff00ff00ff0000ff00ff00cc000000ff00ff00cc0000
  | 0, 13 => 0xff00ff00ff00ff00ee00ee00ee00ee000000000000000033003300330033ff00ee00ff00ee00ff00ee00ff00eeff00ff00ff00ff00cc000000cc0000ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000ff000000ffff00ff0088008800ff00ff00880088ff00ff00ff00ff00ff00ff00aa00aa
  | 0, 14 => 0xcc00cc00cc00cc0088008800880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc04284406080804
  | 5, 0, 0 => 0x32c540805283408508a38681260147031a48028e1a4440050c0441000a181881e0147031a300286060440450c2c08500a181811401448606044286061c0805
  | 6, 0, 0 => 0x1c340882075818d2a0508061c34088201187031a050006123818d143d87031a7cf0060c2c181100187031a2079d6123818d2a0587031a2078461c0c6811071869a36044006063439a320187031a0441861c34088206187031a044176
  | 6, 0, 1 => 0x280c6870201848e063439960634d081e01848e163408561234088208587291a0440061c0c6881ea1818d340441d60634aa70201818d02213006063450f420187031a9520061238681144187031a8c08061c0c681440184831a207a16
  | 6, 0, 2 => 0x16506810a0187031a0550061a6c0884201818d0e6508061a68088200187031a1d7806280c6811401858d021508061cb86885a01870d360450061c0d601100195831a044006125018d022187031aa878061a045104201848e1a6c0886
  | 6, 0, 3 => 0x1c2c6810a11818d022108461239c8d7021870d7021b8061c0c68114759b031a04400612386881e4187031a0450461c0c69502d5870d0215a0061c0c6996601870d022190061c0c6951e0187031ac408861c3439b3201818d02218006
  | 6, 0, 4 => 0x1c0c6881ef987031a1de806280c6881e01873c1a05d8061c34d881e019c8d70210806120c6811485870b1a147806280c681101186881e4108061c34d81107587391ae050061c0c687327587031a05d00606340884275870d143c8006
  | 6, 0, 5 => 0x28340882001818d340450061c34399200184831a6808861c0c6c18021873f06340886
  | 7, 0, 0 => 0x6340c51084038e06340c71401e30e063440f00e3818d02219807123818d0220cb8e06343813201c7031a0628a00e3818d022220071c0c69f103c03c31c340882001c73c063408a00e3818d103cf00784386811040038e06352811401c18d022052100e0c68170210807
  | 7, 0, 1 => 0x9c3818d103c038e06360881e01c7031a1c0883ae3a6831a2078071c0c681113003c61c0c6811001e58e063408800e0c681106508071c0c68110bc038e063409f1001c7031b2808800e3818d026450071c0c6811124038e06340889001c70d022084800e3818d0220f007
  | 7, 0, 2 => 0x1c0c681114c038e1b040882001c009063408842c3a68d02208007a43818d103c03801ce46b8100187031a2288f00e397031a2078071c0c6950220038e06343881e01c7031a0445000e39c831a20780700247031a04530e063440f2001c74f063408800e0070d103c8006
  | 7, 0, 3 => 0x1c340881e40038e0634088a201c72e063408800e247031a0440571c343811040038e9a340b81001c7391a0441000e0018d0229080612385831a04438e0634088aa01c7031a0452400e3818d102878079c386811040038e160c6870201ea0e063408800e3818d70207807
  | 7, 0, 4 => 0x1c0c681116403831a1cd011001c7031b1440f00e2618e06340887b03818d0220038b06340884201c7031a0445700e38681102880071c0c6881eb40389843818d0221c7031a0428a00e39c8d02e040071c0c6811158038e160c6811401c70d022085600f4870d02208007
  | 7, 0, 5 => 0x1cf018d0220038e06343883201c7031a06f8800f487031b040887bc3818d022003c31c0c6811401c594063408800f4874d063408871c0c681117403dc1c0c6811001c7031a9408800e3858d022028071c0c681116c03da1c0c6811001e10e063408a00e0c68110150807
  | 7, 0, 6 => 0x1c0c681ce20038e0634088cc01c7031a0443400e0048e063440f61c0c681ca20038ec80c6811001c00e0634a8100c3818d022318071c0c6811188038e1a044192001f08e063408800f807031a0440071c0c681111c038e06340bd1001c70d031441000e3818d10647807
  | 7, 0, 7 => 0xa83818d022803891c0c6870221c76b063408800e2473906340887123818d0220838e9a0c6811401c7031a0443700e3818d02235007000c6881e8403691c0c6811001c0091c3408820c2670e063408871c0c68114ec038e160c6811011f40e063408800e007031a287806
  | 7, 0, 8 => 0x1c0c68111b8038e06340884801c7031a1c08a00e0c6c102210807123818d02e0438e720c6811401c76d063408800e3818d03b040071c0c6811440038e06344051e01e6831a0442100e0070d022880069c3818d0228038e160c6881e01c48e06340881ee3818d82045007
  | 7, 0, 9 => 0x6340881e84038e16340882001c00e063439900c3818d02e050070634381108403b906340884201e10e063440f00e0c681104108071c0c68111c003d21c0c6811401c00e163408500c3818d030040071c0c6ef022003891c0c6811029c00d022082100c3818d02287807
  | 7, 0, 10 => 0xe1a1cd811001e18e063440f00e0070d36044006
  | 8, 0, 0 => 0x1c0c6811064038e06340c51001c7031a0440a00e3818d02e04007a43818d0220038e06340881e01c7031a1c08800e39c831a0440071c0c681104003801c340882001a70e063408800e3818d820440071d3418d022003801c0c6881e01a18e063408800f087031a044007
  | 8, 0, 1 => 0x3818d022028071c2c18d0220038006340884201800e063408a00c0048e06340886
  | 9, 0, 0 => 0x7031a044006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffffcebffffb7ff501e102a04f1a0f6ff7d84084840f23f147a45ffa0fffcebffffb7ffaba3be51f37e1fffffff84084840
  | 0, 1 => 0x545c41ae0c81e0ffc8217ffe2504cd34cae7a192fb00823801127016f6ff7dff5ffff6ab218650e10e090000007bf7b7bf54de79af1ef1f6
  | 0, 2 => 0xffffff84a84849fffcebffffb7fff6ff7dff5ffff6f6c8217f5e2504591e922aa4f1a9ff7dc7feed8fe9a66355d4497e400dc0eb85ba005f
  | 0, 3 => 0x54de79af1ef1f6545c41ae0c81e0ffffff84084840ffffff84084840f23f147a45ffa0ffc8217ffe250400823801127016ffffff85ba485f
  | 0, 4 => 0xf6c8217f5e250400375c8001daf2aba3be51f37e1fab218650e10e09ab239650e17e0909008200a000090037de8001dafb54de79af1ef1f6
  | 0, 5 => 0xff7dc7feed8fe9f67f55fe4dffe0501c002a0481a0cd34cae7a192fbffc8a37ffe250d54dc61af1ea1e4f23f147a45ffa0ffffffae0cc9e0
  | 0, 6 => 0x4404184080040ffc8217ffe2504f6ff7d8408484009008200a00009000000000000000dc0eb85ba005f0000007bf7b7bf0037de8001dafb
  | 0, 7 => 0x7b57b7b6f67f5584084840a2a33c51537e16fb3f967ae5ffa9a2210450410e0054de79af1ef1e4fbbfbe7bf7ffbfa2231450417e00
  | 0, 8 => 0xffffffd4e94e49ffdc61fffea5e4ffffffaf1ef9f6000000000192bbffde79fffef5f6ffebbf7fff7f1fffffffd5fb7e5faba3be51f26c04
  | 0, 9 => 0xffffffffffffffffff357fffffa4fffffffe4dffe054de79af1e6144ffde317ffef5a4fbbfbe7bf7ffbfffffff851a785604c069851a0056
  | 0, 10 => 0x54de79851a70560980aa01b2001f54ca392f1e7116ffe9a77fff2f0d00218600010a09fffffffffe6d44ffffffae0cc9e0001440800080e0
  | 0, 11 => 0xaba3be50417e00ffff7dfffffff6ffffffae0cf9e0ffffffffff7f5f54de79ae0cf1e0ffffffffffffff0000ca8000005bffffbf7fffffbf
  | 0, 12 => 0xab823851f2741600000050e10609aba33451f37e04f2bf3c7b57ffb6509e382b16f1b654de312f1ef1a4ffffffffffffe4ffeb357fff7f04
  | 0, 13 => 0xffffffffffffff0000002a0481a0ffffffffffffffffffffd4497e40ffffffff5ffff600000001b2001fffca397ffe7516fffffffffefdf6
  | 0, 14 => 0xaba3be01127816
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38e3f877e7ff7fc30c07f8f8078000e0000007180f03f3980000000f03f007801ff80000000070e007003803e00707e07ffffff80000000
  | 0, 1 => 0xfc7fc1ff8f81f8ffc0007ffe0000cc30c067818078fc71f87881f00ef03f39ff0ffff6fff1c678f18e090000007fffffff000e39870e71f6
  | 0, 2 => 0xffffff80f00009cc30c0678f8078000e39870e7ff6f000007f0e00000fcec600f07189038e07877e0ff10c40c1878e7e780fc0ff87fe007f
  | 0, 3 => 0xfc7ff9ff8ff1fe000e01870e01f0038e3f80000000fffffff8818008000e0000007f80038000077e000000003800007006ffffff80700007
  | 0, 4 => 0x70e0000003f398001fff6fff1fe78f1fe0f03800600700e01fff1c678f1fe09fff1c678f18009003fff8001ffff000e3980007186
  | 0, 5 => 0xffffc7ffff8ff9fc7fc1ff8ffff8f03f0078018180fc71c07f818078ffc0c67ffe0009000e01870e01f0fc7fc07881ff88fffffff8018180
  | 0, 6 => 0xc40c1878e0078fff1c07fff8008000e39800000000fc0c600f00009fc71c07881800803803f877e0077000000077e7ff7000e3f80007ff7
  | 0, 7 => 0x7f0ffff6fc7fc18000000000003800007e06ffffc678f1ff89f0310078018e00000e39870e7180f3bf3e7871ff8700000000007e00
  | 0, 8 => 0xfffffff8f18e09ffffc1ffff81f8ffffff870e71f60000000001ffffffce39fffe71f6ffc03e7ffe7e07ffffff80707e0703803e00700000
  | 0, 9 => 0xfffffff871ff87ffff007fffff80fffffff801ff80000e39870e0000ffce007ffe7180038e3e00707f87ffffff80007006000039870e0076
  | 0, 10 => 0xe398000700603803e00700007000038070e7006fff1c67fff8e090031c600018e09fffffffffe0000ffffffff8f81f8003fc1800181f8
  | 0, 11 => 0x3803e00007e00ffff39fffffff6ffffff80007180fffffffffe7e07000e3980007180ffce3ffffe7ff70000ff8000007fffff3e7fffff87
  | 0, 12 => 0x380380070700600000078f18e0903800000707e00f03f387801ff86000e3800007186000e00070e7180ffffffffffff80ffc0007ffe7e00
  | 0, 13 => 0xffffff877e7ff70000007f8f81f8f3bf3fff7ffff7ffffff80007e00ffffffff0ffff600000007fe007fffc0387ffe7006fffffffffe71f6
  | 0, 14 => 0x3803e00007006
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 113
  | 7 => 293
  | 8 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8e312aff8b6396a8896acb2985dde6248398d695805981e47e41586f77b58b2c7538bfd372a9630571f79ade717e522d71211ece6d249bbe6bef24d86b03379e69d370dc66ebef0366c2c4d165ee505f653c547f64980b295f857c045f1fec355ecc6f865da3518d5ca320dc5c0f73dd58e8b33658bdc560513dd1e5502c28744d58b1684d04a4e54cff7c664c026c3247e87d5f472b817f47083eb73faa3f453f92ade63f228a953e50acaa3cc07a572eb1b2792e1ab8c62b87abd72b1bc8ba212aca6d1ec92f9d1a17f44918a181bc18938d481616f972160024af132506640e8f9ec40ad1c18908952b76063afdfa05d0909b0528d9f80387131100c0af2c
  | 6, 1 => 0xfe43e3d3fd4b70cffca96691fa422d6cf8ebe836f89b9b82f7670f21f3191b19f2de94dcf1a108e0f128825ceef9745feec74c41eea62ac4eda32f29ed9a4248ed03bf79e6fb4973e413c79ae31628f6e1f8139ee1bfe3c0e0c41074e0bba9aadacb2a24da29ae90d631ad4ad5340ea6d3ddc970d3cbc9aad3044fddd1f357cbcce90fd4c547f556b7472d57b4df1b52b2b461aaa561d4aea4735cb5a37271cea2ffb4e69ceed49c9a3c5e7998ef20db96bd71d6969bd34a910c494a907088b48e591310
  | 7, 0 => 0x354c812534989df7345aed4d33d6a4d63318f0213273146f31687bfd3129b62e2fa4386f2e09f1da2d2aea032d0c838f2a62c7212988420629239c5e28380d7927019c242695ba4b2536d5d123558415224067bb2070480b1f6895921de1000f1ce02ad81b0d562b190153b618b39ffb1845e2d518117ee516e2b8221647796015ac82ad1587ceaa14edab8d1465ecc913c64c3813c3225a135bf4211349993b1187bfca10828d5d0ef2b9110e9b0d340e6bfd2d0df5a29a0cc8c6bb0c4fb6220bb3c4e30b853ec7095f2c05095590d807cdee1a056e5461054b611805235fb7043a100c02f4351c02b7c1cb01e1997601a25af100e57b52005894860013884a
  | 7, 1 => 0x775cda78773ca50e75c7342a7521f3e373aa7b1073a90bd57076e6096fad8d066eed841e6e6f25296d6ff42e6d1d52026cfa4a3d6bfe2a846b2803c46a5b061b6981f9dd6916a8ab68c18cd8684070ad68190a0766c2c4d166ab7b956679b06065c860c0652e58d164f4aa6963b5424963039f2962d82733616e68df6101d2fa5fce0b355e77bab259cd4d195951a0b457d2d3e557d1f6e057a475fd55a81a3d558b1d7654f94b37538c39cc5210d3225095a0624e4c53e14c387a284a42883c49efdc904987d4fa480baa0647eb42a246f9792b46d28cc8457a7ca8407be960406f2f0540552ebf3eed471b3e53fa0f3d6536cd3b9a1fb937787828356b8d6f
  | 7, 2 => 0xa01865279fe837d69fdecaaf9edb26699d5b78939d145ff69cce465a9c21a01e9bd693879b34a9dc9b19da839b08d8a697393fbb967cc309967b9b2f96475a6b96197ac693e71bfc93caca7892f883ab92efca3d91f0a4e391bc625490eafaf190d842bd90cdca039093f34590791a2c8eaa7cb38e085d598d9bb81d8d26be568cc1c97f8c9ed8f18a741f4989778eb98968f9af89419dd9892deb7187e810818696365685c3903d858fe9348574695e84b95f0e83bda2bb83792c098218825681ac47a281572bcf812c6ba28068c76e7f8dc6797ec2570e7d8a49607ceb13397cd086c37c894f2b7bc5521179e044d479911df578382b0c78363ec07763797b
  | 7, 3 => 0xeb7e2df2ea34f54de7d17529e52ac1eae4ec3c67e422cd46e3d3a667e30f5844e1da6333e14fe21be07fe252dfffffcadf152681dded0382daaa1e49d86344dfd6f174aad52f0985d40e7f37d230e969d21de57ad20785f6cfef6917ce8958bbce7bb05fce785c3dccd74ee9cc4da295cb91f9bcca119da5c8ba4324c8aad897c83d06e6c783b537c561b975c47f3053c32d5628c2d49882c2147f52c057f763bfcda5e8bad8bdc6ba54aadab94ec8b2b770c560b5f1178ab5b2a4c9b5383a19b4cd5e92b2f3432dafe2f2f3afdc632cae8b2317ac74a098ac60696faa97b731a96de1b4a8a1f013a6ec240fa606ceaea42fc0f9a42974bba19abde6a16c86ab
  | 7, 4 => 0xfed42039fe7f0466fe7280eafdd5d6eafcb86c3dfc69455efc456964fc1593c9fbce600afb74ec09fb2d8363fab221f7fa45480bf9eada21f9d1b0d3f99e83bdf8da2a59f7dcab5ef682a279f5c234bef43fe256f3f0652ff3ba172bf342635bf3036102f2a773c4f22c7303f0f205e9f0c74dc6f09cea16f01f12d2f001b95bee094dc8ed7b321eecd007a7ebe34b33eb903e43
  | 8, 0 => 0xfee325e5fe93ff06f8ad5c21e37a9bc3dcd4d7f1da8dfe87c5580fd0b99b7f08b81bd132ae8b2317ab989b5c92f883ab87baa2dc85e85c6383d7014a8381e5777fb5030866c2c4d16502e0db292c55cc200bb9b715eddc020e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2080c4020000840e82421008180e2010000000400000008000000154041201000000060004840c00090818000000300000004000000080000001800021030001c206000000080001080000000020000c2000000840d2820900900412010000000480204804000308180000001000000020000000c00000010080e201
  | 6, 1 => 0x2008240200038400000000020081201070144020001840da8209008080a2010001c2000000000508429008380a201000000040000840c04091008180e201050244020602880400000009040a201000000000a048804000308001802201000000060003840c0003080000121000301c4020000000c0c0910080002100
  | 6, 2 => 0x10244020600880404209008180a201030044020e048804000000180002103000000040604880482091008281220100000002000384028242100800121030000c2060001840c000000100000002000000060001840c00000000000000200000000000484000007081800021000000000094104804000908180002100
  | 6, 3 => 0x1210000000000020288052820900800000020000c200401048040000001838122010001c206000000088207100828122010101c40206038804000000121085201
  | 7, 0 => 0x4002044040000000800000000000000000028404000000000006101001082020000000000000008000e1010000c2020000840c00070808000e10300000004003444040000001800000000000c2020000000800030808000000300082202002144040001080800121030001420200008404006888080012103
  | 7, 1 => 0x6000084000008880800000000000420600048404006088080000001001822020000000400030808000000300000004000084000062880800000020001420200008404000908180000003000000060010440c00000018000a10100000000002004040000000000121010000000000008404000108080000000
  | 7, 2 => 0x600008404000000100091101000000020000840400400808000a1010000420000000008000000000000000000242020000000c0007080800061010002420200100404006288080006101000000020004840400200808001210000000006000084040000001000000000010a20200000000000000080012100
  | 7, 3 => 0x6000000080000001800000030000420200038404000000180006101000042020000000c0020880800000000000c2020004840400030808000e10100014202000184040003081800000000000000200000004000000080000003000242020000000800030818000e1010000000400028404000908000041101
  | 7, 4 => 0xc20200000008000000100002103000000020000000400208808008510100014202000384040005080800121000000000200028404000000180041101000142020003840c0008880800c91010001c20200008404000708180000003000a220200000000000000180002101000042000001840c004888080000000
  | 7, 5 => 0xc2060000000c0007080800061000000c20600000004000708080000001000042020000000c0000001800021010000000400038404004208080012101001002020000000c00030800000e101000000060000000c0007081800021010000c2020003840c0040880800d11010000000000000000004088080012101
  | 7, 6 => 0x800000010008510100014202000000000003080800000030000c2000000000c0000001000111010001c2000003840c000000180000000001222020000000c0000000000000000002420200304404000708000006101000142020000000c0007080800511010018a20200008404000000180091101
  | 7, 7 => 0xc00000018000000300000002000184040003080000000000010820200028404000000000002101000000040001840400050808000e1000000000600000000000000080000000000242020000000c000000100002100000802020000000000000000000e1000010020200324404000308080000003
  | 7, 8 => 0x1c2000000000c00000010000000200192202000184040001081800000030000000400048404002888080000000000a220200028404000308000000000000042020001840c0048880800121010000000400028404000908080000002000242060000840c000508080000000000000000004840c000708080000000
  | 7, 9 => 0x2101000042060000000400000010000a101
  | 8, 0 => 0x40000000000000010000000200000004000000000000001000000000000000c0000000000000010000000600000004000000080000001000000060000000c0000000800000010000000200000004000000080000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 8 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 3 => checkCutEntry dom_87 roots_87 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 86 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 86 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 163 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 163 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 21 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 21 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 10 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 10 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 1), (11, 3), (35, 3), (9, 8), (11, 10), (26, 10), (25, 17), (49, 17), (26, 18), (50, 18), (82, 18), (27, 19), (51, 19), (83, 19), (25, 24), (26, 24), (35, 33), (41, 33), (49, 33), (97, 33), (35, 34), (50, 34), (41, 40), (43, 42), (58, 42), (49, 48), (50, 48), (57, 56), (58, 56), (73, 65), (97, 65), (82, 66), (75, 67), (83, 67), (99, 67), (73, 72), (75, 74), (90, 74), (82, 80), (83, 81), (89, 81), (113, 81), (89, 88), (90, 88), (97, 96), (99, 98), (114, 98), (105, 104), (107, 106), (122, 106), (113, 112), (114, 112), (121, 120), (122, 120)]
def r1sG : List Nat := [9, 11, 35, 9, 11, 26, 25, 49, 26, 50, 82, 27, 51, 83, 25, 26, 35, 41, 49, 97, 35, 50, 41, 43, 58, 49, 50, 57, 58, 73, 97, 82, 75, 83, 99, 73, 75, 90, 82, 83, 89, 113, 89, 90, 97, 99, 114, 105, 107, 122, 113, 114, 121, 122]
def r2sG : List Nat := [1, 3, 3, 8, 10, 10, 17, 17, 18, 18, 18, 19, 19, 19, 24, 24, 33, 33, 33, 33, 34, 34, 40, 42, 42, 48, 48, 56, 56, 65, 65, 66, 67, 67, 67, 72, 74, 74, 80, 81, 81, 81, 88, 88, 96, 98, 98, 104, 106, 106, 112, 112, 120, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [118109100900609]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 116
  | 7 => 152
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc05aa663
  | 5, 0 => 0xcb4954bbb1755b3f93c8eee38508a38b63379ae35fb7cac85add9dec3db5534d355183b21cb893c7
  | 6, 0 => 0x5c4f3c3c55d690ab521cd300503a3ba64ff999624cc57cfd4ac37a034a2d14034932594848c6e59e486dc6984851420944c3c28544279c9d439962c1428749f7425eb7693e622d363defacb23d79932b3ccf0bb33c04834f3bd874513a15423339cdd026399b77f339604606392392e238259aae35ba0a1d354893bd349eb34632bec77031c486e1311ac2d02df4422a2bfad4662b97d9dc2656d23f224190ab210eb7d81d42a4a21c5906dc1c055b2219819151187733511627f1631566ff9a1497345b11ccc2350c0c0be20a171a0f08c95f30084c34d606e3749904e4f99c04870c4b02f8dfb702e4440602a7ba0a020c306301bb18a20180e95e014a485e
  | 6, 1 => 0xfe1ad4a9f0c56ec5e9b6660fd7afca9acde25afbcde05c63cd8f4798c5308764c169e093b9dc0bcdb8a16075b4401bccb09efd09b0142933ab963befaa3acf3baa1b47c1a93cc1d4a7151a37a5db0c78a5579d9d9e17d82b9c3c45df98810c9e963a03e992d8630c923e7a7c922f0910907fbfef9074b5f38a2c6086822bf4438203e6af800724f37ea4a2457d616efd7c41fc3b7b53cafc7b0506af74ea75e27451a16a7049a8fe6fd8ad8e6b537dc56811c1dc629bab9d6136168260711397603460735f36683f5d46ff925c764130
  | 7, 0 => 0x4fcdd1c44fbc899c4d18717a4cccdad3486f17d847346c5b46a67193461b1f4b44af196a439962c1435caf9d4293be18425eb76941600f22408bb97f3f93e2033ed2bc743cf7e42b3ab14e07397c1ef6375293113500f0fa34f079c034ce2f28341085f532c7f466317a3987316df3dd2eb0c5532e6a0a942cc06d712ba53df42b3a88602a56ffdb2983003f27ec11af25f99cd3239ed24f224e2fc91ff75add1f5d98951f5895b51eac91451a00f796197aebee19181ea515e7169a1591b07a157f551413f04d2b13a4c8d91059f6940e3f29530e3da5240e31fe6c0cdcbfac0c79c2e70ae4364a06b4283b06a815230410101900d6ba3900c7368e0060a4f1
  | 7, 1 => 0xb0142933aad2c5a2a9b5daaca8da9b51a74e22b7a3443e13a33532b4a2b924d3a25777329f909f199d20886c9b868cc49a09efa998fdd2c6980b8431965ec548948258e59231a1658ff8e6528e89078f8c6510fe8b786f9689fdeb3988da8ed0881bbd8988071dbe87db1dd586f3e7c286e590be866c8d3d81d68e23816b3101802ffdab7e6092157e4a996a7e1df2267e007b527d25e6bd7cea3efe7c3937ae7a82c5b9760fbadb7373bd037335b90872e6ee546f0a91e26cafc9f96b99920d67035e49656df73264c2274762b237836237e4035eb59f145e6360a25bdefcb959cd143859cb9d2755d9716d529a7f2851bf836a5167cd6c513237be50a43cf6
  | 7, 2 => 0xf73944c0f3ef82caf3e5eef2ed69d689eb442134d94fd760d4c2746ed028772fcfeb68e2ccdeb539caf69941ca018d11c9a4c1e7c72c4052c61f4c9cc1dbd4e9c1c29250bf90d5a9bf1e7a2ebd6f92d9bbe62fe1bb14c5ddbad819c4b7ce58d8
  | 8, 0 => 0xe388f41bda6193ead717d1f4ce6c705eb313b80ca097e2038048d7967dacd9be60128e285f6186d8569c0c2d4b992bdd418bafcc3f074be334901c9623b408a92020335511d9147d
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a05050a0a05050a0a05050a0a0505f0f0f0f0f000f000f0f0f0c0f000f00c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c03030c0c03030c0c03030c0c0303f0f000000000f0f0f0f000000000f0ff0f0f0c0f000f000f0f0f0c0f000f003030c0c03030c0c03030c0c03030c0cf0f0f0f0f0f0f0f0f0f0c0c00000000f0f0000000000000f0f000000000000c0c0c0c0c0c00000c0c0c0c0c0c0000f0f0f0f0f0f00000000000000000000
  | 0, 2 => 0xf0f0f0f0f0f0f0ff0f0a0a000000000f0f0a0a00000000f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f000f000f000f0f0f000f000f00f0f0f0f000000000f0f0c0c000000005050a0a05050a0a05050a0a05050a0af0f00000f0f00000f0f00000f0f0000a0a0a0a050505050a0a0a0a05050505
  | 0, 3 => 0xe0e0e0e0e0e0e0e00000000000000000000000000000000f0f0f0f0f0f000000000000f0f0f0f000000000f0f0f0fe0e00000c0c00000e0e00000c0c0000505050505050505050505050505050530303030303030303030303030303030000f0f00000f0f00000f0f00000f0f0000000000000000e0e0e0e0e0e0e0e
  | 0, 4 => 0xc0c08080c0c08080c0c08080c0c0808f0f0a0a0f0f0a0a0000000000000000e0e0e0e000000000e0e0e0e000000002020a0a02020a0a02020a0a02020a0ae0e0a0a0e0e0a0a0e0e0a0a0e0e0a0af0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c3030f0f03030f0f03030f0f03030f0ff0f01010f0f01010f0f01010f0f0101
  | 0, 5 => 0xe0e00000e0e00000e0e00000e0e0000f0f0f0f00000f0f0f0f0f0f00000f0f0000f0f0000000000000f0f00000000f0f00000f0f00000f0f00000c0c0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e8080808080808080808080808080808000000000000f0f0000000000000f0ff0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c
  | 0, 6 => 0xf0f03030f0f00000f0f03030f0ff0f0f0f0c0c00000f0f0f0f0c0c0000c0c0c0c000000000c0c0c0c00000000f0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f00000f0f000000000000f0c0f0c0f000f000f0c0f0c0f000f0000000000000000000000f0f0f0f0f0f3030202030302020303020203030202
  | 0, 7 => 0xf0f0f0f0f0f0f0f0303000003030000f0f0f0f0f0f0f0f0f0f000000000000c0c0c0c0c0c0c0c0c0c08080c0c0808f0f0f0f0f0f0f0f0f0f0f000f000f00f010f010f010f010f010f010f010f01f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0aa0a00000a0a00000a0a00000a0a0000c0c0c0c0c0c08080c0c0c0c0c0c0808
  | 0, 8 => 0xf0f0f0f010101010f0f0f0f0101010100000000f0f0a0a000000000f0f0a0a0000505000005050000050500000505f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0c0c0c0c000000000030003000f000f00030003000f000ff0f00000c0c00000f0f00000c0c00003030707030307070303070703030707
  | 0, 9 => 0xf0f0f0f0f0f0f0f0505050500000000f0f0f0f0f0f0f0f01010101010101010000f0f00000c0c00000f0f00000c0cf0f03030f0f03030f0f03030f0f03033030000030300000303000003030000f0f0c0c000000000f0f0c0c00000000f0f0f0f0f0f0f0f0000000000000f0fd0d05050d0d05050d0d05050d0d0505
  | 0, 10 => 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0cf050f050f000f000f050f050f000f00a0a08080a0a08080a0a08080a0a0808b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b2020202020202020202020202020202f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0ca0a0a0a000000000a0a0a0a000000000000000050505050000000005050505
  | 0, 11 => 0xf0f00000f0f03030f0f00000f0f0303f0f03030f0f03030000000000000000e0e0a0a000000000e0e0a0a0000000000003030000030300000303000003031010505010105050101050501010505f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f05050f0f05050f0f05050f0f05055050000050500000505000005050000
  | 0, 12 => 0x4040404040404040404040404040404a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0fc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0ff0f0f0f050505050f0f0f0f050505055050505000000000505050500000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0ce0e0a0a0e0e0a0a00000000000000005050f0f05050f0f05050f0f05050f0f
  | 0, 13 => 0xf0f0f0f0f0f0f0f00000f0f00000f0f0000000030303030000000003030303f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0af0f00000f0f00000c0c00000c0c0000f0f0f0f0f0f0f0f0c0c00000c0c0000f0f0a0a0f0f00000f0f0a0a0f0f00000000000000000000505050505050505f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 0, 14 => 0xc0c0c0c000000000c0c0c0cf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000000f0f00000f0f0000c0c00000c0c00000c0c00000c0cf0f0f0f0a0a00000f0f0f0f0a0a0000f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f030303030f0f0f0f03030303
  | 0, 15 => 0xa0a0a0a0a0a0a0a0808080808080808f0f00000f0f00000a0a00000a0a00008080000080800000808000008080000f0f0f0f0f0f0f0f0f0f0f0f0f0f00003030303000000000303030300000000f0f00000a0a00000f0f00000a0a0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0ad0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef0f0f0f0f0f0c0c0f0f0f0f0f0f0c0ca0a0a0a0a0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0ff0f0f0f0f0f0f0f0a0a0a0a00000000f0f0f0f0f0f0f0f0a0a00000a0a0000f0f0f0f0f0f0f0f0505050505050505
  | 1, 1 => 0xa0a0a0a0a0a00000a0a0a0a0a0a00000000a0a00000a0a00000a0a00000a0a00000000a0a0a0a000000000a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0x13060201005070605120051106051000507060f010050e060501005070d02010050706010c005070b06020150a06090108507060504005
  | 6, 0, 0 => 0x711062701266110625051b0060711060524006072206230200607220601210060720060501006110605011d1f61e07110605016110605011d08607061c0501006071411051b006170706011a19607110618050161716110605016150a0609010060714050201006
  | 6, 0, 1 => 0x11061b1a1d00607343306050161707220602016071106051b1f6071132011a006071106051b08617071106230560711060501316071106013000606252f050100607062305190062e0605012d006072c06050100611062b252a0060a060501290060728060201006
  | 6, 0, 2 => 0x7110609010060711060140006071106011a3f6073e060501196150a06051b0060711063d01006073c14110501607113b0501006073a06391a0060711063801006110627011d00617060501191d6110609011d006070605013700636110635010060711062b2a1f6
  | 6, 0, 3 => 0x1707141105016070605014d006074c06014b006074a06020100607110605014960711064805006161106011a00647110605010061106050146006070605394500607062f011a006074106050144607110605431b607110501420060711062701006074106011a006
  | 6, 0, 4 => 0x71106545300607062f012a00607060501190860711062b2700652113205010063a0605391d006071106430201611060551500060706230539006071106051b4f607110605014e6071106271b006170706051b196071106091b006073a0627390061611060501266
  | 6, 0, 5 => 0x71411011a0060706050119266175a110605516520635011900617150a060501607110623270065a06055119006070605011944607113e06011a60759060558006070657020100606011a191d006071156051b006070602015500607110605013f607060501191f6
  | 6, 0, 6 => 0x150a06050108607620602010060711062305616073a060560006075f06050100617071106270161707110609016110625011a006220602011d0060711062305006071106011a5e61106235d05006070602015c00607061b1a19006071106055b006110623051d006
  | 6, 0, 7 => 0x641106056300617073a0605396171106051b1d6072206021b006
  | 7, 0, 0 => 0x7110605016e0076d0711060501007071106056c010070711062b05011f7071106056b01007076a11060501007071106050169007070605680119007071106051b67007071106011b1a00717073a1106050170711060566010071707110605012a75a071106011a00707066505011900707110605021b007
  | 7, 0, 1 => 0x73071106050100711060501191d007071106050158007000711060543016005a1106055100607721106050100707221106020100700150a0605010060711062b011a00771070605011900707110635011a00707591106051b00752110605011d00770071106011a007001106011a1d00607110605016f007
  | 7, 0, 2 => 0x1707110a0605017000711061b1a0060706050151190070711060501530075a110605011d00707340605011900707281106050100711067605011d007710711067605017071106230502007071106050121007071106050175007071106051b1d00707113e060501007360711060501007071106050174007
  | 7, 0, 3 => 0x70605020119007073a1106011a007071106012a1a007071106050177007073a06050139007150706050119007072206050119007520741060501007170711060501517000711062701006001707060501196110605011d77007000711060901006110605011b1d00752071106051b00707110601391a007
  | 7, 0, 4 => 0x521106053501007711106050151007071106011a7b00707117a060501007071106051b630070711060501450075a071106051b00707110676051b00770071106050100717071106050201711062b05011d007077911060501007071106780501007071106051b19007171507110605017170722110605017
  | 7, 0, 5 => 0x7110605017e007071106052701007071106011a4b00707060501191d0070711062305010070711060509010070711062b051b00707110605351b00700073a06053900611060501391d007001106051b1d006073a1106270100707110605017d0077c071106050100700071132050100607110654011a007
  | 7, 0, 6 => 0x71106650501007071106050182007520706050119007071133060501007000706011a190060016110605010060711060501810071507110605010871707110605011d707341106011a00707110a06011a007071106760201007071106050150007071106050180007070605016f1900707110605017f007
  | 7, 0, 7 => 0x71106230500617071106050119707110657050100771110605011d00707110635020100707110605801b00787071106050100764071106050100707861106050100707110605015500707110605391b00707060502013900785071106050100707110605018400707110605018300711060568011d007
  | 7, 0, 8 => 0x71071106051b0070017110605011d607110605016000707060501198900707110605015c007070605011a190070711060501880071707110605011b7073a11062b0500764071106051b0070711062b052a00707110605681b007110605011d880073a1611060501007000722060201006175a07110605017
  | 7, 0, 9 => 0x7221106051b0070017071106051b65a110605015100707621106050100707110605511b00711060502011d00707110605018a00722110605011d007
  | 8, 0, 0 => 0x170711060501607110605015100771071106050100707110605680100707110605013900700071106051b0060711062b050100707110605350100700110605011d00607110605011b0075a071106050100707110676050100707110605011900752071106050100700071106011a00607110605011d007
  | 8, 0, 1 => 0x71106050201007072211060501007
  | 9, 0, 0 => 0x711060501006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc8117ffc4a1338d3939c2c97bada3de56c6fcd9407820a0478c0fffcf5ffff6ffea48e29520bf2056de7dab7de37ffffffe0082400
  | 0, 1 => 0xab63abd5aafca7e42193f24129bffbcf4ffdf6ffd527150a9540d6fffffffef4da13e42001f241280ada39a56c6fc93fffe6c0082400
  | 0, 2 => 0x7fdf6fffff2045fff1284ffff9b7fffff93fcf393fe6dbfbffc8117ef44a12bf87df5fb873ff93f8a7c93ff815ba64cadf95a4
  | 0, 3 => 0xffffff80209000000001ff7dbe40037ee8003b5efe4ae29f24bfa0a9218254821c81497086a4e40c906c075836c007c000001ff7dbff
  | 0, 4 => 0xada3de56c6fcdbfffffe0082400ffc8117ffc4a115b71d6adf40dffffffffffffffff6ff79fb5fff656dc75ab7d037fe4fe29f24ffe0
  | 0, 5 => 0xf93f8a7c93ff83ff21d7fff129f06c011036c0013e4fe29f24bfa0fffffffffffffc12097009138160000648000006ff6af79fb5bfb6
  | 0, 6 => 0x6d475836d017fffae6dfffbfa4ad801056c44813fffffff2cffe0f93f8a7c90da03bed3d3df3db7f000000034f25fd497086a4e40c9
  | 0, 7 => 0xffffffa8319303fffffff2c3680ada3de56c6fcdbfffffffeefffbce34e4e70b25effffffffffffff501e082811e302b68f795b1bf36
  | 0, 8 => 0xffc8117ffc4a1000dfba000ed7b00000000000003ffaf7c0082400ffffffd6e4d810412c2c20c2480f92b8a7c92fe81497086a4e40c9
  | 0, 9 => 0xffffffd4a09803fffffe008240006c055036c005bedfeaff6effe9501c0028110303f62041fb51284ffffff8020906ea48e29520bf20
  | 0, 10 => 0xfdbfde7ed7ffdbbcd393de2cb7b549e5c2a55e3595b79f6adf78df525c21a9390327ffaf7dfffbfb656c8112b7c42100086080008520
  | 0, 11 => 0xf93faafc93ffa7edfeae0082400ffc8117ffc4a1009008604a000900000000000003ff79f7fff7adff93f8a7c93ff82a486095208720
  | 0, 12 => 0xa9218254821c815b79f6adf78dfafe3ffd7eefcffffa64dfff97a4a9000054800803fffffffbdfff6ffffff80209002bf87df5fb873f
  | 0, 13 => 0xffffff836c907c0050820004049ffffffffffffffe4fe29520bf20ffffffd4a2fc83fffe6dfffffe400000054820c83fffffeadf7cdf
  | 0, 14 => 0x23ce0002b4cbffffff5b9bf36000000034c007c1201500910016ffde197ffdeb13ff79f7fff7adffffffffffcda13ff70c7fff52cd
  | 0, 15 => 0x56de7d8264e05be4fe28a047cc00002080000e003fffffffffffe452480129380203e47821f247ac0fffffffffffffeb68f795b1bf36
  | 1, 0 => 0xfffffffffdfb7ffffffffffffffffffdf7fffffd95b79f6adf3084000000000325effffffeadf3484ffffffa831f303ffffff528a720
  | 1, 1 => 0x15b7864adf78c406c075836c007c0059b2000685b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007ffc000338c3819c0c0380d80de06c0fcd83f3b881f038f8fff0e07fc300e00000000003f00000e1d803ce31ffffffe0000000
  | 0, 1 => 0x24021813cfc27c003ffe00003fffb0e07fc300e3f6ff79fb0c0f6fffffffec00003c00001e0000000d800006c0fc03fffc000000000
  | 0, 2 => 0x7fffffffc00001e0f0000ffff007fffff03f8c381fc0c038ffc0007ec00003c0c477e0fc707f03f007803ff0000c78800fc738
  | 0, 3 => 0xd8edf80000000000001fffffc0003fff8003fffc0000000003f00fff1e27fc31ce3c9fc87e4fc0c90fc0ff87fc00fc0000001bf3ff7
  | 0, 4 => 0x1c0000fc1bc0fc7600000000d800006fc000000387600f00c7000e1d803cff1ff6ff79fb0fff6ffffffffff03ffc9fc81e40ffc8
  | 0, 5 => 0xe000000ff03ff03fffff003f0fc00007fc0003c0fc01e003f000d8edf86fcffdc00007000038060000ff800000fff60379fb03f36
  | 0, 6 => 0xfffff87ff03ffff0001fff3f000d800006c00003ffffffe00ffc0f03f00780000033ec3819f0c03800000007ffffffc0fc07e0fc0c1
  | 0, 7 => 0xfffffff8030303ffffffe0000000d80de0000fc1bfffffffc0c038fe71e07f0300e3c0fc77e0fffc7000e000000e3003600701b03f06
  | 0, 8 => 0xfff1207fff002000fc76000ffc70fc0e207c000e3ff03780000000ffffff86c00000c13c7e60f3fc7f000007800fc03ffff8ffffc0f9
  | 0, 9 => 0xffffffffc00003ffffffe40c0080fc0de07fc00dbc9fc87e4fffc9f03f0078030303f60001fb00000ffffff800000ffffc789ff0ff38
  | 0, 10 => 0xd8ede06c0ffdbffc381ff0c038000e1c0000e31bc9fcf7e4ff8cf000e01803c0307ff0379fff3f36000000003c000000c788000c738
  | 0, 11 => 0xf03f21f803ff27c9fc860000000000000003c000009008604f0009fff1e27fc300e3ff3877fff38c7ffffe27fc3ffe3c0c401e00c700
  | 0, 12 => 0xd80c206c01cc03f3bfe1ff38ff0fc0ff87fcfcffffc789fffc738ffc0007fc00003fffffffb0fff6000e1d80000003ffc7fffffc73f
  | 0, 13 => 0xffffff87fc00fc00fc86000c0c9ffff1dffffff1fc0fc000003f00ffffff8000fc03c0fc01e0fffc00000007fc31ce3fffffe00f38c7
  | 0, 14 => 0xde0000fcdbfffffe1b03f3600000007fc00fc3603781b00036ffce007ffce303c03877e0f38c7fffffffffc0003fffc87fffc0c9
  | 0, 15 => 0xe1d8000e01bc0fc0000038c00000000000e003fffffffffffc0f24000793c0003c03801e0038c0fffffff83fff1fffc7f9ff0ff3e
  | 1, 0 => 0xfffffffffce31ff6ff7ffbffff7ffffde7fffffd800387600f00000000000003fffffffffe00f0000ffffff8000e303ffffffff0c738
  | 1, 1 => 0x380000f38c000001d803c001c00387600038c7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 139 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 139 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 139 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 139 then wireAt i else 0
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
  | 5 => 2
  | 6 => 112
  | 7 => 207
  | 8 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xaaee1985042bcd2f
  | 6, 0 => 0x64f166936276ad3e61f8ec6c60d528e85c48d4385b9286915afbcef0569c0c2d56953333550ec93854837ddb51d42b6851ce16a251977844509980104e6eb7684e4228e04dc9b2254b32acd249d70f3f47b33d344745424b45fa7632445a6ba242a38be43de09902395711aa3816d00637743cef36b85b663626da5633d5f4b833cd6c582f2d86492dd8478927ec11af277d4a60273079912682d3f52582f71724a92399246c7075236e7841235fa415202033551f0a091f1f045aa71e07a5031db2f4f41a38e95618f08b0b138e783a13554fed12464419117394630ef2bfa80a3d740708fbd287080cbf56078f798f07095dab05cfc94c022a4b7101071bb5
  | 6, 1 => 0xff798376f21d5fb3ead2cee1e3dfa16ddbca6b41d7f17946d717d1f4d4ff43a2d42372b7d3f27742c9e81ffcc912e26bc8657d93c2d91746be4ef1dab8224cbcb75a4d25b0002b69aeb6da7cadee7611a6026006a3f0aaae9c93a0139c1292919be7da9c9a9fd9a59874c54492febd0491c411ac9123ea0b91117f2b9056e7778b786f968ad6afdb88bd8e60838ef4a87e50474d7dacd9be7ca873677aea92a0755ef71674ec84ec73abb3996f5cb5206d74d1d66c88306e6a73e16f66ad8ea6
  | 7, 0 => 0x36f5cea434901c9634829474344d270633d950b232ee4e5e31eed1502fd3f9992e5afbfc2e36356d2e0ebae82ca8ecb52aa341192a64c9092a54e8f52a4789132a140a4b29c6ee2d2956611828cacd61287b75b527c82ae4279b113026786f9f25ad09a32344337222ba1db9229b70a4227ca27620170cbb2013dd241ec8bef21ebbc7fe1dd1caa11d0f26af1c7f60d41ac3ec721937359f18216d9417f56dab16da8b0f15fc966e159fdd6e14501b7e12d358fd11d9147d11bbc5fe111c91540fe501130ec029060de7df710cc883210c95ac7f0bc379b30ba3c4df08d58d9a04f9368d04c3c98103b933c803691b930353fb780336bb820279124f012ff42d
  | 7, 1 => 0x83f576d983cfc13f83467d8581a7a2db7f0203f57c2515ef7ae7160d79d1f5dc79b4b5e678344e50731577ef7257cebc72274a8c6ffe11716fc3b5cc6ec29a046e51e6666e4d56cf6e28f4d16d9c4f7f6d8a14846bf57e186b7485da62ce2b1d622a531f6158986e613e6ec060d528e85ebc9a965bdbba5e59d3f484590d583a56dbda3655286a1d5124d7dc4fc678734ed43b7f4eabdec14dc77db04db83a234d42148a4b992bdd4b27b88f4819b5bd4724aab546b577e6458555534560332d44e8fe0744beabab4463b849441ff440441ecddf42cae53d41224f00407147b03efebc5d3c999f173a7deab839bd825d3977a1dc38e0a06837abcd0537390c44
  | 7, 2 => 0xdc403fe3db34632dd5b35875d24a3846d230a453cfae31d9cdefc06fcd99213dcd123401cce7e4cbc9ca08ccc81a3cacc6f338c1c6278140c4df7e10c498b4f3c43353a3c3f8c224c19369e0c14e80b3c0d024f1bdd29142bb7154c2b8be47cbb82792ccb71ac66cb6e696feb6970836b3997487b1d349e6af7c3136af77e86baed2aaaaae84dfb4a651f3fda63bc41aa6016670a56c0001a4ffe906a2b93b3ba2ade1ffa1fb9208a09204afa08fa2eb9d8aec769be5b8609b4a9be69afe86209a264580981a8fbf9691d78894f7694f942378e4938d211390f10a0f9060c6da9015f7a18f89111b8f7fbbff8e83a03d8d0ffddc8be7a2658662fb7785dcdae6
  | 7, 3 => 0xfba95028f5f9d2caf4fa8aadf4168e98f2e8d555f1c3bcc2f184d398effd3c46ecb0e873eac77145eac16df2e89c5c91e5529a9be136a523dca73905
  | 8, 0 => 0xb03a832bacf257f67d4e94aa6f0ff18f60d528e84e9cd50441e4e9c0344d270631d42deb2a4cf9df2748436a1a1e1dce17019fdc0d8d18330d6fd83d05e26ce301e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x544c4200d850484300
  | 6, 0 => 0x10000002102000000e102000000000100250412000050484200000000000000350812000015081200000480a20000510c9200000000e10200048062000000000001002504120000008062000000000001001044020000204122000010402200000000e102000280e20000000000020002881200002148420000544c42000000000001000480a20000300c12000000000001000480220000320c9200
  | 6, 1 => 0x2102000000000100204062000000000000000000000200204802000000000001000080e200000080e2000000000002000080e20000150812000000000001000480a20000510c92000050484200000000000200000000010000806200000000000200000000010000000001000000e102003504120000000c41010000012102000080a20000000000010000000001000000000000544c42000000000001
  | 6, 2 => 0x12102000480e2000000000002000480e200000280e200000280e2000000006102000001210200214842000002806200002040e200001508120000510c92000050484200000480e200000000000100000000010035041200002048020000000000010000000002000080e200000000000000000c410000300c120000544c4200005408120000320c92000002806200003508120000000000020000000002
  | 6, 3 => 0x5048420000000000010000000001002148420000028062000000000000000480a200000480220000000000020000002102002048020000214842000000002102000080e20000504842000004802200
  | 7, 0 => 0x210200000c0100000000e100000000a1000000011100000000e102000009110000000c810000000000020000000001000000a10000000000020000012100000000e10000000000010000000002000000e10000000000020000006100000000e100000000000200000000010000000000000000a10000000c910000000c5100000000a1000000085100000000e100000000e10000000d11000000006100
  | 7, 1 => 0x2100000000a100000000000000000121000000002100000008410000000c5100000001210200000061000000000000000000000100000021000000000000000000210000000c91000000002100000001210200000851000000000002000004810000000021000000000002000000e100000000000100000000000000000002000000210000000c110000000000020000051100000000e1000000000002
  | 7, 2 => 0x801000000000001000000210200000c110000000000010000002100000000000100000000010000051100000000210000000000020000000002000000210000000000010000012100000000000100000c41000000000002000000e1000000002100000000a100000000a100000004110000000c4100000000000200000061020000000002000000e100000000000100000c0100000000e1000000051100
  | 7, 3 => 0xa1000000012100000000a1000000011100000000210000000121000000000000000000a100000000a100000000000000000121020000000002000000a100000000a1000000000001000001210000000000020000041100000000e10200000c410000000000020000000002000000210000000c110000000021000000080100000000e10000000000000000002100000000610000000021000000000001
  | 7, 4 => 0x111000000000002000000e102000000a100000000e100000000000000000d1100000001210200000000000000000002000000e1020000012100000001210000000000020000012100000000210000000021020000000000000000a100000000000100000d1100000000a10000000c110000000121000000000001000000e1020000000002000008010000000411000000002100000000a1000000000001
  | 7, 5 => 0x10000000001000008110000000811000000000000000008010000000000020000000002000000210000000000020000002102000000000000000c010000000000010000012100000008410000000000010000000002000000000200000d11000000000000000000000200000851000000000002000001210000000000020000000000000000e1000000012102000000000200000c01000000041100
  | 7, 6 => 0xe1000000000001000000e1000000084100000000e10000000841000000000002000001110000000000000000002102000000e10000000851000000012100000000000100000c0100
  | 8, 0 => 0x2000000000200000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 8 s ws hint
  | 1 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_144 : ∀ i, 144 ≤ i → i < 152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 144 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 152 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (35, 3), (6, 4), (7, 5), (13, 5), (21, 5), (69, 5), (9, 8), (11, 10), (14, 10), (26, 10), (13, 12), (14, 12), (21, 17), (25, 17), (49, 17), (22, 18), (26, 18), (50, 18), (82, 18), (23, 19), (27, 19), (51, 19), (83, 19), (21, 20), (22, 20), (25, 24), (26, 24), (29, 28), (30, 28), (35, 33), (41, 33), (49, 33), (97, 33), (35, 34), (38, 34), (50, 34), (38, 36), (39, 37), (45, 37), (53, 37), (101, 37), (41, 40), (43, 42), (46, 42), (58, 42), (45, 44), (46, 44), (49, 48), (50, 48), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (69, 65), (73, 65), (97, 65), (70, 66), (82, 66), (71, 67), (75, 67), (83, 67), (99, 67), (69, 68), (70, 68), (73, 72), (75, 74), (78, 74), (90, 74), (77, 76), (78, 76), (82, 80), (83, 81), (85, 81), (89, 81), (113, 81), (85, 84), (86, 84), (89, 88), (90, 88), (93, 92), (94, 92), (97, 96), (99, 98), (102, 98), (114, 98), (101, 100), (102, 100), (105, 104), (107, 106), (110, 106), (122, 106), (109, 108), (110, 108), (113, 112), (114, 112), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [9, 6, 7, 11, 35, 6, 7, 13, 21, 69, 9, 11, 14, 26, 13, 14, 21, 25, 49, 22, 26, 50, 82, 23, 27, 51, 83, 21, 22, 25, 26, 29, 30, 35, 41, 49, 97, 35, 38, 50, 38, 39, 45, 53, 101, 41, 43, 46, 58, 45, 46, 49, 50, 53, 54, 57, 58, 61, 62, 69, 73, 97, 70, 82, 71, 75, 83, 99, 69, 70, 73, 75, 78, 90, 77, 78, 82, 83, 85, 89, 113, 85, 86, 89, 90, 93, 94, 97, 99, 102, 114, 101, 102, 105, 107, 110, 122, 109, 110, 113, 114, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 5, 5, 5, 5, 8, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 24, 24, 28, 28, 33, 33, 33, 33, 34, 34, 34, 36, 37, 37, 37, 37, 40, 42, 42, 42, 44, 44, 48, 48, 52, 52, 56, 56, 60, 60, 65, 65, 65, 66, 66, 67, 67, 67, 67, 68, 68, 72, 74, 74, 74, 76, 76, 80, 81, 81, 81, 81, 84, 84, 88, 88, 92, 92, 96, 98, 98, 98, 100, 100, 104, 106, 106, 106, 108, 108, 112, 112, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [137977921601793]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 26
  | 7 => 274
  | 8 => 595
  | 9 => 194
  | 10 => 16
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe1f78200d9868345c5047764c001035dbe74452dbbafdbf3ba231dc3b5cbb40ba7c1d0d69ce84a788ec6662c8ab3b0c96e2d37f86ca079c8690027d968307bec5f3e74864e8bb1714b0539f0295d88a327d0ca731c50a6cc0878899006ca4450063ade48053d8620
  | 7, 0 => 0x37928db23507ba6234f598c933c602393396fc163361fe2b32fb4bed32a63d72314ffcd02ec1c28f2e93880f2e5516082df7d7e62d4e40432b99cd4b2a71a1ba2a4260a529d849dd29a6b07c2888ef37249f76b3241b54bb225dbf481fd3723d1ed2d7ff1dfd53481dc4c6a11c3d297c1bc282a61ad9df581a670aeb1a3e4f201a33a4eb1973f6e0196ea3331945e9e71941ce5d18a6e6bb18a3f34a17804052171083451654558815b8a55f13a9910b12480d9b0f8d848d0f1340b40e45fce50e43f38a0d8682840d055a430bd0f58f0b7acf2a0b3dc3270b1fea110adf1f0109a01381085206a0070d34ae061cefd0060a6a3f05559f2f03b485e9037cb635
  | 7, 1 => 0x791c714679174734789afcba782af16e775c4dc676fbf36875cf8f96755cc90274c118d974a18ced7457317e7406d3c96fd6f4c36f66ef856f0ae9546dfb3b436cba76b56c1978956bc43f606bae83406b47c24568e44eaa68570e0f675460e966b9b47866b5bfa46493274061bdb3d061a2edf5617fd04f5fcdec995f028a9b5e3e52885e1585b45e0258825ce3720d5b73dee65afcc27259d7376859b9dfc65992751b56a4ae315584594453e3412351fc9c0850a51c234e9993f24ba1a81c48bd317e478ebddc45cb95c544267025415dfb494148c60940c821be3d520aad3c76fa543be6d3843b8e89143a3f19e939d0df493916831737af2b7d37a9b179
  | 7, 2 => 0xb59ffc8ab4fe2d62b4369edab17d2815b0121dedafad8f9dacb9cc33ab8963cdab664080ab2b99b1aa24a704a9214d89a88e0afca8787996a81f398aa81b234aa61505fba4e76e44a165e51ea11735269fbd3fd99ef6249b9eac1d159ddc71289b6f09d99b5962e798c5096b98a4963797f00d5597545d2c9607078295857374951419b494d644cd936a129992d4e762926ae90f920ae497907fdc898e1d7c868dfbfbf989eda83a89e07b7c89ad98f988d25f6d88c4726b879162b1853b39be84bf752d849931f58437a6ad825df83d80b12f2c7f417a2f7ed2a0cb7e5ff2097e4b42da7df8d90f7d6d98b07d611ae37d0616517c3940717b6f4f397a1f8f99
  | 7, 3 => 0xf1910b3eeefa7fd6eef45659ed42d53eed3fe3d4ed0fd2beec782555ebb0af37e928460ce7dad2e7e7593ed9e6ca1df6e53dddfee389ab7de2ec916ce2897b36e2182595e0d2720dde93e37bddf874bddcbfbcaadc240c81daf03affd970eb3ad88a1a38d7e42d0ad6cd2523d573f378d4d98021d4a4478bd450ecc0d3d213e4d394ad46d2bb6295d27c3e24d240d3f0d0658df2ce445a0bce0d0bd6cdb093dacd8ece13cd43031bca0ab7ddca0578e5c8270004c6b3ae33c67161e9c5b4517bc436d9a3c1d5c5a6c001035dbf8eaf8ebe8e421abe74452dbded43fabcf54d16bb7bfa2bbaff7d10b969f7c2b8e31349b89c0975b779058fb62f410fb60c4971
  | 7, 4 => 0xffc9d8b8fed3f6a6fdb588ebfd76d1cefd5d2f32fd58eadefcc8c59dfcbd3ab5fbc782aefa61d661f90c07c8f8f65eadf8aa8552f610aef7f5ccc0c6f49f290ff287999bf210dc9e
  | 8, 0 => 0x1c61bdca1c431f2e1bb05dac1b433bd01b1cc1b31b0732201b0628461ae68ee11a572e131a07b38819d040e3192b786d190d521b17f3e6eb1766dc41172c750b16cd170f167d20131560919c1519ca3a1456dbd1143fd8ea13e6c69513d1be3e13a9910b1313e1d1128be49411811c6e10b0efe10ffce9f90febe2800fc9ec960f5d9a230dcb36fc0cbb5c920be4c4570b4507a70b25606c0a95dfb00a2567f909cc29ea097a0f9209295a3208f35af208cb3f310860bcea085dbe6507da0a600773eec6074f616d060a6a3f053350d305069cbd04f91e3203f6a3ba03b9da9702c61e3b02bd309902aad2c501e6f68c0177f73800aa0da1008cde57008b95ba
  | 8, 1 => 0x3a2200df38f70e9238095fd837be32383700099536d8f68d36c4d66235f0d1e835eed4d435b7822734f6c0e434c8e31934c5555e347febe234764c1932a63d723255dcdc31bcd553313cab033136e0b930e688fc3049c22330458e9430032c5c2fdce9242f89bf642f2da1442f224df42e93880f2e7ed7252df7d7e62dc4ee1f2d999d292d85324f2d1978e82cde318d2cb8ac4c2c24d2f32bb7946e2ae32cbc2aa91abd29a39c6f2874ea402744e97d26bef7aa26700b1825f25c90249f76b32496b8772342d547231eda0d22bbb9b72283ed732221f48521f48cba204396281f7a521c1f49472f1ee80eb81da9d8221d99665d1d923ce61d5dd9a51cc62f61
  | 8, 2 => 0x598f6dac598e73f05980549158d6503158ab15bd5650cbc354f034c754a61a48549477ef545d2c5c541bb4f3527dd906517947b550a4d410502c8cf04f2625294edb637b4e8cd4214dffff484cb64edd4cafc42b4c3f6f5e4bc3accc4ba1a81c4afbee4d4a6f63944a631ff74a573f2549a7f6d74999d4f8483e85a14801128d47acdf5f478ebddc4767bfc3464c7f7946377319462fd39845fbf682459c045b4567259e448018be43bde43342d4be204269314d4229d583420d7475414475e741063c8740d45cfb40cdead140c821be3ff6d58c3fdb8a163eea2bed3daaba523cf1b6e73cdcc8b43cdcbdd63c993ef13c28b7ee3bdd71503a827eba3a7f129e
  | 8, 3 => 0x76c95acb768eedec75e98c8373f5bfea73cdc4377395b9e2724fe03871885ba170abe6b37069e7a86ff5963e6f7da3876f0101fa6ed9bfd46e35892f6c22a3816c07580b6bb367336b47c2456ab5e9a06a8fa6686a48d35c69dba08069af3f156960588668e44eaa680bba6067d2091867cc18b667743b4b6687a20f661fac0865500b86653ef83064e7d4c564a0b8c863efaefb63e67dd563716d64632bd78a60fea5b9608702c26068aaac60374b6a5fec71085f7b6caa5ec672d85e4e3e255ddd01705d62aeae5d1256f15cea23715c2efa515c18c6095bce9ffe5b73dee65aca1dae5a8e90f65a7927765a60cb7b5a33e2d95a3040f15a25d20559977ff8
  | 8, 4 => 0x907fa1d28f884d1f8f7e85b78edc28b08e40b9f28e1a1b718dcd51048cfe0ea98cd8df008c9813f08c9478a18c564a1f8c32a5758c16aaec8b4d15cf8a62a3618a5c8ea9899449b18982f6e288c6299d882a797487c49d4d873269d784d6e3b2847db8f5845ab41b83dbebf48323c8358291441881ed97cd81e9bf0281d2b06381c8f63881ac6d2b8160c34e80ee9b8480d8ef137ffd495f7f9d99937f94a3ef7ebe636a7e81ba8c7e762fa47e57bca27e36f3d87e05144c7d7ca8ea7d6d98b07d5665b27cd133b37bf9df4d7b9466df7b47cd617adb71a37a92bdda7a7fb75d7a770b2f7a637a417a24d77c79fb3ec578eb645b786b3d5377d70f007727bc42
  | 8, 5 => 0xaa838a97aa62c1cdaa5e92f1aa26b892a9a876dfa970681da96a9a04a89b9d09a80fd121a658f42ca5d449aaa5cf8595a5b70c88a58229eaa4e76e44a43c5040a2f2debfa2ed3508a2325e03a1e20646a1ce44a1a19eebf39f48d6cb9f361d509ef5815a9e5003e69e448eec9e133ac39cc06a8a9c93b0129c61b4e09bd5d3a59bc409369b777ade9b058dc99afac34c9a29e32299d79e08996bdb5599518fc398039efd97a9dec797719a4e976b88629762411b973bfde396e56d5996e1b79596dd808d9687f7fb96693d5f94d9344394d04b1294749b479437d38993f3f95593153cc492c520d592249d0d917bd97b9172701091142daa9113a2ba90dec01c
  | 8, 6 => 0xc4473fe7c3c9d814c3ad7ab5c35c2706c355a7e4c316f038c2a83f56c2a05210c1e5e734c140b9adc07bc497c063a17ec021a273bfd64723bf26f465bf0aff9cbed3be05be8e421abe51b591be291e94bdefe67abd8b1797bd65b4a8bd500127bc17c2a2bbf80ed8bbf76b97bbe2b443bb3423ebba476133ba012470b89a4bd5b8656937b71f8f8db6472423b5f32417b57b9608b5633bb9b4b8799bb4b440dcb3c8fd71b364ae97b308f1bfb2f65a3eb22719ccb1e60f32b18399dab126773bb0f252d6b0d70760b09a3e3db0213bdcb0121dedafb0ccd5af476e04aea1f090adfe7e58acfb35ddac6b1cfbac3496e0ac040c56ab5fa56bab0ca72dab04141d
  | 8, 7 => 0xddd570f5dd524530dd20e134dc798e1cdc0e04eadbfac11cdbea6040dbb20a2bdbb166eadbafc901db902c57da208f12d9ebac74d90d3587d90737aad8bd2f75d86fb895d7f6800cd7e912e9d6824714d650db8ed59c3612d4805fa8d47274eed3803890d3298b43d2e009c7d16427f6d1154594d0b0220ed0922ecfd076e9f4d06fc820d052707ed03f562fd02f383ece41d324ce0d0bd6cdeeaea3cdb05923cd63eae6cd0e207dccaf3d08cc7fd607cbcf7944cb4f7755cb214f4fcb04db74cafe0855caf6ab5aca7bd1dbca4ff8bdca3f08b8ca0578e5c9a73648c9a69307c9870170c95ffb71c92a6370c8ec387fc8cbf27dc8b755e1c78d45fac69c610c
  | 8, 8 => 0xf8db0afdf85357d4f84ee267f7c60993f6f30c18f67a0dc8f5d6baebf5cd8d70f5b2cf65f5ad5f46f5874060f557be44f5563165f4062968f2d084f8f27f9943f1910b3ef18cbb1cf11ca230f02bd93ef027118ff023cf4befafd7ecef64aa41ef327122eef41ba2eeb4512bed67782fecf0ac6eece18426ec72e51eebdb364beac12a38ea86bbddea852d71ea54ec89e9f2ae90e99bd44ce934c3a7e8ffde05e892f6a6e84e357ae7dad2e7e7213bc2e6f3b8aee5e71d67e553224fe491372ce3eadce8e3aa4360e37560c2e34b5d82e312ded7e2f37b9ee2ccf78fe27cdba0e2051a88e150c7e6e0d8d72ce019f9addf7629b7df68df9edf364082ddec0a62
  | 8, 9 => 0xff6e6a5eff6887a0ff1a0fd2fd5d2f32fbbbc721fb4a27aafb443382fb19fa20fa966bf9fa61d661fa20538dfa1a7c98f9de735df9bc58edf9aab6eaf9941f11f95d091ff95ac3e0f92254cf
  | 9, 0 => 0x3bba9d363aaac2cc3a74c38c38001912366502913553e8c1351f28e734ea4649321af59831a908832e4d59812d85324f2d32151f2cdfb4db2cc59c1c2b6555b52b3df0042adb030f2a4383fa281f54352812935527b71d7427700177273b1ed925f5452f240101dd238643e12337f35b224ab55921a537e51d8ec8941cf51ab41c4f9d401c1abaa21b7a5e6c1afe2ed51ad4e0f818c9b76413b9b29913741cbf133f3a2111f56dd811ccda2b10cf47f70fc3b1df0f0eb80d0dcb36fc0d3268a60d25b9880c773f860c425ce80a6e173a0a39349c09e36e6308f35af2074f616d069910f80642e700053879fc04dcbd24044a390702c61e3b02aad2c50085bda4
  | 9, 1 => 0x869920c38476258884666be0826bd28480f8674380bf2f297eb1fcf27e0c7f7e7df89e587cb2bb1c7b6994847b34b1e67a4dbe1a79eed83c7530fefd748f851c73f5bfea73a171a772f0848b725b97fd70c409cc707704156e99fac66e3421c46dd35ccc6c3fb0cc6c2af978691b86d664ac708d639c5e3261c4ca09611f4c9560e283725f8fb3395e46c38d5e11e0ef5cf92bd15a3189ca59bbd976598c0c5657071c3855ca6f1f51b288474f3dc68f4f1cdfd54c7f976f4999d4f847aa86504729fcca46f51a2c45af408244bce07c44a1f91243fc7b9e431866bf4127055141063c8740c7e707404bf1993e25d6b23d48c3e73d4653de3ca7db383c5a8742
  | 9, 2 => 0xfb443382fb1649adfa747cacf9cf5244f929d4d0f886cad6f7604eb5f55ceb7ef4062968f3b5d1abf2d2750bf2721ab8f22cf797f11ca230f0c94cbff023cf4be9764001e93f53c7e7484ecae5a8a3eae04b7191dd2676c2dbd788e8d5958f92d3803890d2cc32a8d259793ed173f76bd051e180cbf8a2e1c71efc48c35c2706c23db30dc1c961a3c1947f05c04ea55bc003a5cbb9c254c7b8a6039ab29f7debb1c03c6dafb0ccd5ac040c56ab623f55aa2ddf2fa9cd6521a8e6df08a8249728a77f19b49ea399339c9f83d0998d22fa98f5a3e59821e4cf97a6bbfa96dc0b25942acd9e92bccc0d90bdf7528f7e85b78c564a1f8bf9ac1f892ce3b586ca8c49
  | 9, 3 => 0xff05d0b9fd4d5bce
  | 10, 0 => 0xf4ea3e47ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b398956eb2f317faaa179779a31aba40a11191f4586cdc5d2efa4227120d0f3e0a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa5555aaaa5555aaaa5555aaaa5555ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f066666666666666666666666666666666eeeeeeeeeeeeeeee0000000000000000
  | 0, 1 => 0xffffffffffffffffffffaaaaffffaaaa0000000000000000ffffffffff11ff11ffffffffff11ff11ffffffffffffffffff11ff11ff11ff11aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa99999999999999999999999999999999ff00ff55ff00ff55ff00ff55ff00ff55cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xffffffffffffffff1111111111111111ffffffff11111111ffffffff111111110000ffff0000ffff0000ffff0000ffffffffffffffffffff0000555500005555ffffffffff00ff55ffffffffff00ff55ffffffffffffffffff00ff55ff00ff5533333333333333333333333333333333ffffffff00005555ffffffff00005555
  | 0, 3 => 0xeeeeaaaaeeeeaaaacccc3333cccc33330000000000000000ff11ff11ff11ff11ff11ff11ff11ff11eeee0000eeee0000eeee0000eeee0000cccc3333cccc3333cccc3333cccc333355555555555555555555555555555555ffff1111ffff1111ffff1111ffff1111f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1
  | 0, 4 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffffffff11115555ffffffff11115555ffff3333ffff3333ffff3333ffff333333333333333333333333000033330000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 0, 5 => 0x3333000033330000333300003333bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffffffffffffffff33333333333333330000eeee0000eeee0000eeee0000eeeeffff0000ffff0000ffff1111ffff1111111111111111111111111111111111110000000000000000ffffaaaaffffaaaa
  | 0, 6 => 0x11115555111155551111555511115555eeeeaaaaeeeeaaaa0000000000000000cccceeeecccceeeecccceeeecccceeee0000cccc0000cccc0000cccc0000ccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee0000aaaa0000aaaa0000aaaa0000aaaacccc8888cccc8888cccc8888cccc8888ffffffff00001111ffffffff00001111
  | 0, 7 => 0xeeeeeeeeeeeeeeeeffffffffffffffff00001111000011117777777777777777777777777777777700005555000055550000555500005555ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000dddd5555dddd5555dddd5555dddd5555ff00ff00ff00ff00ff11ff11ff11ff11
  | 0, 8 => 0xffffeeeeffffeeee000000000000000033330000333300003333000033330000ffff5555ffff5555ffff5555ffff5555ffff3333ffff33330000000000000000ffffffffffffffff33330000333300000000000000000000ffff3333ffff3333ffff8888ffff8888ffff8888ffff888888880000888800008888000088880000
  | 0, 9 => 0xccccffffccccfffff0f0f1f1f0f0f1f1f0f0f1f1f0f0f1f1ffffffffffffffff0000444400004444ffffffffffffffff0000cccc0000ccccffffffff00000000ffffffff11111111f0f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1ffffeeeeffffeeeeffffeeeeffffeeee33337777333377773333777733337777
  | 0, 10 => 0xff11ff55ff11ff55ff11ff55ff11ff55cccc0000cccc0000cccc0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888ffffffff00000000ffffffff00005555ffff0000ffff0000eeee0000eeee0000ff00ff00ff00ff00ff00ff55ff00ff55ffff2222ffff222200000000000000001111ffff1111ffff1111ffff1111ffff
  | 0, 11 => 0xfffffffff1f1f1f1fffffffff1f1f1f1ff00ff44ff00ff44ff00ff44ff00ff44ffffffffffffffff0000888800008888dddd0000dddd0000dddd0000dddd0000ffffbbbbffffbbbb0000000000000000ffffffffffffffff1111555511115555ffffffff00000000ffffffff0000333355550000555500005555000055550000
  | 0, 12 => 0xff00ff11ff00ff11ff00ff11ff00ff11ffffffff00004444ffffffff000044440000ffff0000ffff0000eeee0000eeeef0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3ffffffffffffffffffff0000ffff0000ffff0000ffff00003333000033330000ffffccccffffccccffffccccffffcccccccc4444cccc4444cccc4444cccc4444
  | 0, 13 => 0xcccccccccccccccc8888888888888888cccccccccccccccc4444444444444444ffffffffffffffffcccc8888cccc8888ffffffffffffffffccccccccccccccccffff0000ffff0000aaaa0000aaaa0000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffaaaaaaaaaaaaaaaa0000000000000000ffffeeeeffffeeee
  | 0, 14 => 0xffff7777ffff7777ffff7777ffff7777aaaaaaaaaaaaaaaa8888888888888888bbbb0000bbbb0000bbbb0000bbbb000000000000000000004444444444444444ffffffffffffffffeeeeaaaaeeeeaaaa555577775555777755557777555577770000000000000000333333333333333300007777000077770000777700007777
  | 0, 15 => 0x8888000088880000888800008888ffffddddffffddddffffddddffffdddd55555555555555554444444444444444ffffaaaaffffaaaaffff8888ffff8888ffffbbbbffffbbbbffffbbbbffffbbbb55554444555544445555444455554444ffffffffffffffff4444444444444444ffffffffffffffffffff8888ffff8888
  | 1, 0 => 0x555555555555555500000000000000007777777777777777ffffffffffffffff555555555555555500000000000000000000cccc0000cccc00000000000000002222222222222222bbbbaaaabbbbaaaabbbbaaaabbbbaaaa33333333333333332222222222222222ffff4444ffff4444ffff4444ffff4444
  | 1, 1 => 0xffffffffffffffffffffaaaaffffaaaaffff2222ffff2222ffff2222ffff2222ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffccccffffccccaaaa2222aaaa2222aaaa2222aaaa2222cccccccccccccccccccc8888cccc8888ffffffffffffffffbbbbbbbbbbbbbbbb00000000000000000000aaaa0000aaaa
  | 1, 2 => 0xffffffffffffffffeeeecccceeeeccccffffccccffffccccffff8888ffff8888ffff0000ffff0000cccc0000cccc0000ffffffffffffffffffffeeeeffffeeeeffffffffffffffff0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeeccccffffccccffffccccaaaa8888aaaa88880000ffff0000ffff0000aaaa0000aaaa
  | 1, 3 => 0xeeeeeeeeeeeeeeeeeeeecccceeeecccc0000444400004444000044440000444400000000000000000000333300003333ffffffffffffffff7777777777777777ffffffffffffffff888888888888888800002222000022220000222200002222ffffffffffffffff222222222222222200000000000000000000ffff0000ffff
  | 1, 4 => 0xaaaaaaaaaaaaaaaa2222222222222222ffffffffffffffffaaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaa0000aaaa00000000ffff0000ffff0000cccc0000ccccffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcccccccccccccccccccc0000cccc0000ffff0000ffff0000ffff3333ffff3333
  | 1, 5 => 0x111111111111111155555555555555557777777777777777ffffffffffffffff555500005555000033333333333333337777777777777777ffffffffffffffffffff3333ffff333333332222333322223333222233332222ffff0000ffff00005555000055550000ffffffffffffffffdddddddddddddddd
  | 1, 6 => 0xccccddddccccddddccccddddccccddddeeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffffffffffffff0000333300003333aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffffffffffffffcccc0000cccc0000ffffffffffffffffffff5555ffff5555bbbb3333bbbb3333bbbb3333bbbb3333
  | 1, 7 => 0x555500005555000011110000111100001111000011111111333311113333111133331111333355555555555555555555000055550000ddddccccddddccccddddccccddddccccffff0000ffff0000ffff5555ffff5555ccccccccccccccccdddddddddddddddd
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x50403020a176160403020a0660503020a15066050302011506605030208071460f0503020807613041202080b6050302071106610030208070660f050403020a60f0504030201605030208070e60d040c02080b6050403020a00605090208070660504030201006
  | 6, 0, 1 => 0xf0503021b0b60503021b0b1e605041d020a066050403020a06605040302010660503021c0a0660503021c010660503021b1a066051903020a066050403180a066
  | 7, 0, 0 => 0xf050302080b2b7050403022601067052a0302080b067050403020a2906716040318080b06705040302081a14705040302272617705040318262906705280302080b1570f0503021a111571604030227260670f0503021c081a705040302252406723040302080b067052203020b2106705040302201f087
  | 7, 0, 1 => 0x5040302270a067050902080b150670f10040302080b730040302080b0670504031827260670504030227010670f0503021c0b1170503021b0b2f067051d02080b1506716190302080b067051903022629067050403022e2d067050403020b2c21705040318080b177050403020a26067050403021a110e7
  | 7, 0, 2 => 0x1603021c080b0670f053b03023a1170503021c262906705190318080b06705040302390806705190302272606705043802080b067050403020837367050302350b34067050302083332067050403020b1114705040302252e0672304030220080670504030227310e705190302080b17710040302080b147
  | 7, 0, 3 => 0x50403021a1100705040302081a43705420403020b11705410302274006716041d02080b0670f050403022011705041d02262906705040302080b177050302272615007050403023f081a716040302080b0670503021c080b17705040302262906705040302080b3e7050302273d1506705030208073c067
  | 7, 0, 4 => 0x504034a080b067050403020b1143705041d18080b06705040302273100705041d022726067050403023f0b11705040318080b067054903021c260670503181c080b067050902083a3c067050403022748067050403022726477052203020b464470545030208370670503020b111544705041d02080b177
  | 7, 0, 5 => 0x100302080b15067050403024f0b1170504034e080b06705040302080b4d70528040302080b70504030211370670504030227260e705030227313a067050302081a154c7050902081a150674b040302080b0670f0503022726157050302083a3c0e705191d02080b067050403023d0106705190302080b067
  | 7, 0, 6 => 0x50302081a150e70503020b11154c716040302081a06705030227532606705040902080b06705041d02080b067053b280302083a70d041d02080b0670f0504030227317053b03020807067051d021c080b06705045202080b067050403020b11517050302081a50067053b03021c1106705490302313a067
  | 7, 0, 7 => 0x50302271c3d067050302275655067000503021b0b066053b0902083a067050403020b0a06705040302081a447050403020b0106716040302080b0070504030226290070f05040302083770504030239110670503020b115006705040302081a1770f0504030225247050403023d2906754040302080b067
  | 7, 0, 8 => 0x50403021a1143705220302080b4370503023a113c067050403020b11177100302083a3c0670503020b11150e7050302271c26007054903025655067160403020b1106705040318081a06705040302273d06705030227262b0670f050403022e2d7050302080b15147054503025811067050457020837067
  | 7, 0, 9 => 0xf054503020858705040c1d02080b705420302080b157054503025c0806705190302080b007050302081b0b067050403180b11067050403020b115b70f050403023908705040302085a377050302561a2f06759040302080b06705190302081a06705040902080b0e705040318080b0070504120902080b7
  | 7, 0, 10 => 0x5041d02081a067050302080b2b0670f050302271c267052203021a460670503023f080b15705040302081a477050302083a143c70f050302083a3c7100302081a15067051903020b110670541030227560670528040302081a70f16040302080b70f0504030226297050302081a15007050302080b155d7
  | 7, 0, 11 => 0x5040302081a3670f05190302080b7050302252415067050403020b1147710040302080b06705041d02080b00723040302083706705030227311506705040302081a4c705280403020b1170f05040318080b75f040318080b0670503020b111500705040902081a06705450302200806705045e02080b067
  | 7, 0, 12 => 0x5040302273d0070503022e2d1506700050403020a066050403021a1117705040302081a0e7000504030201066050403020b114c7103b0302083a067160403021a11067050409020b11067050302081a15147054503021c0806705041d020b1106710040902080b067050302080b070670f050302560b2f7
  | 7, 0, 13 => 0x56303020b1162705045702080b06713040902080b0670f05041d02080b705030253081a0670f05610302561a705040302080b147050403181a1106710040302080b0e70f052203020b46705040302273f267050403022011067050403020b11367050403021a11447050403022560067050302201c11067
  | 7, 0, 14 => 0x50302081a2b067050302080b17157050403022011367053b03023a110e7160302080b15067050302262915067053b0302083a14705040302080a067051903021a11067050403020801067050302080b6506705040902080b14705040364080b0670f05040902080b7052203020b114370503021c083c067
  | 7, 0, 15 => 0x50403023f080b7050403023129067050318080b1506710040302081a0670503023f1c080b7050403021f080b70503021c1a11067050302080b2b00705045702200806705040302081a00705040302080b5d70f05040302273d70542040302080b70503021c081a007050302530b1106705040302080b5a7
  | 7, 1, 0 => 0x568040302080b705040302242d06705040302273106716040302080b17705030227265006705040302261729705046702080b067050403020b11007050302271c310670504030220085a71604030226290670503021c0b1100705041d021a110670503020b112b067056103021b0b06766040302080b067
  | 7, 1, 1 => 0x100403020b11067000503020807066
  | 8, 0, 0 => 0x5040302276c2606805040302082e0b068000504030225240670503022e0b1115068050403020b6b11068050403020b5811068050302270826150680504030227083206805040302080b2f068050403026a2726068050403020b26110680503025308690b06805450403021a110680503020b11152f0680549040302081a068050302271c080b008
  | 8, 0, 1 => 0x541030208560b06805040302270b1106805040302270b6f06805040302080b7206800050403020837067050302080b7115068050403020b11430680549040302080b00805040302080b70068050302271c0b1106805040302086f1a068053b040302081a06805040302080b6e06805410302080b3a068056303020b111506805040302086d0b068
  | 8, 0, 2 => 0x50403022708310680578040302080b0680f0541040302080b80545030208561a0680577040302080b068050403026a087606805040302750b1106805040302080b1100800050403022e2d06705490403020b11068053b040302080b0080f050403020b1a1180522040302081a06805040302081a3406805040302080b7406805040302732008068
  | 8, 0, 3 => 0x50302080b154c705610302560b1a068050403020b6f11068057c040302080b0680f0545040302081a8057b0403020b1106805040302081a7a06805040302271c260680503026c081a15068050403026c0b2c11805040302083d2d0680504030239081a0680f05040302080b298103b040302080b0680545040302270806805040302080b79068
  | 8, 0, 4 => 0x561040302080b00805040302080b830680f050302271c080b805450302080b15068050403020b113406805030208310b1506805040302820b1106805450302081a580680504030225082406805040302080b810680580040302080b068050302080b157f068057e040302080b0680504030227264006805040302080b7d068053b0302270815068
  | 8, 0, 5 => 0x5040302080b8587805610403020b1106805040302082e2d0680503026c0b11150680f0549040302080b805030208851a150680005450302085806705040302080b860680503021c6c080b068050403020869851a80504030226112d06805040302080b84068050403020b2624068053b040302081a0e80503026a1c080b06800050403023908067
  | 8, 0, 6 => 0x504030227083c068050403020b8b1106805040302080b4c06805040302083d1a0680504030227261a06805040302088a0b0680504030208890b068050403023a1a1106805220302080b3a06800050302080b150e70504030227085506805040302080b880680016040302080b0670519040302080b0680005040302262906705040302081a46068
  | 8, 0, 7 => 0x5040302080b90068053b0403020b110e800050302271c26067058f3b0302083a06805040302561a11068058e0403020b11068053b450302081a068050302080b152b068053b040302080b14805040302088d1a06805030225081a1506805040302270b3d068058c0302080b1506800050302083a3c067054904030208550680005040302080b177
  | 8, 0, 8 => 0x5040302080b2d068050403020b241106805040302080b910680005040318080b06705040302081a2f06805040302261a110680503020b112d15068050302080b153c068050403022e0b26068053b04030208550680f0522040302080b8050403021a11290680f05040302080b348053b03026c083a068050302080b551506805040302270b26008
  | 8, 0, 9 => 0x504030208951a06800050403020b11437050403020826290680594040302080b0680504030220080b368050302080b159306805040302081a6e068053b0302080b3a0e805040302206c0806805040302082e1a068050403020b3d1106805040302920b260680504030208761a068050403021a58110680504030227081a008053b040302112d068
  | 8, 0, 10 => 0x541040302270806805040302080b9906805040302081a980680504030297080b06800050302560b2f067050302081a153206805040302273f080b80005190302080b06705040302271a11068058c610302560b0680504030292081a068058c030208950b0680f05040302083a1a80504030225080b068050403020b8d110680596040302080b068
  | 8, 0, 11 => 0x50403025c081a068050302080b9b150680f0504030208261a800050302080b15007053b0403021a110680503020b1a1115068050403020b761106805040302080b9a06805040302270b1100805040302081a790680503021c080b1a068050403020b112f068050302271c08260680f0504030208561a805610302560b55068050403021a2c11068
  | 8, 0, 12 => 0x50302080b29150680f05040302080b3d80f05040302270b26805040302920b110680f050403020b3a1180580040302081a0680f05040302081a588000528040302080b7057e040302081a06805040302081a7d0680f05040302080b24805030235080b1506805040302950b1106805410302080b15068000f050403021a1170503026a53080b068
  | 8, 0, 13 => 0x53b0302083a1a068053b04030227310680005610302561a0670f0504030227081a805040302261a2406800052203020b46067050403020b87110680f05040302560b11805040302080b11438050403020b119806805220403021a11068053b040302082906805450302081a1506805040302691a110680503020b111532068050302536c080b068
  | 8, 0, 14 => 0xf050403020b26118050403029f080b0680005040902080b06705610403021a110680561220302080b068053b0302271c0806805610302080b3406805040302080b9e06805030208330b150680005041d02080b067058f040302081a068050403020b3d2406805040302080b9d068050403026a081a06805040302080b9c06805030208560b2f068
  | 8, 0, 15 => 0x5610302560b260680f0504030292080b805040302080b1a0e80504030208310b06805a0040302080b0680f05040302081a1180f053b040302081a805490302080b150680f05040302082e0b8050302080b2c150680f050302080b1a15805040302080b7f068050403020b11810680504030220081a0680005040302080b4c70f05040302080b2f8
  | 8, 1, 0 => 0x5220302080b46068050403022e112d06805040302250b2906805040302273a260680504030208a30b068050302081a153c068058f0403020b110680504030208a20b0680504030208a11a06816040302080b29068050302080b6f15068050403026a0b11068050403026a0b6f0680f050302080b15328053b03020b3a110680f05040302270b118
  | 8, 1, 1 => 0x5040302270b2d06805220302080b1506805040302200b11068050403023d1a11068053b030208313a06805040302890b11068050403021c081a068052203020b3a11068050302080b15a406805030227080b5006805040302080b172980561030208561a06805040302081a2d068050403021a2411068050403021a11460680005040302273d067
  | 8, 1, 2 => 0x504030227250b06805040302080ba606800050403020b114471604030227080b0680504030227262906805040302080b2b0680549610302560b0680f053b0403020b118054104030227260680f0561040302081a805040302279b2606800050403022726007050403022756260680504030208a51a0680561030227560b068050403021a1115068
  | 8, 1, 3 => 0x50403020b851106805220302080b2f06805040302080b3c0680005040302200836700053b0302083a0e705040302081aa906805040302a8080b06805040302a10b110680504030227080b17805040318080b290680f05220403020b11805040302080b5506805040302080ba7068053b04030227080e8050302080b154c34805040302200831068
  | 8, 1, 4 => 0x504030227083d06805630302080b340680561030256690b06805040302080bac068050403020b4011068050403020ba511068050403022e1a110680504030227082406805ab040302080b06805040302080baa068050403021c0b110680f053b0302080b3a80504030208310b0e805040302080b14068000f05610302560b705610302560b11068
  | 8, 1, 5 => 0x5040302082e290680f05040302081a1580f0504030220080b80504031827080b06805040302081a7106805040302081aad068058f0302080b6b06805040302250b1106805040302080b930680f05040302081a24805190302080b29068053b0302080b150e805630403021a110680522630302080b06805040902080b3c0680f05610403020b118
  | 8, 1, 6 => 0x5040302080b1144805450403022508068050302080b3d15068050302270b261506805040302080baf06805040302080bae068050302080b241506805040302080b1a008000503021a111506705030208261a15068050403020b119906805040302081a32068000503021c081a06705040302270826008053b0302083a3c06805490403022726068
  | 8, 1, 7 => 0xf0561030208560b80f05040302080b2d805410302080b400680504030227082e0680f050403020b1146805030227081a150680522040302080b4480504030208b00b06805040302270876068000503021c080b0070519030227080b0680563040302080b2c8000f05040302272670504030227261106800050302080b2b067053b0403022726068
  | 8, 1, 8 => 0x50302080b152f0680503020b261115068050403020b11320680504030208b21a0680010040302080b06705040302080b29068000503021c0b110670503021c080b260680f050403020b1115805040302080b3c0e805b1040302080b0680504030235080b0680541040302080b0680503021c080b29068050403022769260680563030208561a068
  | 8, 1, 9 => 0x50302081a1115068053b0302081a150680561040302272606805040302080bb4068050302082e0b15068053b04030227080080504030227310b06805041d02080b290680504030208b30b068050302080b761506805030227080b150080f0504030225080b805040302080b48068050302270815320680504030208600b0680504030208311a068
  | 8, 1, 10 => 0x5040302b6080b0680005040302081a0e7053b0403022711068050302081a153406805030208691a1506805630302560b1106805040302250b2406805450302080b3c06805040302080bb50680504030227080b478050302270b1115068050403026c1a110680504030208330b06805612203020b110680549040302310b068000f050302081a157
  | 8, 1, 11 => 0x5450403020b11068058c040302081a06805040302310b110680549040302080b068053b28040302080b805041d0227080b06805040302b20b1106805040302080b37068050302080b87150680549040302080b47800053b03023a110670f050403022e0b1180503020b2c1115068053b0302083a260680f050403022708268054903021c080b068
  | 8, 1, 12 => 0x5040302a8081a068053b030227083a0680f050302080b26158050403026c080b2c80f05040302080b32800050403022011067053b040302080b478053b03020b11150680504030208551a0680504030220082606805610302081a15068000f0503021c080b705040302b7080b0680503021c080b110680504030227251a06805610302560b2f068
  | 8, 1, 13 => 0x5040302080b260e805030208310b3a06805493b0302083a06805030227201c080680503021c08690b0680005040302080b147050403021a112d06805040302851a1106805040302272615068052203020b114606805040302081a3c0680504030227263d06805040302b8080b068057b040302080b068000f0503020b11157050403022e0b2d068
  | 8, 1, 14 => 0x503026a080b150680f053b040302270880545030208560b06805040302251a11068058c0403020b110680f05030227080b158050403022720080680561040302310b0680522040302080b068053b040902080b068050403020b1162068052203020b111506800050403020b110e70503020b11153406805040302080ba4068050302690b1115068
  | 8, 1, 15 => 0x5040302080b7a0680f0504030208310b805040302080b4c348050302081a2415068050403020b55110680504030239080b068050403020b11a70680561040302080b478056103020b111506810040302080b3c0680504030227080b0e8000f053b0302083a7053b0302083a1106805040302200837068058f0302080b150680504030208262d068
  | 8, 2, 0 => 0x5b9040302080b068000f0504030220087050403022008110680f053b0302080b15805450302080b580680563040302272606805ab0403020b11068050403020b11aa06805040302080b8b068050403022508260680549040302080b0e8050403020b1121068053b030208693a068050302080b154c068050403020b113c0680f0545040302080b8
  | 8, 2, 1 => 0x5040302ba081a0680005030227261506705040302080b110e80f050302080b15348058c030208560b06805b1040302081a0680541040302081a0680504030220086906805040302089b1a068050302080b15900680005040302081a007058e040302080b06805226303020b11068053b0302080b32068050403020b26290680f050302080b11158
  | 8, 2, 2 => 0x50403023f080b7053b040302082d06805040302080b2406805040302081abb0680f0504030225081a80504030208261a06805030208560b55068050302271c0b26068050302080b2d15068050302080b85150680504030208601a0680503022753080b068050302080b343206805040302081a290680504030208690b858050302080b3a3c068
  | 8, 2, 3 => 0xf05040302080b3c805040302b00b1106805040302080b2c71805030225080b15068050302271c081a06805040302080b2900805630302081a1506805040302080bbd0680f05040302080b55805040302080b1706805630403020b2c11805040302080bbc0680f05610302080b15805040302080b3d068056103026c560b06805040302086b1a068
  | 8, 2, 4 => 0x5040302273106705410403020b110680561040302080b0e80504030227081a068050403020b9b1106805040302251a2406800050403020b11007053b04030225080680f050403020b112d805040302272e1106805040302080b2600805040302080b143c8053b450302080b0680504030273080b06805040302080bbe06805220403020b11448
  | 8, 2, 5 => 0x5040302081a2c068050403020b112906805030227080b2b068
  | 9, 0, 0 => 0x504030227080b26069000f05040302080b3a805040302080b3a1106900000f05040302081a70005040302081a110680504030227080b2906900053b040302081a0680005040302082e0b06800050302080b1a150680561040302080b550690005040302080b76068000504030227080b008050403022708560b0690005040302080b2f06800050403020b2611068058c61040302080b069
  | 9, 0, 1 => 0xf05040302080b26805040302080b261106900053b0403020b11068000561040302081a068053b040302080b26069050403020856690b0690005040302080b87068000f0504030208560b80504030208560b1106900050403020b2c110680504030208690b3a0690005040302080b98068000504030208691a06800050302080b15320680005040302270b11068000504030292080b068
  | 9, 0, 2 => 0x5493b040302080b06900058f040302080b06800050403026a080b06800053b0302080b3a068050403026c080b71069000005610302560b067000f0504030227080b80504030227080b11069053b04030227080b0690504030208690b6b069050403026c080b1a0690005220403020b110680005040302690b110680504030208690b26069054904030227080b06900000f050403020b117
  | 9, 0, 3 => 0x504030208690b110690504030208690b6f069053b04030208690b069056104030227080b069000f05040302080b11805040302080b851a069000f053b040302080b8053b040302080b110690005040302081a15068000504030220080b0680005040302081a240680005610403020b11068058c63040302080b0690561040302080b26069050403022708690b06905040302080b2c11069
  | 9, 0, 4 => 0xf0561040302080b80561040302080b1106905613b040302080b0690005040302080ba506800050403020b111506805040302080b261506905040302080b263d069000561030208560b0680005040302080b2d0680005040302080b8506800050403020b11460680504030225080b1a069054961040302080b069000504030208a10b0680522040302080b110690000050403022726067
  | 9, 0, 5 => 0x5040302080b3206800000503021c080b067000f05040302080b15805040302080b11150690005040302080b710680005630403020b1106805040302080b11460690563040302080b2606900050403022e0b110680005040302270826068058c0403026c080b0690000050302081a150670504030227080b15069056104030208690b069000504030225080b068000563040302081a068
  | 9, 0, 6 => 0x504030208310b0680563040302080b11069000504030208b20b068053b63040302080b0690000053b0302083a06705040302082e0b1106900053b0403022708068050403026c080b3a069000563030208560b0680005030227080b1506800050403026c081a0680545040302080b1a069056304030227080b0690504030208690b1506900000503020b111506700050302080b2615068
  | 9, 0, 7 => 0x58c040302080b068050403026a27080b069056163040302080b0690504030208690b8706900050302080b15340680005030208690b1506800050403026c0b11068050403026c080b26069000504030208851a0680561040302080b2f06900000f050302080b15700050302080b1115068000005040302200806700053b0302080b15068050403026c08560b069000545040302080b068
  | 9, 0, 8 => 0x5040302080b261a0690504030208560b1a06905040302271c080b069058f04030208690b069050403026a08690b069050403026c080b1106905040302080b3a1a069053b0403026c080b06905040302080b2640069058f3b040302080b06900050403020b112d0680005040302080b3c0680005040302080b550680005610302080b1506805040302276c080b069000504030225081a068
  | 9, 0, 9 => 0x5040302080b2c068000f05040302080b1a805040302080b1a11069053b040302080b1a069050403026c080b1506900050302271c080b0680005630302080b150680504030227080b1a069000545040302081a0680005040302080b29068000541040302080b0680005040302080b9b06805040302080b112d06905040302080b1a5806905610403026c080b06900050403020b1a11068
  | 9, 0, 10 => 0x5040302080b1a1506900053b040302080b0e8000504030208561a06805040302080b1a240690005040302083a1a068000503026c080b15068053b04030208310b069050403026c08950b069000522040302080b0680005040302080b340680561040302080b1a069058f63040302080b069050403026c080b760690005040302080b6f0680504030208690b1a069000549040302080b068
  | 9, 0, 11 => 0x504030227081a0680541040302080b2606905040302080b9b260690005040302560b110680504030208560b260690005040302080b8d068053b040302080b3c069050403026a6c080b0690005040302080b3d0680005040302270b2606800050403020b3a110680005040302081a5806805040302080b3a260690005040302080b240680000050403021a11067000504030208261a068
  | 9, 0, 12 => 0x563040302080b1a0690504030227080b3a069
  | 10, 0, 0 => 0x5040302080b150680561040302080b0680504030208690b068000f05040302080b705040302080b11068053b040302080b0680504030227080b06800050403020b1106705040302080b260680504030208560b06805040302080b3a0680005040302081a06705040302080b1a068050403026c080b06800050302080b150670563040302080b068
  | 11, 0, 0 => 0x5040302080b067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 76
  | 10 => 68
  | 11 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5592457d248855912915f0f2245fffffffffffe000404011000803ffffc0800413ffffff011200087f9047ff20487f90889ffff2100f0fc0f11f842f0fc80bc225f91399a699934c5399a7d0662274f9bffdf7fefb87fffdeeefc3ffbd1ffffffffffff800101004400200
  | 0, 1 => 0xfffdfdff77ffbfffedb7ffdb7ee000404011000803fffffcc7e51bfffffff19b7e4cfffffffffffff87f415e552fe89554d357c9be7554fc7d5f0e9fba0010400823c000108881e002173c3f93c47f12bc3f2a2f0897e55d55d7543bafc555c3e357f8b87e
  | 0, 2 => 0xffffffffffff000202008800401ffffe0400209ffffff808900040037dc006fdbc037bbb00006f7fffffffffffff804915004409222ffffff31fd4efffffffc66df977ffffffffffffe1fd557954bfaad551455e2281d551e0e5403a3c0fffff81092867fffffe02249032
  | 0, 3 => 0xff6dd5ff77edbbb54cb350d952e000404011000803c3f03c47e10bc3f202f0897e44ff9047ff20487f90889ffff2100aa659a86ca97aa6692aaff0cd0355659506c831556070541e2c08bfc823ff90243fc8444ffff90806669a664d314e669f419889d3e6
  | 0, 4 => 0xffffffffffffffffffffffffffe0010400823c000108881e002172aaebaa1dd7e2aae1f1abfc5c3f55596541b20c55581c15078b022fffff021250cffffffc04492065fecb3ffd952ffecf277fffd9e05551455e2281d540c0c540381807fb6dfff6dfbffb7ebfffff6fdd
  | 0, 5 => 0x4510008a07004682800008d02aa9a6af937ceaa9f8fabe1d3f75551455e2281d551e0e5403a3c0ffffffffffffaaa3c1cac47478100df7001bf6f00deeec0001bdfffe411ffc8121fe42227fffc8400000000000000000000000000000000000000007fb6eaffbbf6ddd
  | 0, 6 => 0x9240012408009028000012045fedb7ffdb7ee000404011000802abffea1ffffeabfbfbabfc7f7f804d30009ab4004c3620000987e55df757dbfef55dfefd5f0fbffe009a600136ce009d8d800013b76a8a2aa1947c2a8a151abfc142e7ffff81000827fffffe02240010
  | 0, 7 => 0xfffdfdff77ffbfffffffffffffe000404011000803ffdf7fefb87fffdeeefc3ffbd1804920009204004814000009022ff6dbffedbf7ff6fd7ffffedfbaaa000af80100aa02022be1c0402aacb2a1d9262aac0e0abfc5811787e0788fc21787e405e112fc89
  | 0, 8 => 0xffffffffffff000202008800400aa000af00000aa02022a01c0403fecb3ffd9263fec4e4ffffd8917fb2cfff654b800101004400200ffffffffffff5503031588e0600000000000001fecb237eefd9607fca2bff947c3fca555ffff94ae000000020040000000007800000
  | 0, 9 => 0xaafcfcea771f9ff99a699934c5399a7d0662274f9bfffffffffffc0248a8022049117fffffffffff804d37204409a7efffff0200104ffffffc0448002199a699934c5399a7d0662274f9bffffffffffffffffffffffffffaaebaabcd707aaebd5ca807d7a3
  | 0, 10 => 0xf0fe4f11fc4af0fca8bc225f9575441150c812154402055fe08001542095f0478154251557c384ae7ffff81000827fffffe02249032ff208ffe4090ff21113fffe4201e1f81e23f085e1f9517844bf2affd967ffb2a5c00080802200100006fb800dfb7806f7760000deff
  | 0, 11 => 0xfffffce9a72dfffffff355ba7ede1fc9e23f895e1f9517844bf2affffffffffffc0029190220052e551045432048551008157f82000ff6dbffedbf7000202008800401fffffffffffe01245401102488bffffc0800413ffffff01122248d51045412008551008150782000
  | 0, 12 => 0xf0fc0f11f842f0fc80bc225f913ffffe0424a19ffffff8089240c8037dc006fdbc037bbb00006f7fe669a664d314e66bf459889d7e7ffffffffffffff23133fffe4601fe411ffc8120aa02022b11c0403feebbffdd7e3fee5f5ffffdcbf55596543b24c55581c157f8b022
  | 0, 13 => 0xaabaea8775f800084440f8010b95575d50eebf1556070551e2c08bfffffffffffea8a959abfc152e7fffffffffffd55d3f357f8ba7eff208ffe409055010115f8e0201ffffffffffffffffffffffffffffffffffffffd553f1f57e3a7ee8000000000007ffefeffbbffdff
  | 0, 14 => 0xfff7dfffee9ffff7bbbffffef46aa9a6af937ce00148c81e002971540015f0020154040457c3808000000000000055581c15038b022ffffffffffffff6fd7ffffedfbb55efb507dc3f55ed75541e3da8c0000000000015516065403a2c0806ba800d707806b5540000d6a3
  | 0, 15 => 0x8200011600008444000010b9ff75dffeebf1ff72faffffee5faaacb2a0d9062aac0e0a83c58117fb6dfff6dfbff95abbffff2b5cff6dbffedbf7ff6fd7ffffedfbb55659506c831556070541e2c08bfffffffffffeaac8e8aa3c59117fffffffffffff95abbffff2b5c
  | 1, 0 => 0xaab0382a0716044000000000001ffeb737e0ffd68ffffffffffffeaac8e8aa3c5911000000000000004c3620000987e0000000000005545819500e8b02aa9a6af937ceaa9f8fabe1d3f75551455e2281d551e0e5403a3c0ffd967ffb24c7fd89c9ffffb122
  | 1, 1 => 0xffffffffffffff6fd7ffffedfbbfecb3ffd952ffecf277fffd9e07fffffffffffd540c0c57e381807fffffffffffffddbfbffffbb7e5545157c8a8755478395f0e8f035575d50eebf15450a8d5fe0a173fffffffffffd553f1f57e3a7ee800000000000002662600004cdd
  | 1, 2 => 0xffffffffffffffbb7f7ffff76fdff75dffeebf1fe52aaffffca573fc823ff90242a88040abfc10007ffffffffffffffffffffffffffffffffffffff004ec6c08809dbbff75dffeebf1ff72faffffee5fbfeebbffdd7e154251557e384ae006fb800dfb7802763600004edd
  | 1, 3 => 0xffffffffffffffbb7f7ffff76fc01248002481001205000002408800000000000001120200002240fffffffffffffffbdddfc7ff7a3ffffffffffff000a4640f8014b8008a2001140e008d05000011a07fffffffffffd551e0e5623a3c0800000000000006e7660000dcff
  | 1, 4 => 0x554d357c9be75547839580e8f03fffffffffffeaa168eabf1c2d715534d5f26f9d540c0c57c38180006fb800dfb7804d37200009a7eff6dbffedbf7aa2a566aff054b8aa9a6af937ceaa9f8fabe1d3f76aaebaa1dd7e2a88040abfc10007f9047ff20487fb2c8dffff6581
  | 1, 5 => 0x155659506c831ffeb737e1ffd68ffffffffffffea88848aa3c11002aa28abc4503fffbdddf83ff7a3ffffffffffffff6793bfffecf02aa8a2af1140eaa8f072a01d1e07fc823ff90242a88040aa3c10007fffffffffffd55d3f357f8ba7e
  | 1, 6 => 0xaabaea8775f8aab87c6aff170fdfffffffffffffedfafffffdbf755534d5f26f9d542d1d57c385ae7fffffffffff802341404404681554d357c9be7554fc7d5f0e9fbbffffffffffff54442455fe08803fffffffffffffeccecffffd9912aa28abe4543aaa3c1caf874781
  | 1, 7 => 0x1205000002408800000000000000000000000000002288004503802341400004681aab2ca836418aa20102a0f040015575d50eebf15570f8d5fe2e1fbfc823ff90243fec4e4ffffd891555d7543bafc555c3e357f8b87e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff03dfe1800fc3c00f0ff845fffffffffffe000000000000003ffffc0000003ffffff000000007f8007ff00007f80001ffff0000f0fc0f01f800f0fc003c001f801998619830c019987c0660030f8000e380f1c07c00ef7f003f9de1801c701e38ff800000000000000
  | 0, 1 => 0xffffffffffffffffe001ffc03ce000000000000003ffffff0ff803fffffffc007e107ffffffffffffffe101f800fc200000003c01e70003c3c0f0e07bbff8e3f871fc1ff88407fe0310f3c3fffc07f863c3f0f0f0007e11001c700038fc001c0e007f8381e
  | 0, 2 => 0xffffffffffffffc4203f0018841ffffff871c01fffffffe003108003ffc007fffc03ffff00007fffffffffffffff807e1e00000fc22ffffff01fe18fffffffc001f845ffffffffffffe1f87878003f08bff1c7ffe381fff1f8ffc03e3f0fffff800ff0c7fffffe0000fc22
  | 0, 3 => 0x3c3c0ffe07ba018e20031c0e000000000000003fffc7f0ff803fff080fc007e100000001e0000000000007ff000000c710018e0700c7e3c0ff18fc3ffffff87fc31fff8787e1e3f08bff1c7ffe3803ff1080ffffe2107fe38fe1c7007fe3f01f800c7e0
  | 0, 4 => 0x38e03c71ff003bdfc0ffe77be0000000003c000000001e000073ffffff0fffe3fff0f0fffc7e1f001c7000380c001c0e000783802ffffffc3fe18ffffffff001f845ff8e3fff1c0fff8fc7fffff1f87ff1c7ffe381ffc0000fc0380000000001e00f38001e1e07ff03dd
  | 0, 5 => 0xc710018e0700c7e3c00018fc3ff8e3fff1fcfff8fc7ffe1f1ff4000000f0001c000f0f000381e0ffffffffffffffe3f1ff807c7e10038e00071ff003bdfc000077bffe001ffc0001ff88407ffff1083ff1c7f0e3803ff1080fc0062100000000000007f81e1fffff03dd
  | 0, 6 => 0xffffffc3fe18fffc3c3f001f8440000007803ce00000000000000000e38001c7fc00ef7f03fc1def801c700038fc001c0e00000381e0038e03c71ff003bdfc0f0e77be0000000003ce000787800000f7400000000078000000003fc000e7ffff800c7007fffffe0000c420
  | 0, 7 => 0x3bdfc0ffe77bffffffffffffe018840000031083fffffffff87ffffffffc3ffff1807ff800ff0c007e1e00000fc22ff000ffe01e7ff03c3ffffe07ba00000078000000000001e1c0003ffffff0ff863fff0f0fffc7e11787e0780fc007ffe101f800fc20
  | 0, 8 => 0xff38effe71ff000000000000001fe001ffc0001fe00007e01c0003fffffffff863fff0f0fffffe117fe38fffc703800000000000000ffffffffffffff00003f00e0000000000000001ff8fc7fffff1f87fc003ff80783fc0000ffff800e000000000000000000007800000
  | 0, 9 => 0xffffc0ff1ffff998e39831c01998fc0660031f83fffffffffffc00e07000001c017fffffffffff801c0e00000381efffff0000000ffffffff0018841998619830c01ff8fc07e0031f83fce3bff9c7fffcef7fffff9defffffffffff0fffffffff807ffe3
  | 0, 10 => 0xffffffc3fe18fffc3c3f001f84400000000000000000001fe00000000000f0078000000003c3800e7ffff80000007fffffe0000fc22ff000ffe000000000000ffe0001e1f81e03f001e1f87878003f08bfc003ff8001c000000000000007fffffe1ffffffffffff800ffff
  | 0, 11 => 0xffffffc38e00ffffffff0018fc1e1f9de03f031e1f83878003f00bfffffffffffc0000000000000e7f8007e100007f80001fff80000ffc71fff8fe7000000000000001fffffffffffffff8787e003f08bffffc0000003ffffff000063f0ff8007e100007f80001f8780000
  | 0, 12 => 0xf0ff1f01fe00f0fc203c001f841ffffe000e031ffffff80000e00803ffc007fffc00ef7f00001defe6618660c3006663f1f9800c7e1ffffffffffffff00003fffe0001fe001ffc0001fe00007e01c0003fce3bff9c7e3fce070ffff9c0f001c7000380c001c0e007f83802
  | 0, 13 => 0x38e00071f800000000f0000380071c000e3f0007038001e0e00bfffffffffffc00000003fc000e7fffffffffff801c0e007f8381eff000ffe000000000000f0e0001fffffffffffe0077bf81ffcef7ffffffffffffc000f0f03c381ee8000000000007f9deffffff3bdf
  | 0, 14 => 0xfffffffffe1ffffffffffffffc60000007803ce00000001e000073fc003ff80003fc0000ffc38000000000000000001c0e000783802ffffffffffff0003c3c0ffe07bbffffff87fc3ffffffffe1e3ff8c000000000003ff1f8ffc03e3f0807ff800ff0f807fffe0000ffe3
  | 0, 15 => 0x1e0000000000000039fffffffffff1fff8787fffff0fbffffff0ff86000e070003c1c017f8007ff00f3ff80001ffff001cffc71fff8fe7ffc7e3fffff8ffbfe71df84e031fe70387e1e0e00bfffffffffffc00e070003c1c017fffffffffffff80001ffff001c
  | 1, 0 => 0xfffc3c3f0f1f844000000000001fffffffe1ffff8ffffffffffffffff0f0fc3c7e11000000000000001c0e00000381e0000000000000003c3c000e0783fe001ffc03cffe0787ffe1c0f77ff1c7ffe381c000f0f000381e0ff9c77ff380c7f9c0e1ffff3802
  | 1, 1 => 0xffffffffffffff03c3ffffe07bbfe001ffc000ffe0787ffffc0f07fffffffffffc00000003c380007fffffffffffff9c0e1ffff381e0000003c00070003c3c0f0e07820071c000e3f000000001fe00073ffffffffffffff1f8fffc3e3fe8000000000000001e1e000003dd
  | 1, 2 => 0xffffffffffff00381c00ffe703dfe71dffce3f1fe00007fffc0073fc003ff8000000000003fc00007fffffffffffff9deffffff3bdfffffffffffff0003c3c000007ba0071c078e3f000703801ffce07bfce3bff9c7e000000003c3800e007ff800ffff8001e1e000003dd
  | 1, 3 => 0x38e03c71ff00381c00ffe703c0071c000e03000703800000e008000000000000031f8f000063f0ffffffffffffffffffff87fffe3ffffffffffff00000000f00003800000000000e000787800000f07fffffffffffc000f0f000381e0800000000000007fffe0000ffff
  | 1, 4 => 0x3c01e70003c3c000e0783fffffffffffe00000001e1c0070000000f0079c00000003c38000007ff800ffff801c0e00000381eff000ffe01e700000000ff000380000007803cfff8fc7ffe1f1ff400e38001c7e000000003fc00007f8007ff00007fe3f1fffffc7e1
  | 1, 5 => 0xffc4203f0018841ffffff87fc31fffffffe1ffff8ffffffffffffffc0000fc3c00007fe38fffc703ffffffff87fffe3ffffffffffffffc7e3fffff8fc3fe001ffc000ffe0787fe01c0f07fc003ff80003fc0000fc3c00007ffffffffffffffe1e1fff8fc3e
  | 1, 6 => 0xfff001fff800fc3c00ff1f87c0071c078e3fe00078781ffc0f74000000f0079c00000003c3800e7fffffffffff8063f1e0000c7e100c7103d8fe700c7e3c0f0f8ffbfffffffffffe00000001fe00003fffffffffffffff0f0fffffe117fe38fffc703ffe3f1fff87c7e1
  | 1, 7 => 0x1f87800003f088031c40063800031080000062107fe38fe1c703ffe3f1ff800c7e1ffffffc3fe18ff00003f0f00001fe71df84e3f1fe70387ffe0e07bfc003ff80003fff0f0fffffe11001c700038fc7ffe1e1fff8fc3e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 34
  | 7 => 760
  | 8 => 2511
  | 9 => 966
  | 10 => 44
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcc31e6e6cbb9b21ecbb17f38ca2cf3eec5b84c3dc57e5073c42b8e0dad394b21a7450cec9ea92e309d1c70009aa0f1cd96d22dd88cde8bef8b51cdbf86ab5d2a851e9efa8453ab7b6e6657d86cd999a8687219a366e55b73526ae0d24578854c3f4556873cd0792237b59ab63628dc862db2f07e27005135210c13001397ed89120b2f590a8ca567
  | 7, 0 => 0x16a69f7515cd7aae157700df147501e3146c466e1412aec313b8d88b1367cbb6135a1df8134d294013087687124c01e9124bd250123e839e12252c4611eb332a11c31900115564f0114e684511249bc11025601a0ff1a1e50f11c8100e393a150e3917a90da5aa500d58eb0b0ca002b90c57941b0c40c0010c3136010c098e520b801f970ae96dfa0ad44a430a920bff0a6e173a0a11893a09edfe090915ddf307c4f17b06f3e03d06c27be4065f484706308495061a852205a8e0e10556c0b504e6e86a03e4f52c03a90819037517f60373ca1103190ff00314781202f743d102de58300296e84b0286d2bd022d0962019e4cb0015d74740147667700191f41
  | 7, 1 => 0x2cf184fc2bd2ed2b2bb7946e2b94de7b2b922e922b4d2cc72b0fdc3d2a90d7a22a49d2ef2a0661de29bf0a2b2971b85a2879f2b528516778281a6c8b27b71d7427035a9726fc055d26622979263ef12425f79ed725deaef625b4d0e625b3d8c3259bb01b24ac2fc0244f18fe23e2946e2398168023047a7e22ac6394221e38b321dc297421a3f602210fc29820d02bd220af855820a80639207774691fd54f101f80a9fe1f704c911f623fcc1ec7c37b1eb8397b1e0d8b851d9c63111d6ba3e11cf51ab41c9c059d1c8322ab1c61bdca1bb6e19c1b1f0f7519c9c06e198d4cbd191fcbb018c6294d187f30ae181d118e180a92c4170edcb416fdb66816b18aab
  | 7, 2 => 0x42a852c842890576421dfd1941ed537f412feec94114c6a640a0cfd8406d981d406cf4dc40389aa34006f3f43f6918613f4164343e65c1bb3e5eec333e1da6093e0dd6433dc0a8b83d3443213d085d4b3c5a87423c202a233b71bd133b59b1ae3b426e253b1311c13ac2caa03aa60eed39cb3c1739b086a73984b900390fc926385d865238254ad738095fd8377e7b043770432f374d3ef637412d8c3718ed7936b1d03835c1d73c358b7df83521c24734dfe2fc347febe2345d6f84344ad0ef33d6815233af20c631f40d2831f21c1231c55d5730c40667305825742fc61abb2f8ea8772ec5cf3b2de5f1622dc2dfc42db7793e2d92e1f42d6e66542d3248a4
  | 7, 3 => 0x5b1e42845af19d305a11bf5759a1546b592cad8358f5e8ed588334335879fbc9586872ec5856ee3e57bdfc8757b8844a575a56dd571c0e9656df72c15690294c568c794c56607f745586827d54f50f6f54eb13bf54a4c183540c822f538b8e1d534cc2bf53476c9d51ca38595158f0fc50f4195e502d50af500150c74fbb469b4f6c349f4f3dc68f4eca0a724e5c400c4e2822ce4df8c08d4d5ad5d54d58848a4d49ce1a4d3ebc354cafc42b4c80d07f4b922b394b7eec7a4b25bf054a4b214249ce220249384089492c5453491fdcc248eba986486a99b64810551f478c797d476697a04533cd9a453180d04527f56a442fc33b4417f27d43c20e99432b3449
  | 7, 4 => 0x6f9f2c966f9915916ee119126ea89c736e9b978a6e805e676e35892f6d8641e06d7877916d034df96c66bc516c6166556bd309ec6b91c8116b1859f16a7c04d069f49967699df31c699823836945a29769137cc668ecdadd6886030a687de41867a1b83b677cb62a677c12e967407b37672c8da766ff5860666da227660b430865de80c6659fdb27648efef263e67dd563e0daa3636ac457633277ed631ca7a26250ece2623b533661cbf30861c56d4a61c4ca09618d89c0613c396f610b621b60a18332603d20ed6005b59c5f8fb3395f8f6a405edbf1d35e8d99115e7772685df12b4c5dcfbe215dacc27f5d7445e05d16dbc25c15c3835bc1c96e5bb9b142
  | 7, 5 => 0x822a723b8222ae93818ec212815d8ac98120dd648104ea18800506fa7fc6bd267fb9bcc77fb75c127f9ea79d7f4e7e9a7f44a5a27eb6f7c57ea746777dd4521c7d3c3d4b7d0c635f7c24f6967bb3df907b92d5907b6994847b68955d7a5709be7a4dbe1a79ee37f079d60a0379865bda797768377972b714786f4539786acd60783660df7831ad807741ae26767e221c767b52ac75fc96b075f1c7d175dfa33d7511c68b741e1dcf73acf19f739d982373926595734fd14b73367cbe72e38dfd72b0eae87294951a727c6e5e72768f2b724b3fce721ec64472166dba71dd017471c4f6d6715d4ec570c409cc70b2fd6e70a08386704995e76ff8a7f66fc74e8e
  | 7, 6 => 0x95c9c111955b6664953ba5a394b765a394a9b20d945f0bea944cc5e79334d6a1931aa84492f7d22392e64b819240c041923940ab91d677fb91d5b7e491cba91c90afd2b2904be92d8fd2d0c68f96924c8edc76f68df3f5888def98d78dab9e448d594d298d43e08a8d3a490b8cf49bc68c5bedf68c55ebaf8c1b59a68bfc11a68bdb01c48bd8882f8ba04a048b6bcaac8aeefb368a8b01468a0a7b9a89a2ce1e8926477188db111588c783f1887604b98816d60e87cac92787261e648714d3a9863d279e8577d46785389be785011eff8498f2f2846bcb74845f375b83e55b0883dcf27b838f9917833a00e88324e1908323c8358320a99082998efc8291a558
  | 7, 7 => 0xab6e5568aae84ba9aaae301baaaa1b96aa9eb724aa5ad4cbaa549d2daa4925c7aa23922ba9a1ba18a94444c1a879194ba7946352a7808631a6fe17a4a6d86ebea6c8dad4a6481f68a5ce4578a5ac6f3fa558eccea536119fa2e84d82a2d2eca7a277b36aa26c4e6ca1dd5d1fa11191f4a0cae8dfa046ae579fc1efc69fc14c859f6bb4cd9f3892489df2ce269d65f69e9ccc517b9cc06a8a9c03b0579bc2f4f99b4a89459b25a8089aea94689ae951939ad724b19a94d7719a1bc28e9a02218499f968b399e68d9599d8ccf9997061629914cf34990f85b698f280bf98ec1f8198ec105898a36451983aba81983a19cf97fed7e197ca6e4097bf9f6196e30177
  | 7, 8 => 0xc29b48c8c25c1683c20ee586c1cc735bc116ff0dc10c302ec0dc668ac07893dcbed1b990be6e93d0bd1bb98cbcc5d7a3bcaa95a5bc1aa751bb001cc5bae2a6c4ba59ce6fb9aa5c22b9713c42b9661700b94fde4eb8c38ce1b87ebef1b87cb917b83b650bb7f7f6d4b78d4abfb77d6801b764446fb59d0d23b4feb6e4b4f351e6b4b9539cb4b85b79b46fbebab3b61dedb398956eb3615525b2e71724b211a2edb16fbb49b15494adb13115aab0a01d05b088a605b087cbf2b014454eafbdf731af476e04af102dbbaf0ac912aea6fd46ae852cb4ae7b8085ae24272dae1d5b48adda3b1dadbcbc31ac6d3a5dac5fd073ac103d0cabc283adabbe47eaab70a5ae
  | 7, 9 => 0xda1ce8e9d9fe1794d9c5ba97d97a04a3d9796162d90a0134d8229039d7fad5aad7049e55d6d9fe10d6bab261d6aa6eaed668ee2cd63fe40cd60bbfeed5be27a6d54512c3d4bd367bd4a4e740d458be74d428aab4d3636a04d304cb2ed2e7f2d1d2cbab4ed2246ea9d1ef6174d10482dcd08ae78ad0393611cf717792cea3815fce9dd242cd108cf9ccb4c40ccc7e2314cc3d3c6ecc3a066ecc347358cb9b344ccb4a905bcb24acd9cb155682ca46f0dbca3ab7c4ca25cb74c98ca547c92ee6b0c8ec387fc83fc1f4c787f696c77f0598c7405716c73f5ef3c6f25de8c682fdbac56e1a9ec4d2d410c452fa96c40788ffc364ac6ac3563f75c2dfd697c2be0f49
  | 7, 10 => 0xf03e04bdefffd422efa605e8ef62f221ef53cffeef2d7639ef19c9dfeee9dd3eeebe5ca1edb12e09ed921bc7ed591960ed25c1f3ed1db169ed08347febb1f63aeb819b49eb49d080eb38d944e9d04d7be93f465ce916420de8de9660e8bb4c2de8a69e12e878a125e875b984e7f770b2e753f896e73bfdc1e6f19e3ce6bb9ad1e66eb453e5d93dd3e4ef5ad6e4aa8ce6e453cdbfe45323cae42f3791e3aa4360e36d6b55e30c1797e2e5405de27312dce1d7a41ee1c94a95e131f16ae087199de07a761edfeaa3a0df591bf6df0e1470ddabb053dd19e10edcf8dc8adcf10228dccdf455dc5d2c61dc055a05db9571fcdb5596eadb1753b8da96adefda53ead8
  | 7, 11 => 0xff83c604feb3b9a5fe9d9847fe784713fd87016afd49b9fffc8ac496fc6747f6fbe2004bfbdf11d5fb9d4587fb2a45affb1518a6fad85f8efad56078fa06fc97f9efde58f9c3a47cf9c3013bf950973ff94df6b4f940ebe5f9122222f8f91c1df8951d00f87e5870f7dca643f7d70311f7507acef748541ef72cb833f717de21f680959ff63f6a9ef6341931f5baf277f5b8733cf5223009f520da71f4bc18e7f4a231b3f412be62f39381a8f3721618f31e2bddf28c6b86f261ee3bf20c5676f2025573f17cff45f0c94cbff0c0dcf4f0920c76f05754b6f04a31b4f047b706
  | 8, 0 => 0x69831f8068053d9067eb117066b52070628a79506182c4a060a760b0588010505856565056c70b3056a42170569f9ff056072cb055726990547bf9c053879fc0536237105251eed04ca271d047a8c3d043f799704394ab104361902042fc39a041afb8f03f0adab03e71a280347b70103428b230326d9510311b857030c788303050f310304ebd10304e10f02f6c4c202ed9a7d02dc89a502db209d02b1fb5e02a2a010024db87502369055022f5b9601fcb17901f4609401ac1492019459db01717367015d2f05015aa3b10158a982013b14de01327f0d0118611500fb7c6200f1c28100dcbcf700b3358d00767e550071fbf900470d890046f3ef00038bd0
  | 8, 1 => 0xca057610c5452610c4a50ac0c3cedc60bf3f71c0bf2cb5a0b8663100b673a490b5e804c0b5721be0b4c52df0b39e2650b33feb90b2ba7190b04ffc70a9406040a7c280e0a79ceff0a6e11d80a4450ea0a3cfaaf0a39349c0a35e04f0a34dc460a2a773b0a23dc700a19d1db09a383c10993a06b099062db0978c19b097608ae095399b8093c831009380fd408eed31808ebaecd08e1413c08cf885a08c240fe0896de450893ab68087d84110820aca608084ff20800c97f07e0926907d15f1e07c7bc7a07b0965407ab214507800d5c077240d407612e010728bedf071cab2e070cb59306ff2dd206fce24306f64b6606e53df406b7d9d3069fcbed069910f8
  | 8, 2 => 0x119e13fb119a690e118dadd311846bb7117f81a411592d331134d98b113351f81110dcbf10f128bd10bf505010b3d558109ca01010956be5108f7d0a10698e5610442ec5103c35bb103117df102a1e84101631ce0ff506550fd6ec0a0f8c000c0f84a1100f6fb1d50f47d7ed0f3fa5900f3bcac20f2416630f0eb80d0f0ad3720ed7f6af0ebc67fb0ea51d1e0e94c3770e7eccfc0e7ab16f0e6381860e5d4c5a0e54e01d0e53db6b0e2e28580e048de30df507b40de3c5190dd643e30dd456970da56f990da26cfa0da1d53a0d93f6b30d70b5750d593ef30d3268a60d297a2b0d1dbed60d1ad0130d191af30cf119bd0cecdc840cb70d590ca7f0250ca328a8
  | 8, 3 => 0x17c4581e17bd26eb179cca27179a2e9017707bac175d1aeb175cfe281752937f17322679170b110c17018fb716fed15d16f3113216880dc516775d8a165f7526165ad6cc164f7e60164473121629cc281626c5fb160d6be215f1e35d15efb7d015e8205c15d49d3915d2301315cb60d415bbcae31588101b157dcabb15638d1f15604bcf151f88ee14dad61014bec49b14b0c71214ac09b3149c0fbe14880ee2147b640e143540511407855c13ffead613d619ef13b98287138bcf3613827fdc13753dcd1344c1b6133becf3133936201308102e12d22cca1272f96d1251bfb9123b413312261914121d5fb61219ff0612133409120d0f3e11f56dd811ed0f6e
  | 8, 4 => 0x1e3004351e2705c91e1ed4c81df4b2581db176051dae1c991d70ff761d2cf3d91d2a2f471d2790371d009b621cff4f411ccba3cc1cca14431cc06ea51caf01861c87f6b81c74c8ec1c66d6301c5eb65b1c4f542f1c38b1471c2ac7fa1c1b4f211bdd72051bc9fa001bafcd621ba297a01ba2686b1b9f82841b7c610c1b7c60a01b619ad11b53b91e1b4af59f1b02b2151afe9a501acf51991ac766ce1aa505471a904df31a8f536c1a887ddd1a83ce1a1a1597cf1a0bfe2c1983e5bd195c3b81195bc1fb1950731d19352012191da05118f3eb1f18edc86918eb176718dd960718d94f5018c6294d18a86fbf1886e83a184fd5a01840c8f4182fee47182293ce
  | 8, 5 => 0x24f11d5a24d0719424cc8f1e24b4e1a824932982244f18fe240ca3b723e4a4ca23e0f56c23daaaca23cf6cdf23ba557223a5c82c23a3859e2398168023731e152337f35b231aefbc230abeff22f4d99722bed46022b8c24a22a7f7b122a71c52227452d5225fee82225eb2ef225b1465224ee17e22224e8c221f0a0f220288e021d8bafc21cc2ed221cbb10521c729e42155d906212fe60121276e82211cb92621150d1520e6b27620e44fd420dbe397205d475d20586cf620258fdf20237b921fe2ec251fd768871f9a4ca61f8f8d0d1f72a38a1f72615a1f2ccb801f295e471f0b598c1ee96b361ee42f771ed62bcd1ecb5e7b1ec8eb421e9de8ad1e4ad60b
  | 8, 6 => 0x2a4383fa2a0e58d129e2214429e1003629d6b463299e9753299a0661298fe0be298988ad2985d4d7297db64e297bb68529697d892932bdad29324e152931f1682930456f2907cd7128f2826728d33cda28bd936c28b3129528adc975289f23d2289f0a302879f2b52876bb4a286f23d6285fe01b2859338d285801d828542cb72842c82e28084c0127f67f2527e8d18527c9a66227c17d2c27b98fbe278cdd3f277cbce92765642e27553f2c273bd64327330d2d27231338271722bc270fb7a7270f125c26f0692126e8267a26db30f226c85f7126bc66ae26b6dd962690fc072669b49e26631cd4263a0d062605387b25eeeecb25a19b0c2549463d252c1cb9
  | 8, 7 => 0x2f8cf3342f8555272f81c31b2f5e52d92f5dbbbe2f5117bd2f3ba28f2f3605002f28e33c2f2483a42f0a37092efdfad82efa42272ef0a21c2ea2529b2e90878c2e89143c2e85d6ed2e835d862e7c58322e5c05872e4d59812e325ed42e03641a2dfcd5272dfab8e92ddabc982dc00c042da1c63a2d89c0352d797ce12d68f9c82d5e4d022d57e1192d33fffc2d274a572d17516d2c941d472c9301a62c76f7452c6fd17b2c6d3bcb2c5df2d32c4276982c06cf112bf840092bf4e2982be00bae2b9a38532b74ad202b5545fe2b4d2cc72b244c1f2b0cf2e32afa62812ae6ab8e2adb030f2ad6d91a2ad22eca2ac7cc6e2aa7af532a7d6ddd2a712aca2a5dead6
  | 8, 8 => 0x36ccb0d936c6c75c36abf7b236a9fed33693b1d03693a731367118ea36650291366111ba360efb20360b6a1d35fc32bb35da489735bbb09b35b501ad3555282735445493352fe0c434fe753e34fb564f34f1c5a634ea2a1a34c8f9ad34c7606534b18b0734a9520634a60d89347db699347299f234722347346ac2653452b47f34341de733ed034633e25bbd33d802f63382461d337f03b2336fcc353328b038330c89e533033c3632ea0a9932e628cb32d5534532baa7d43283b8b43270f6b9323109f432215020321af5983217d94d31a908833176ec2030bd60ee3078c95a30461afc30427835301f00e12ffaccda2fec39502fd59fe52fcabea92fae93b1
  | 8, 9 => 0x3d61b7443d4653de3d429f9a3d0471573cdef4923cd63df33cb0883f3c7f9fa23c67770a3c4be6cd3c4433c53c41bf1d3bb9c1273bb37f3a3b9241693b7783583b76670d3b39dee93b260daa3b25e2de3b15744d3b10be5f3afc68823adf38f63acf5a873abb9e9a3ab0e55e3aa9bce33aa019b73a891a4f3a6b17233a5f009a3a537be73a2e2c183a0608423a0211d839f93d9f39d9781039cb3c1739c649c339b0ebc3399ade583984aa573978cc51393de110392f0d98391d395e391ac1bb390fc9263908820a3900ffc838f0f6da38e877c838e63b6e38b02407385df5103859353e381af6dd37ef9bfd37742e31376e6399376c2a163749c00e37150730
  | 8, 10 => 0x43eaded143d8bd6b43c6c9b843bab97743af686843a54d4c43a4ff5e437cc8f843773afa43750b25431fc200430f9210430c947e42cb4933427ad4a3426ce242421dfd19421db152421b85c54213ee5142124b394211d022420c63964208c69541fdfe0841eeec3341df0bb3416d0dae414bb2e041208fe341156fb9410cda6740ffaf5b40f817e740d7d7a840d3487c40c7e707409cd46840993209404bf199404376154035c6823fce0d1d3f6b54c63f67025d3f234bcd3f2081f13f172a5d3f0c86593efdfabf3ef803273ed7c3973eadd3743e9051693e7acb023e70b6583e37de0c3e2628013e2400eb3e0d74483dfbb09a3de3da323dd3a4593da1925e
  | 8, 11 => 0x489b101b489955ce4876517b4857b33548471d16483787c24836c08248242b22481f881c4813360348123a7847d4be8647c8557947c503ce47baf09347ac38fa47a2c110479d139447822d6e476988f647601333474cbbd7472b46ac471973c94707442046fed11846efdd6e46e2518646cc60ce46c3acde468eb2214682fc08467d24f346695f37465f8381463a48a64637cc21462aea09460904e44607668545efe5264598dbbe458a3fb0458825a6456b0a564564a7d2455c56bf4541ab4e451bf5b74518904744f1f74244d0689c44bd14a444bce07c44b38c5c44a2f82544a1f912447ba3954477653e446c96e9446036eb44332272440fa96043fbd445
  | 8, 12 => 0x500991ba4fe0a1b14f6a6fb34f3403454f06a31c4ede5efe4edb1dae4ececb4c4e7808804e4ad8044dfbae514df77efa4dd5efd54dd454444d9cb7bb4d74e6164d663c704d437a904d4225994d2f019a4d0841cb4cdfb4124cd61f6c4cbeeb484cb5ecb74cb52f924c8a18b64c8095c84c76f24d4c5b120a4c4d4d3d4c3ceff04c1db5024c04a05a4c03b11a4bed1f4c4bccc1914bc61a9b4bb4ed494bb40c424b96cca04b8f85844b8a62ac4b6f7b424b3727814b05e6c74af14f2c4ae7db9f4ad626ea4ab900ea4aaa44314aa1fa574aa16cc64a4791e74a254d6d49e3e73d49c5ad0549bffd7f48ff029f48fca59148f2b63b48eba98648e8153448a5ecdd
  | 8, 13 => 0x5628df845611b3635603014d55f92a4155eec6f455b6daba55aa99975596958a558d656855820edd555e8ba2555283b955502bd854efa2e354cad82554757e095475229c5467d9075460c2dd545bbe7f5442b5385440eb11541ac48e540ebe945402364353edc49b53d3559b53c7a57953af9a6d53af01bb53a814db5376a9555374cc7353633511535585d8531d96cc5300a3ec52e2ab8b52cb008a52a405ec526ebcfe5256f7ce520def9951fbbf7051ee05d751e34a8451bc8bd9519389d35173dd195147dbc651430ff25110ebd250ea69ea50e9642050e72bcd50a5f51e509fcdc25095ad6e507b25e4507adb2850758f3d505aa7d350382cb0500c1a2a
  | 8, 14 => 0x5c5c0e495c402b015be058a35bc1c96e5b81b7ff5b60bb865b5a5e385b57bd1a5af675505ae64b995ac7c1565abdc3fc5ab1a4e25a942b195a6960d15a333c745a3152b35a2ffb2459f0bc1459e8409059c793d05995ce78598e479a5976e0e85973518c596ae716596955005933d2b15932f8ca592c12b2590b299f59006c8158fa710958d9c5b958d734b158cf6428588fdd5c5873a750586cdc5d5821e31b57fe25a457e9437157ca822257c64b0657c4b4dd5793e8c85781780057803faf577cac465768511f571c0e9657071c3856ff797256d72ed256d465f956a5200956a0cb6d569cf8bf5689eba35680bd08565d0867564e57a25641bcf1562c02d8
  | 8, 15 => 0x6343e9946334a95e6322d02e62d1f61d62bfcaf962a5a2396298e33a628cdfaf6279aef962615928625b44d56235c30e62336b0d61f7930961ebd93c61e3501c61c56d4a61c2495961bb444561bb06bf61ab4a42619978a36186322761831de061622128611719e060ff0bfa60e2837260c952d260c2324560545adb602d2cf6602590e86023b844600e29b25fe5ed375fe30bca5fd8f21f5faf8eae5f8fb3395f8f45455ef7605b5ee675c95e7422c65e63674d5e5cd7e95e46c38d5e24253d5e2280525e1826665e1621505e0501665ddcfb695dd01ec85dca9f5f5d9b7fe45d8cea415d5432e35d0ea4075d0258915cf565f65ca815a85ca4974f5c8a451e
  | 8, 16 => 0x6b92d0526b6a69046b62e7bd6b4861fa6b38544e6af397156ad633896aaec9536a9c940f6a9131c06a3a77e969ff724e69867cec69856c2c6960160069327c3768d7858b68d55b1c68be2e5c68b1da9268a6bd66689287d6688a04c768832979683daa346827a94267b005a26776a65d67509cc56744022a67283677670b5815670b06eb66f1fde166d8d8a266ced04c66a86a5166a1695a668939bd6654edf7661f9b15661bd6b165f217b865ea388b65cfdb2365c7e1fc65a49a46658c58046546fc1965418f8d653b971b651445bd6506b47d64f32ae764a434c6648e8b5d646632236446c4d263f86f5363e0daa3637b168d636d9802636b17f9635a9c0b
  | 8, 17 => 0x733bdd8273331215732ad8e0731bab63730e1f7b73073a0372f8cadb72f0848b72efddde72bc308572ae6623726a0f44725ff599720c992271f6f9ac71e13c1671c17b81719cc80c719075c77146a69a713ae514711de8fb711aac79710cc4ed70ec942370b1b6f870afbb0370a30788708c04e0708bf67370669d06705486ee6fe6876c6fdcb9b96fd0cd536fb0e3a36fa6ba796f4e71fc6f3e7a466f1148986ecef0f56e9519016e94ff426e705d8e6e59facb6e494c496e43f4c36dd414336d7d78ca6d4c707f6d2505ed6cfcbf616cf6c4a36cf2dada6cd7fb566c9ed5a06c9b32336c81cf0e6c20fa646bfbc2496bfa55066bcd3d4c6bb218d26ba8144b
  | 8, 18 => 0x7a5df75c7a52a9877a4dbe1a7a2bcd3d7a1e2ca279e2133c79cb05a4799de356798c0b8d7979015b7955d3c679340fc0792037257903cd3c78f847ea78e3830c78e194e878d7f7ee78869491786f4539786a963a7858bcb3783fc7e77818ed4177f85f8d77f2f7a577e9bad477e3a839778e24de7789448a77714a897743ea8b773ab2ac76cedd87768958447675e620765b26a2761205aa75fc96b075e9210775e19f8575cbaeb675c3831a75bbacd875b65fd375a8fd0c7588f556755cd9c17546e97a7531b14b75021fba74e0c6b674befd8074ab520d748f851c7469b92774628e77745143a67449dee07428d5c473f99c9a73f0d1c373d806ef735347ef
  | 8, 19 => 0x818b8147815cce5f813d8af981318723811c1c7b811b96228112f8d880f8674380e08d5680713107806cae94804833dd801fe71d7fff9a6e7ffa33007fb9bcc77fae6eab7f9a7d487f5d8b9a7f505d677f3d0ff27eaf4f5a7ea9334c7e9dc4ff7e9c3b4b7e82c5c37e71ed3b7e6fd7f17df89e587dda6e267dbc0ab47da222887d8eb61b7d83b9e07d7fd35c7d742d667d1637df7cd51d1b7c91547d7c8e55677c7cb88d7c4195487c28ba787c2286597c0c6fa67bf14ed67be41a0c7bb63e617baffad47ba16da97b92d5907b6a785a7b5fd13a7b5d074c7b51f31e7b5181b37b4e07a07b3d48ee7b34b1e67b2dc0e07b203d147b198b507b06eba37add67d1
  | 8, 20 => 0x87f4a7d887d7860087cf8a4d874600fa8722434586ed60a786e1cc5086d8abab86ca8c49869fdd59869c1188869920c38682a204867094fa86481331860be24686066cdb85c7074c85c2e0fc85b1dfc485a786fd859f1f8185978d08858e3d7d858d57f885838c2c857fce55857a47b3853ff2af850f7b64850a06d4850575d784cf6a1084637ef284429bbd844040438415397f840d727e83cdaa1483c1e88e83abaf39839ba84f83402a788338ba72832b476783284efc82fd649982f0f98b82dfebf4829de396829b9cac82494798822ecf42822e6658822b7eb58219648982047dff81e58d0b81e443ad81c2e51381b272d981b18e5c81989344819563ee
  | 8, 21 => 0x90bdf75290623ee29039af989006d6d68ff1716e8fd8ce8e8fb965108f98e6728f3ea6ea8f1b3b9f8f1981998ed83cbc8eb0c60c8ea6ea358e8c9a738e77a62c8e58f7a88e2871238e05b9178df3f5888dd1c0068dc5918d8d66a2f38d4ae5b68cffaea68cfa5a658cb116048c86487a8c77ddea8c5bedf68c4f36688c1f48eb8c16898a8c04c0148bf35a538ba73a9f8b8bcb3d8b290a058b22fca68aacfcfa8a79fb1f8a70be4e8a6aabb38a43f45b8a1528588a0680d389fbecbd89c8232089c1a69789b14d1989524669894a34348944c8838936233589105bbe88e80cda88d4357f88bfc24c88bc87d788b613138898ee5b8878411e8873bb7087f58152
  | 8, 22 => 0x98ce551f9894e591986a7f9a9853caa8984105c69838e33e980ef8e097ef80ab97ed462197b25ae09764224c9718f7e196f0327496ea826c96da8d7496695ed9963123d29600ba9c95e0a3e695c72df295ada34595a4a8c29574836595201e98950821019502d7da94d28b5b94bdef7d94b2822f94b0f700949d26b3946b037a945ed133945bd19094378855941c676893e2dbc593a00940936fd01f9363126f93397c209334d6a1932e6e929323cc4f931f7e45931dcbd692fa9e4192e7b4b392e2bdd692cce9d792a2fcae92833b0a9253f9b59251cf84924f72549240c041922b5c079201f56c91b06a0d919b42cd91666d5790f85cca90e051be90dd3e0a
  | 8, 23 => 0xa05dc122a05dafe9a0155f759fb7e55f9fa9bb3a9f81f6ab9f6e110c9f3307f89f2ea13a9f261b709f2498d09f0616999ef636339eebfb969ee654749edb6ec09ed1a63d9eca2ff49ec992d69ec06b699eb7efe59ea9ead19e9082c29e8923c69e74348b9e0f56289de832519dc308e29d72748f9d65f69e9d5de4479d30bf249d27b0e69cc887c49c773fae9c76a6139c702a6a9c569e259c4f269a9c26e7f19bfa3b6f9bf59c739bd137ae9ba7ab5e9b71dc349b6ca8149b6bc70d9b438b519b41707c9b3734789ae330fe9acaf66d9ac0e6f69a6a27cf9a667e609a2a925d9a2970349a1892b09a0a8be7998db87699768c75993a6305992393c398d62b73
  | 8, 24 => 0xa7510edca71307f0a6f5cb5ea6ec1f51a6d0d83aa6c8dad4a6c1a9a1a6b2ff71a6b16534a6aed980a6a2d924a69a3b99a67872a1a6514365a636a92fa6329090a5cbd5d3a5c6700fa5a681bfa52e4edea52bc94da4b0841ca49ecbefa48a69d4a4771da4a41ec59aa3feb980a3d0d08fa3bc95ada3b549c8a3a57f66a381105ba3675538a358f3a0a3514540a32c873ea31aba40a2da9ca5a2d4b0bba2be053da29fda50a2780631a26b7de3a240688aa23db8d6a22ec43ea223e238a21b2626a20451d9a1f81b53a1a08513a18b95e6a17446a4a137c986a11e81bca11191f4a10f323ca0fea9a6a0f7e11ca0f19224a0eacb75a0d76f33a09e4f53a07d4065
  | 8, 25 => 0xae7c9fedae75158dae551b81ae44f316ae1965c2adf2a897adcfe131adc873f6adc6fd91ada99042ad5b1ee5ad52d8cead4dd36aad28fa23acb0e69cac967d42ac918f61abf7e5ccabf21edbabe58abcabd02682abc96788abb0a81eab623f55ab373481ab29a962ab1be90bab0e13dfaae1f4bbaadba774aace3c6eaac80940aa9e0664aa74499baa6ace74aa246c4daa179779aa0b4670aa03ff54a9bd0ed6a9aba151a9a987fda961594ba8dae501a8d344d7a8d20320a8bcccf3a894094ea88fcae7a867a760a85bca36a8479827a83f32cba83f20ada8386962a834a6bfa8290c64a8249728a8166e49a7fb86dfa7ddd206a7af7ca5a7643a70a75c8f04
  | 8, 26 => 0xb561a01fb55bb435b54ee1f2b5416367b52e5d5ab4fe6573b4e855ccb4d5cf94b4c4bc50b4b636c1b4b5c7b8b4ac8874b4a0d848b4796d9eb42f103ab425d75cb40f1e9bb40b0f5ab3dd45e9b3a58536b39dce77b398956eb378959eb3269d65b322d2c4b2fb21edb2f317fab2df2d80b2d3ef95b2d18e86b2aa4ae2b29c62efb28f4b54b277a0cbb2754e97b2657f4cb262ae4cb2624d9db1ffbb22b1f24266b1ddadb9b1c03c6db1a2e8e6b1647138b13b2561b130b85ab12b72b6b117863cb1102740b1070b96b0fb3805b0cb719eb09659a2b09015fdb0687515b0616476afe9ad94afcee059afc077b3afb7142caf61ca13af0a273eaecaf463aec08c48
  | 8, 27 => 0xbaecc205bab08335baa37421ba66841eba64d580ba621710ba602b78ba46ef30ba33da07ba21799bb9c254c7b98ec9afb9879db7b97cced8b973895eb957dbb4b94fde4eb9405e3db91c7485b912db87b8bdaca9b8aa60dab8a85ca9b8a29bb1b89e8917b88dbe9db885e437b880393bb834c825b80e1f22b802c16ab7eb5ab8b7ddced0b7c6fbfdb7c21622b7bcbb17b7b55258b79dc971b77fce53b77b3e00b773a68cb766e723b758af6db754fac8b7435355b71aee16b6f4cab1b6dab736b6ce2918b6a0f4e0b678c9cab660251cb63c4d42b61cdc59b5f3f115b5f12616b5eca930b5cce227b5b4b5e8b5aef606b5a37eecb58a0c00b5760229b56815b5
  | 8, 28 => 0xbfd69af8bfd658c7bfcc53fdbfc1e3a4bfb28bf9bfaffd9dbf86bf10bf799da7bf753fb0bf5a0d45bf4fa34abf4b4c3abf349c72bf3124a3bf19f160befb7c92bee009f3beda229bbed93edbbecc4368beb31667be5729fcbe29065abe137c31be03bf15bdfbaf8ebdfa2ac2bdf9f47ebddde6f9bdb8e73bbda6d551bd8d96f2bd78eb2ebd740c88bd68f835bd5e65afbd1a243bbd0c1fb3bd069d3abd0157ddbcfdbe1bbce89c96bc8f4f7ebc75a257bc62cfb8bc3882b2bc308b77bc2ac8dfbc016411bbe53305bbe006abbbc864ccbbbd3ac5bba93db1bba08f42bb9d88cdbb9d50b3bb97bd21bb97845cbb745431bb697b96bb5e9d41bb5a4851bb454f8e
  | 8, 29 => 0xc64e42c4c63659dcc60c8dddc5b07a68c57b0388c56630fac5645368c55af30fc4fea445c4fdb38dc4c0b386c4c03351c49d38e0c48ff11fc463a28ac45eb25bc45af3f8c43c113fc42f0bcac4191416c3eb74b2c3aa903fc39cb30ec39ac4cfc38e0f10c3827e3cc36f451bc3527518c32b360ac3252b22c30aada4c2fd3dacc2de5932c2d93a41c2af99d9c286c8d3c27b7174c23db30dc230e4f2c21f0714c2054b3fc1f80666c1ee8d4fc1c961a3c1b3f57fc1a0515ac16ce0f6c16a46f8c15482d7c125d2d6c11d5e48c11c5c03c11245abc0f09b71c0e3b1fac0dc1efbc0aa3cdec0935a3dc0847af0c079ac11c06b9e3ac05ac253c02f808fc01d8b67
  | 8, 30 => 0xcd75390ecd4a4fb1cd436ac5cd3d5fe9cd2789eecd1d6019cd1415ffcd087d4bcce5f08accb9e917cc4396ddcc08f40dcbf8a2e1cbe2d3c9cbc2a3a1cba909a1cb99df01cb8cce58cb8716f1cb5a3593cb46df85cb4641d3cb299f2bcb1d1102cb073cb5caf648decabe43ddcabc50b7cabbcb9fcab4e5a5caada87dca6eced6ca49199cca3b241dca3065f7ca2d75ceca2a9060ca2692a2c9dfb2e7c9707808c9638350c9552c92c9360d9ec925db3cc9192cbcc9136fe6c906948ec8d9bebac8b0f236c873acaac8589bffc853e5a1c8266f48c821bc14c8216a68c7f1fb18c78caa16c77ca7b8c7717c37c76277c6c6f87959c6acdad6c6876eb7c655b117
  | 8, 31 => 0xd2bfc62bd2b49a40d297a6bfd2957c13d292fa8ed292aaccd2782d4ed2627724d25dfc7ed251b4dbd250d5e9d248e71ed216028ed20f6f19d201cf7dd1d11f54d1ba45b6d19d47d6d18f8884d179ec81d1612615d15a1cd3d120087bd1187107d0fc2988d0e38e69d0de8914d0d46f69d0b009d4d0906a7bd060a493d02833bad02173b6d019f26fd0149a6cd0115d1dcfe117bdcfa3a6cdcf9db4bfcf8ef6decf885b57cf5c1a9ccf1a7f1dcf14d5c7cf13a3b0cf1008b0cf022817cf007eb0cee9d332cecb9c12cebf862ccebf19e7ce5a9233ce5011d0ce279ad2ce0f3a6ecdfb57abcdf9bb3acdf661cecde4a846cd85c268cd821064cd7f0678cd7b0833
  | 8, 32 => 0xd84a436ed8377de2d7b151a2d779a1c4d74b9fccd74b809ed74736cbd7444a92d72fe212d7240ad2d716bd2ed6be6fc7d6aa6eaed684a8b0d66e0bacd665caf9d646dcf0d61c71efd61ae3e1d5f7c8b6d5f64895d5e9e041d5d98ec5d5d0e384d5c93f75d5c5771ed5b911dad5877ebed53c4ed7d520b993d50dcc4dd50a89e2d4ff12ccd4d4a3d8d4b8318ed48f516fd47590c9d46f8d0cd4684ed9d45e2d2fd45cf682d4561955d4462e04d4421a07d43af8f9d43026a8d42ce9ffd42a28ded412acfbd40a4befd4099ffbd3dcc273d392691ad376998ad3757ad8d353631ad34c1955d3314058d3219953d30a9127d30056fbd2fca62fd2f4a8c9d2cc32a8
  | 8, 33 => 0xde84e169de80aaecddfea946ddcd7784ddcd454dddbc968addaf7a56ddacd089dda4147cdd9828d1dd903f2ddd6a7a0edd5a47d3dd4f5abadd192e7bdd10b51bdcf73f93dcb2adfcdcad961cdca13a71dc8b9ed2dc4d09d1dbef145fdbec409fdbea86cadbe8a736dbdb6929dba4fac5db9bee85db8d9808db0e21f3daf360e9dadab771daca9d51dac556fbdab96fffdaa8bf8eda8c0bdeda80e976da764498da73fdf8da640c66da617675da300aefda1e768cda1a1ec9da0ff138d9fbaf26d9ec5e55d9e97b40d9e2ea0ad9abd5f2d9a23ab0d9a0e1bbd98e0520d97c501ad97a934ad965130cd9575674d954c818d940578ad8d5463ed8a8d875d89fc7a5
  | 8, 34 => 0xe584a7ebe57a3c07e5766501e5140c2ce50239f7e4e50ecae4ce69a6e4cb9d88e481c62de4687fbee4630e58e454e17ee443bf41e4375acce3f44825e3cf5adbe3a70bf5e39f7481e384e7f7e384c064e3749e8ee343e3e0e3156fe3e300b4c8e2f9f70de2a0f5e9e2794f29e2726f1de250396ee236625ee230801be22f8718e22b46d4e224b839e1ad3442e1a888a2e15e37fae12d18e8e1068b0ae0ed4cfee0c10e8fe0973b2be094e754e08f7743e0804a13e060e5b6e05e07a1e051a551e04b7191e00e5cfedffc3c88dfed344bdfd53d1edfb6235adf995cf2df90964bdf88b310df6a6549df4b495ddf38e751df1eb11bdf0e1470ded618d7ded2f66a
  | 8, 35 => 0xebeeea6cebba3469ebaba859eb75aa67eb728879eb44adb7eb05f090eaff4b8feabfdbbdeab0a6adea706860ea6f3065ea6ca943ea1bb46fe9e3fb33e9e24d28e9d2a346e9b964e7e9b62798e9ab0e4ce9981b97e97752cde96044b6e95df0e0e938fd4de937bf2ae92d25d2e922d62ce921f9d2e8f50f26e8ee74efe8e5381ee8df2583e8c118a6e8bd07dfe889a228e86450a7e857e6fee8513719e8269716e80e8238e8024d78e7dbb767e7c35251e7bc7366e784d58ee755239ee738e5e1e7261b4ae718f3c1e70d682be6f69086e6dbec66e6b14935e69eed37e67e7d9fe64edc15e64e921fe6472b78e5ea386be5d3c32de5b76a24e5875a75e5853fbe
  | 8, 36 => 0xf19517eaf1855cdcf16f184ff12b4e36f1121bbaf0ef9a76f0edddc7f0e0d86cf0dd42dcf0c3f4d7f0b53a11f09fd5d7f09916ddf09436cef08ab4ddf085acc0f06b138ff01b9c96f0157bedf00faab4eff5a609efd65e34efc6b4fbef9b1310ef97b895ef8c59ccef6b9102ef602a22ef2d3b82ef283debeeefd385eeea6fedeec9ae02eec90903eeb41164eeb2bea7eeb14614eeaf545deeaea81feea6baaeee7db42aee782634ee617741ee4f3fc0ee22f1ffee1a5b44edeaf87feddfc374ed6f41ebed62a1c5ed51a0cbed4829f8ed37da80ed2df6c2ed130f58ed0fb6c7ecc81d2aecc3c39eec7361cfec58d15cec525c9cec27e535ec042052ebf6c5d9
  | 8, 37 => 0xf7aedcd5f798982cf78e877df76c1244f75f54d5f748def7f72cb833f7210c8cf6ea11d2f68c400ef67b2913f6565e55f62116ccf60fdacbf5fd93b4f5e120f3f5d5be86f5cae75af5bc1ccef5aced07f5a0e71cf57f7271f57f4b54f55efc3cf5435f11f536fb74f5368a2df5241dcbf4fcdcc7f4f80288f4f7b34ef4ea3e47f4bfaa73f4bc46daf494a606f44d8a09f43ba7c2f43a5afbf4322481f42f8c1cf425891bf4258202f418c873f3d01738f395d08af3745078f344c4e2f326fbfff32234f7f3074d8df300fd8bf2f360d7f2e91517f2dfad57f2bd344ff290e138f2855511f27a10b9f2721ab8f25579a9f252e424f23d26d4f20aeb3ef1c84ed0
  | 8, 38 => 0xfe96f858fe8f4654fe8b23ccfe869115fe82af2efe7dc953fe3b8565fe2ac979fe02d276fde28adcfda31b0afd4fe890fd0f5c5efce3434afce14301fcd550f1fcd25debfc9e8abbfc81fb80fc6e1a50fc50f335fc45c064fc3d2b12fc13b5fefc0ffeadfbdc7e0cfbc982b4fbbb8154fb648900fb4656e1fb2ae213faf30496fad57cc9facda5fdfaa18727fa9860f4fa8d77a8fa69248bfa62bae1fa45b17efa1c252efa0df23af9cf5244f9afe6dbf9acc583f99ff73bf9946ba5f9924805f9794782f96d1a8bf93eef67f8ce2ef2f8c54f65f8a99146f8a684c2f8a4a39ff886cad6f87487bef8536250f813a38bf80c4338f7ff2973f7b972c9f7b88ba1
  | 8, 39 => 0xffbed829ff9af682ff9307a1ff8c308fff78327eff6e806cff544d06ff4f20a4ff42ae63ff2c24f0ff1b2f7cfef92981fef87e2afed229b9feb2a577
  | 9, 0 => 0x13ab5aa212afea60127e08431277236c126580f8120a6cec12034bf411f9607711aa665d1147512f113f09bd102bab530fd78a7a0ebc67fb0e703a800e65393f0e4252850dd52f760cf079e20cb7f9e60c9e75990c7b48040c0f84510ba542880b0609310afc833e0a944c7d0a7c280e0a7b81a90a6194db0a39e9750a311e9e09d68ccf09bf261d09b19a35092eec6b08ef3945085b85c80833f08108013f8707c4f17b072f7f9a0711a0aa06d230d806c2fbc306b05b56068a0226067efe5e0674480d05dedabf0576d51104b6598804a8654f034b3afc02e8416a029f3d0302364b0c02320f3201dbcf0801db85a700ddf2a300d5075b00a2ed080028e6e6
  | 9, 1 => 0x2b4e1fdd2ad9f8932a134ad929c14690299e18fb28c962742768b492267cf7162656a6052629e4ba2603f20d254a64ef25050bbd2500638c247054db245f8e492404345a233b13fa232c4b1422b2547922a83ace22800a9a222e065121a3d85e214de5612146ce7920e76f1520d44a15209f67771fa127401f598dcd1f1ecd9e1f17362a1e0386531dc5bdff1d2ad1231d0757211cca14431c429a3b1bfa5e071b840dc81b427a201a58fdec19e9d5f819cec2211935d7e5191da0511907f9a918d249fc18a4f36017db585f17beeb92176351df173b990e170559b116f31e5216d17ef216327dc015ecdf7b15b7fcdd1526407d1487308f1480c30914722333
  | 9, 2 => 0x3fbedfb43f5b22933e74f39a3e70b6583e1db4ca3d99bdd93d2f19f03ce4cc763bef7fd43be9bda23bcf720f3b8d1b9e3b20fb1d3aea5bdc3ac240543ab903833ab2f0e83a5d6d8d3958a0f338fc484438e1339038c2027b38bbdbcc37ea860537c0aa7337b4ecbb378e462f3720d79136dd761936b8da2f360b263135d682b235c8138a35bf7ce53517af4534c5f95134ac1e7b34241de43420a59d3415ef49340a2dc333ac83ab3380ffa73261d37b31ce1ffe31aa4f80316461b030eda8cc30c34cd82f7ff2802f749ad82ee480802ecb0af82e96285a2e8161812ddbe40d2dc2dfc42dbc729b2d504eb02c82af0a2c54b4db2c1fd23d2b7606152b61d085
  | 9, 3 => 0x53af9a6d53a138d553294e9153064a7252af1d6a5288adbf5219998251e8ca4851bf7e8d51800ebb5146eedb512cdc41511cac565103223250db4ec850b08bd550a5f51e4fb656414f76e66f4f39edd34f23b3f54df918df4d7bc6a14cd521b84c976bcf4c7d4ff24c6c48434c197ce34beff0934be66abd4b8bd0864b79a6c14b68370a4ac2b99649b3ae9c4982a83a495d0464493fdda9489a603548812873486d07e247f1495e479eb2bf4732c7a147007dc246f9354b46ae797946ab6fb4460f73274585a5274518904744fac764447cc9884464ac9d43ff70dd43d55963428905764273a13c426ce24242178d9641e73915416b83fa40c60686404f1c0b
  | 9, 4 => 0x63c0dad36392453d632cf89862e4a82462afc58662877b24623d59bb61fde9e961b3379461aab76f6197dc476169ebdc615fcb7161586c7561437d3a610e9a9c610539fb60de9ed76065e91a600ff45b5fc8c0f25faa0f485f758b795f32171b5ec4e5225e8c5ad65e76f40d5e1eb8b15e10b92b5dd176995d3c4ef45ce76ccd5cd9d4965ccc07455c0c4ff75c09abb45b642e405b5de9415b104e755adb6bd75abc8ed059f2f1e859abfaa35995922d5913172258bc5bc658b6439758afec95587cebf4586cdc5d5843cc145829b97a581c4e6f5709eed65677e95655eec6f455e31dcd550f72be54faa4b654f5f61854f324d1545527425401933953bac46c
  | 9, 5 => 0x71246430710483e870c988ba70c1f146709f29e0707317f8702113af700834af6ffad12e6ff842d26fd30a5a6efb5b9c6ed6db286e9f6f316e6a8c936def1a866de8f1dd6db13d6a6da7df5b6d24b2e96cb8407e6c78d0ac6c259e326c077a0e6bdfc9916ba28d866ba066106b5c9d9f6b54d7926aad1ab56a629c2a6a0a2c0869ccab8169c5140d69a020e969982383699123f16990f2506905f1de68f1dad068eb74dc68b014cd683a42c967fd978d67c3833567bbebc1669917df668492776656b49665a9e55465a3f96a658d4dec650d0185650cbb0564fe0ced64e7d07864d81ee76486d2e864258b1e64092e5d63edca6b63e43bc363e0daa363d5964c
  | 9, 6 => 0x7e439ce07dc503057dc14f977db75c1f7d71592d7d0fb15e7cf8daf97cabf9857c9ce0757c7bfde17c5139427c0d3f887be6454e7be224367bad41987b71e4607b6dd1c67b5706cb7b4f81ea7b1a9f4c7b0689127b0410d47a915ed17a75bc687a741d907a72d5957a6767ee7a4a86af7a42ef3b7a27f81c79ded0d179d4c5a279a5093b799d71c7792beeea78bbf1df789c2ad67801612177e6dbea77dfc55977a9c1b976f5200b76a1024075fbfdc075ae762f75a33844759d1f7e759d1920757993917546e97a74e5cf167433b9e7740bd91373f509d673f2d57473d65445739aba4d737740577374bfbf731cf74a723112c271d394d5718b954e716e180b
  | 9, 7 => 0x8bd5dd3d8ba0fa9f8b4f4d1d8af104c38abc432d8a9186828a5b20f58a4aabf08a31c0758a0f11bd895fa7d7891d8b7388f05b9888e1b3ce88abd623888b5770887fc317878f7c0086aee92a86979b858679d8ee863e8dca85d45b7a85629b1285573ec7855611828552cf1784d0837784c56d7284bdd5fe848e73398487b30c84833e2e84526fe4840c8e9783f51b8583eba4b28379858d8378db1a834f9e118300da2d82bd2cd382912c538262ca9e82275db881bb008381a96b4a81825f16815d8ac98137bedb80f84f0980dce1a280a51c8f80761e00805cdfa18059a2527fd0a08c7f4d59737f3218677f2f86cc7f07cb617efd35c97e66cd0b7e5a618e
  | 9, 8 => 0x9a1ae87b99f3538199e605dd99ac6d4999a889eb9980045f9953237f9944ebcf993d545b98a02c339856c76d984cbd8b980b97869808734f97d6b4e89774bfd2973ed5bb971576b39690db3e966ff93f964c4d8f95cf9faa95beaa369528a69194f4e1e293ef512a93e7b9b693c5d46693c248b293ba6e8c93b2d7189357cf1392e93b1e92e0a5cc927494e2926cfd6e923b2858912b77e290f4bfb19087ed36904481bd8fc230028ed83cbc8e7002488e348ba58e32bf488e158a828e1197198dec59b18d9478be8d8d8c8c8d61daae8cf9d90f8cf5db518ce80f188cc56b798cb9dfe38c723bd18c545b9b8c32cbff8bfd45d98bf3a3308befe8d58bdf9985
  | 9, 9 => 0xa80ac0dea7d6ccb2a7be2d6aa7b45779a7325707a7024aefa6fd7469a6def6c5a6c36e48a69ea38aa669c0eca64c1e71a6132c8fa5b79abfa5743e0ea54897d8a523e742a47f68c5a47ea171a477d151a437ec8aa3bc95ada390573ea38f0294a34f92c2a2fc6048a2ef80a5a28609e4a2856c09a249709ba1dd5d1fa1905d76a11c5befa0cdf1f5a07cc436a066b876a021173aa01ea3699fe9c0cb9fdffdca9fc89ce69f7083209f0fb9b49ea3e7219e7fec509e6b37349dac62129d99e6009d88b8ae9d6503629d61322b9d5b8c8f9d5b548d9d4346a79cbba7049c9dc9339c94d7af9c702a6a9c6b79419c65f4d89c1f29b89b892cab9b8332a39af246f3
  | 9, 10 => 0xb7683c53b72ebb25b6e81122b6c6f64cb6b32e84b681ee9cb60fdbd3b5d0463ab56d54dab5582d9eb54ee1f2b5416367b4c19312b4a5a064b3ace74fb382bb9bb36f1e86b359fd8cb30007c2b2eae545b295fdaab1db0aecb1b9b89cb1835a13b0dcd237b0ba412eb0aebb04b0855e90afc973cdaf9765d9af3f84e6aed36901aec60e88ae29fd9bae13f666add2a1dcad2b887facca40b5ac87f1acac857047ac77cf1bac508da9ac46759bac0707d9ac03c689abf43e2fabdbde47abb7412cab618a65ab52f806ab0ab3ffaae29b29aaab0016aaaa1b96aa2703f5a9e83c70a9e30e3aa9dff4fea9dcb0daa9167427a8cc9694a89baf21a854886da8482499
  | 9, 11 => 0xc749d4ecc6c9e3c3c6a6ae20c5abd254c576efb6c546c45ec5239a4bc4fea445c4d8b6efc4c3a943c4a18a62c431160cc401c7bcc3cac511c3c55885c3bd1dcbc31a71ffc3005f78c2d407efc2838668c25b793ec21dd314c1cbcecbc1c7c6d9c1a17268c14a58c9c0b1d38bc0847af0c07263b9c0722be1c01f313fbfb875e4bf51442fbf203be4beabc6bbbd1587e2bceb6dddbccd30b3bc6e877dbc3dabc7bb9c2f88bb949814bb926cffbb73ec4ebb20f5dbbacef192ba7e2584ba5dd02cba0e3229b9fa876cb9b852b8b94a71c2b9274161b91e934cb917cd8fb90d1ed2b8df237ab8c5c946b8a4f44eb88bf100b87c35b6b7f3667ab7c26ea2b784314f
  | 9, 12 => 0xd9ce1a0cd958354cd8f60eaad8c12c0cd8bf007fd8b7690bd8a178c2d8671f8cd86398a7d859a446d844d6e2d77b5262d76b586dd7575791d6d9413cd67b3e93d63be9efd619b7ccd5c7b383d5a17579d5933683d548069cd4fbf805d4324ea5d4255eacd4029aa7d3cdb809d355a870d2ef6187d2ba599fd287de5fd1747ff5d15cc70dd12c9509d12bc040d12428ccd0e7badcd0a58c92d05c516fd029e595cfdf608bcf7e615acf539ec1cedf3565ce4b81e8ce1a08b8cd75390ecd087d4bcc207784cb9ed109cb4cccc0cb016cf9caf95395cad798a1cacc134fcaa74f4cc9d952acc9cc2af2c9124c53c816dc4bc8056c20c7e3def8c7cb81c7c77828bd
  | 9, 13 => 0xebca39d2eb6e52dfeb55d4d8ea993629ea77234bea4731e0e9c1df5de9c11186e9bd9797e98b3448e9862645e9517716e7b46f4be704aecbe6dbec66e63fcae9e5b9764de5439b84e517bd04e50eb8e6e4f29f09e4f1973be4ee52bee4e1dd01e4bcb49de4b8fe11e49af9b4e499b796e492b242e46ec61de455582fe3df483ae3db12a0e3c8df3ce37f53d8e376daf3e2699555e1fb7875e1daa23be13524c7e0eefaa5e01c5c3cdffc3c88dff6d8e6df995cf2df7e4a35df56bf14deea97d0de94ef80de8ea551de6e8c22de4ba94fde2301cddd9f0674dd5f96a2dd5b127fdd0c6428dcdb46dbdb9571fcdb1f1e4fdb1011a3dad65516dacb3bb8d9d8a0c6
  | 9, 14 => 0xfdae81a5fcfd74c7fce40bcffcabf12afc959272fc481500fbdf11d5fbd7cab9fbb7c077fbaf7905fba2978cfb7f6cb6fb4a8a18faea3f8cfa9c1a9bfa497c82fa3b72c5fa04b06ef9ceeba5f9c879c4f995f551f96c2465f9305a69f8264abbf6b1a46cf6419bebf5d3b31ff5d284e5f5ac3368f5a49bf4f589f083f581aed6f50052a3f4ea3e47f4a87c20f49bda99f4248038f3f7ad9df3481209f2c7170bf2510bcaf1ebe716f1551f9cf0ff5471f0ca0198f0ba74d0f09436cef08bbb4af03c7df9ef463ff4ef115d56ee43f5cfee142498edffee25edf6b044ede3383aedcb83aced92bf7bed58b0b2ed4cb68ced407379ec72f9aeec5588feec02065c
  | 9, 15 => 0xffd6578fff56c83eff4ee851ff26a433fef6a1a8fdcbb131
  | 10, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fdec9a6b6d54d50f2c56e85b2c2f82f95b777c4cfac905a35aa83b7fa9222e770904481bd85e9baae7be7163e7b9511f56f9989646aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352eaf12402a92cbe42a8b3470227957f719d9378515d5932113753dcd12859ef012462f1e11f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x875000690140187041068404028744006841400874c0068c14008704106840400874c0068c1402874c0068c1400874400684140187041068404010000000000003874c0068c140287440068414018704106840401874400684140087041068404007841a310c54028744006841402870410684040287440068414008704106840400874c0068c14027841a411054017841a310c540087500069014018744006841402870410684040200000000000037841a310c54027841a310c540087440068414028704106840402874c0068c1402
  | 6, 1 => 0x7841a310c54028744006841402
  | 7, 0 => 0x661515301000dc654413020000e60455302000000000000100016008063000000046406204000000181220400041610c130200000000000040000000002103001810590530100104105053010000000006103001d4104063020000004806204001c14101630100040460413010019c304163000011d068c1302001c1310163020000046041204000001040620400041610c13000001e46041301000063604130200016008063000000000000003000066045530100000000000010010006901301001d41040e3000000665041300
  | 7, 1 => 0x1d51600e300000dc104c130000000605042040000236041302001d546006301000c0304063020009d068c1300000163040e3020001a310c530000002310c53020000010440204000dd06841300000d9360063020001600806302001d430402302000000000000400058164023020009d06841300001d506841301000066045530000002104163000000000000005001d4404063010000000000004001d5360063000009d0684130100002310c53000004006841301000d93600630000002614d5300000020580e302001d506901301
  | 7, 2 => 0x1d930406302001d5068c1302000004041220400016008063000000000055103001d4604c4302001d51600e3020000000016103001d41040e3000009d06841301000190600630200006614d5300000060580e3020019436041302001c13100630200040104163020001600806300001d81040e302000dc10416302001d51600e3000000010440204001d53040e30200000000000020001a4110530100000008122040001d160023020011d068413010001640101301000000000000300000000061030001e604c43020004046041301
  | 7, 3 => 0x1e6050430100041068403020000000002103000406504130000002310c53000005d060063020001e604c4302000d9360063000011d068413010001e3604130000181038c5302000004604120400000000000030019c40416301001d51600e302000000000000300016008063010000636041302000000000610300194300c130200000464062040004106840300001d43040e302001d4104123010000000000005001d4304063020000000000003001d5404123010000000000003000000081220400006104163000019c30416300
  | 7, 4 => 0x1d506841300000dd0690130100040360413000001265041301000d836402302001d4604c4300001c131016302000004604120400194300c1300000dd0684130100000018122040004065441302001d51600e300000000000210300000008062040011d0684130000000000000000004006841300001d4364063000009d068c130000002411053010011946006301001d93100230200000000000040009d0684130000002404063010004100812301000000000000400016300c13020000000000005000c4104c53000000000002104
  | 7, 5 => 0x1d4104c1302000000000000100000000021040000010041204000004600620400000000141030001636041302001d4464413010000610412301000c0068c1302000000001610300181310c530200000000061030000000000004001d50684130200041038403020000000002103000403604130000000009042040000000014103000410684030000181038c5300001d4104023020018410501301001d43040e302001d516012301001d410402302000004050020400000000000040004006841302000c5310163000001d36002302
  | 7, 6 => 0x4140101301000020580e3000019436041300001d5360063000004010416300001d4104063020000e00806302001d81040e300001d410406302000004640620400000000061030009d0684130200181049053010000016500204000dc10402302000410684030100040650413000000000000001000c5310163020000041504204000000000210400016404023010011d068c1302000dd068413010000e008063000000000014103000dc104023000019c104163020000060504204000410684030000040360413020000000000000
  | 7, 7 => 0x19440101301000164040630100041058123010005816402302000000000000300041605043010011d068c1300000c0304063020001a310c53020019536041302000c5310163000000636041300000dd06841302000000000000300000000000050000060504204001d430402302001d446406301001d4604c4300000410080e30000194300c1300001c14604130100040364413020000000002103001d81040e302001d53600630200181310c5300000dd0684130000041610c1302001d43640630000040650413010000001904204
  | 7, 8 => 0x16008063020000e00806300001d41040e30200000000061030000000000000000dc10402300000000000000300000000061030011d06841302000410384030200040650413010000000000004000060580e30000000104122040018141105301000020580e300000126045530100041610c130000194105013010000000000003001d4104023020001e604c43020000e650413000011d068c13020010541016301000401041630200006360413020000000000005000004604120400041068403010000000006104001d460504301
  | 7, 9 => 0xd9360063020000e60455300000c03040630200000000000050009d0684130000000000000050000000055103001d44041230100000000000020019436041300000000080620400040104163000001200806301001d81040e3000000000000005000001650020400195049053010011c1040230100000000000000019c10416302001d430406302000c030406300000001601220400006104023020000000002103001d436441300000061040e30000019060063020019c30416302001d4304023000004036441300001d5068c1302
  | 7, 10 => 0x1d9310023020000000006103000d836441302001d5068c130000041300c130000000000000030000636041300000404644130100041610c1302000000001410300000000000010000000000001000060580e300000000000610300194460413010000000000004001d4604c430200040104163010010006901301001c131006300001d51600e30200016300c130200006650413020011c65441301001d810412301000dc104163000000000000003000020580e30200002310c53020000000000000001d51600e30200000068c1202
  | 7, 11 => 0x11d06841302000021041630200040068413020000000000004000410580e300000dc1041630200041604c430000000401012040001d1600230100000000161030019541105301000d836402302000020580e3000019c104163020019c30416302001d5068c130200195038c530000000000000050000646041301001c1360413000000000000002000020580e300000024604130100041404403010001e604c4300001d51600e30200195300c1302001d430406300001d4604c530200000000000050000000000004001c131006302
  | 7, 12 => 0x10041204001d4604c53000004036041302001d44040230100040654413010000000014103001d560504301000d836441300000410684030200040650413000000230406302000c0614c1302000c0068c1302000dc104c1302000c03040630000194104c1300001d5068413020000205812301001d430402300001944604130100184614c130000194300c13020004010416301001d5604c43020000000000003001d810412301000060580e3020004106840300001d410440300001d43040e302001954010130100016300c1300
  | 7, 13 => 0x11c1041630100184104c1302001d436406302001d5068c130000006104163020009d06841302000000000210300000000000030000000006104000410384030000195310c53000005d0600630100016300c130200000000161030000000806204000060580e300001c131006300001d410402300001d506841302000dc104163000004065041302000000000000000006460413010000000000005001004040630100000000000010001240402301000000001610300000000000030000000000004001c131016300000dc60455302
  | 7, 14 => 0xc4104c5302000dd06841302001d4404063010000000000001000c53101630200000000021030001e36041302001c131016302001d460505301001d536006302001d506901301000dc10440300000c0614c1300001d4604c4302001d4605043010019c1041630000194300c13020004065441300001c1154023020019c40416301001184644130100194614c13020000001802204000dc65441300000410384030200000008062040000000000001001d4604c430200006058123010000000000005001d430406300001c141006301
  | 7, 15 => 0x401041630000000000061030000e008063020000000000004001d81040e300001d506841302001c1310163000010061501301000dd054023020000000000003000dd06901301000dc1040230200016460413010000000016103000164010130100000104402040001d160023000011d0684130200041610c13000004006841302000000480620400000000000030000000000005001d410406300000023604130000016304023020000000000001000d93040230000016300c13000001a310c5302001d4615013010001240406301
  | 7, 16 => 0x1d430402302001d41040230100058164023020001e604c4300000556540630000000000000040011d054023010019436041302000401041630200000000061030004103840300001d81040e302001d460504301001c14101630100000404022040004036041302000000000610300000460412040019c30416302001d4604c4302001d410402300000581640230000195460413010000010440204001c1310063020001600806302001d41040e3020000660455302001943604130000041610c1302001d41040e30200194614c1300
  | 7, 17 => 0x40406204000d9650413020001906006302001d51600e3020000000000005001d410406300001c131002302000000001610300000000061030019c1041630100195360413000000000000005001d53040630200019060063000000636041302001946150130100000000000040001e604c4302000000000210300016404123010005d06006300001c53040230200002310c53020009d068413020019c1041630000000100412040000000000005000d9360063020004104840301000000000000500006360413000001630406302
  | 7, 18 => 0x40500204001d9310023000005816402300000c0068c130200194401013010011d06841300000c030406302000004110520400006604c5302001c5304023000011d068c1302001d43040230200041611013010000000002103000000000210300041048403010000000016103001d536006302001d43040e302001c131016302001d430406302001d410406301000410080e302001d410402301001d540406301001d51600e300000020580e30200041610c1300001d940406301000dd068413020000006841200001c141002301
  | 7, 19 => 0xd8364023020000046041204001d5068c1302001d436441302000061040e30200006650413010001e60504301001d43040e3000011d06841300000060580e30200040650413020000000000003000400684130000000000000040004065041302001c1310063020000660504301000d965041300000dc104163020004130440302000d83640230000006604c4302001d9310023020005816402301000000000210300000000000020001e604c430000041068403020000e650413020019c1041630100006104023010001636041300
  | 7, 20 => 0x403604130200016300c130200181058c5302000c53101630200000411052040000000000001001196504130100000000000050000006841202001d51600e300000c0068c1302001d4604c430200194300c13020011c6045530100041610c130200019060063010004036041300000000005510300000000000050001d4600230100006604c5300001d4364063020011d06841302000c0068c1300001d4304063020004006841302000416110130100000000000020000006901201001d506841300001c5404023010001906006300
  | 7, 21 => 0x4103840300001d536006300001c115402301001c13101630200000100412040009d068413020001e604c4302001c1410163010011c10501301001c136041302001d410402300000004010120400000000000020000660505301001c131016302001c1410063010000046440204001d9310023000000000014103001c131006302001d516012301000021041630100000000000030000041504204001d41050130100041300c13020000000002103000000000000500000000021030000e3040230200000068412010011d068c1300
  | 7, 22 => 0x11846402301001d81040e3020000000006103000000000000300181058c53000019c104163000000000006104000000081220400006104023000004103840302001d43040e3000000000006103000000001610300041068403020001a310c530000000000000040004006841300000dd06841300001d4104023020019c30416302000410580e3020000e00806302000d836402300001d43640630200041604c4302001d9410023010001600806300000dc604553000000010402204000dc1040230200000008122040000046440204
  | 7, 23 => 0x1d5068413010004036041300001c115402300001004040630100000000000040019c10416302001d440402301001d440412301000004640620400000000000020000610416301000c0068c13000001a310c530200040650413020004006841301000dd068413020019436041302001d4614c13020000e30406302001d5068413000004010416302001943604130200194104c13020000261515301
  | 8, 0 => 0x580220000000000161030000010440200000004110520400000000000010000005802200000000000000300000038c520000000018d5200000001540620100000001051040000000806204000004041620100000009152010000041105201000006540220100000058062020000000000002000000640620000000615012010000001915201000000080e20200000310c52020000010402200000003604120200000464022010000065402200000003040e2020000005806200000000000610300000000021040000000000004
  | 8, 1 => 0x104c1202000001600e20200000008062010000040101201000000000000300000104162010000036402200000003100620200000360412000000006406202000000685520000000000000030000046041201000003640220200000615012010000000040104000000081220100000000021040000040101201000000000210300000654c0202000000000000300000000000030000010440202000000000000300000610d5200000000685520200000068412020000005806201000000380620200000018d52020000010440202
  | 8, 2 => 0x600e200000000580e2000000010440201000000000000300000654412010000000000003000000080620100000300c120200000018d520200000300c1200000000080620100000604c42000000000840202000003604120000000604c520000000310c5200000000580e200000000600620000000018d5200000001600e2020000065402200000000000000400000104402000000046406201000003640620200000310c5202000001040220200000360062000000005806201000000580e2000000005806200000000080e200
  | 8, 3 => 0x61030000000000000000000000000400000038d520200000610c12020000000002104000004604120100000600d5200000000685520200000000000030000003806200000004041620100000310c5200000000380620200000404062010000065041200000000010410400000000000040000036041200000001044020200000604c4200000000080620000000038062000000061515201000003101620200000611152010000065406201000000000000100000068c5200000000384020000000401012010000000000002
  | 8, 4 => 0x610400000000000030000005806202000000000210300000068c520200000000000050000001840202000003100220000000008d520000000605042010000000000000000004110520100000360412020000006006201000000380220000000058c52000000065402201000001045520100000360412000000000041104000000000000300000360412020000000000003000004600620100000068402010000000000002000000001610300000404122010000005806200000001044020200000654412010000003806200
  | 8, 5 => 0x30000060115201000001640220400000360412020000004806201000000480620400000000000040000005802202000000581220100000600552020000000100104000000000000300000000061040000065041202000000550120100000038062020000016402200000000000610300000104d52000000003806202000000000000300000605042010000003806200000001040e20200000038402020000005812201000000600e20200000000000040000010440202000004604120400000000000030000004905201
  | 8, 6 => 0x580220200000604c420200000000061040000000040104000001040e20000000304022020000015402200000000091520100000019152010000000000000000000590520100000164c0200000001540e202000000380620200000604d52020000010406200000000000000400000300162000000010440202000000580e200000000640620200000008062000000005812201000000080e202000000080620100000300c120200000604c420000000038402020000000006104000000580e2000000065406200000003040e202
  | 8, 7 => 0x1040e200000000480620100000068d520000000104402040000005806200000000000210300000000000030000060505201000004041220100000104c12000000000006103000004000220400000604c520200000058022020000016402201000000580e2020000000000003000001044020100000310d5200000003040e2000000005802202000000000610400000008062020000003802202000000080e2000000065406202000003000220200000164c02000000010440202000004604120100000604c42020000005806200
  | 8, 8 => 0x654c4200000000540220100000360062000000010440201000000000610400000104c0202000000600e202000001040e2020000015402202000000184020200000600d520200000000061040000000000003000000080e2000000010406202000000000000400000650c1202000000000000200000300c120000000000121040000030416202000003640620000000164c0202000000640620100000038c52000000010402202000000000000300000000000050000030002202000004100220100000300162020000040016201
  | 8, 9 => 0x2000000080e2020000046002201000000004110400000064062000000065406202000000004010400000008062040000000000001000000080e202000003640220000000104c1202000000580e202000000000210400000600c5200000000000210400000068d5202000001044020000000610c12000000000000003000006051520100000310d5202000000000000500000008122010000010412204000004050520100000604c4202000001044020200000300c1200000006544120000000000000020000005402202
  | 8, 10 => 0x580620200000104c420200000008c5200000006540620200000654c420200000000551030000016415201000000000000300000460412010000000000003000003100620000000018d52000000003806200000004010120400000310c5200000000580220100000604c42020000010440200000000080e202000001601520200000164c02020000006815202000003101620200000300c120200000008062000000016402200000006005520100000300c12000000004806201000000000610400000000000050000000000004
  | 8, 11 => 0x580e200000000580e2020000000000004000004110520100000104402000000000000003000000000210400000064062010000000000003000000580e200000000540e20200000058062020000003806200000000685520000000000000030000004806204000003640620000000364022020000060455202000003640220200000604c420000000300c1202000001044020100000008062020000005802201000003040e200000006504120200000610c120200000000021040000005802201000000080e2020000000012104
  | 8, 12 => 0x164c0200000000584020200000000000040000000100104000000384020000000604552020000000000000000000600e20000000068c1202000000684120200000000000040000065101201000003040620200000154062000000036406202000001601220100000019152010000000000004000001541220100000000061040000000012104000004010120100000008c520200000008062000000065402200000001600e2020000036041200000001044020000000000000050000065406200000001601220100000604c4200
  | 8, 13 => 0x41104000000580e202000006050420400000000161030000006855201000000000000000000038062020000006855200000001640220200000400062040000006012204000000580e200000001600e200000000081220100000060062040000000006103000000540e200000000001210400000604c42020000000000004000000001210400000604c420200000058062020000065402200000000080e20200000000000030000003806202000000380620000000604c420000000300062020000000012104000003040e202
  | 8, 14 => 0x580e202000000000000300000048402010000010416200000001540620200000600d520000000038062000000005802200000001540e2000000046041201000006540220200000604c42020000000000002000000000000100000104c120000000058022010000000006104000000480220400000000000000000010406202000000581220100000000000000000060455201000004600220400000001011040000030006202000000010410400000410062010000010440202000000081220400000008062010000036041200
  | 8, 15 => 0x6103000000000000200000008d520000000038d5200000001600e2020000000806204000001640220000000000061040000000000003000000540e20200000614d52000000065440201000001540e2000000036406202000000480620100000000401040000004905201000000080e20200000310c520000000310c52020000016402202000001600220000000000000000000005406202000000484020100000000021040000005406201000000601220100000000000020000006012201000003604120200000310c5200
  | 8, 16 => 0x584020200000604d5202000003000220200000300c1202000000580e202000000081220100000310c52020000010416202000003600220200000008d5202000001040e20000000000000010000015402200000000080e2000000000000002000003604120200000008062020000003806202000000080e200000001040e20200000000000030000036041202000001540e202000000080620000000605042010000000000002000001641520000000654412000000036041202000003040e20200000000000030000003806202
  | 8, 17 => 0x610d52000000000000003000000580e202000000000210400000604d520200000000061040000036041202000000580620000000008c5202000000000000200000000000050000060455202000000000210400000054122010000065505201000000004010400000104c1200000001640220200000614d5202000000580620100000068152000000036402202000001044020000000600c520000000104552000000005806201000000380620200000310d5200000001044020100000104c120200000038c52000000031406200
  | 8, 18 => 0x300000154022010000016002202000000580e2000000000000003000001044020200000000000040000040002201000000004110400000654c42000000046041201000000080620000000314062020000006006200000001041220100000460062040000030402202000001540220100000000021040000036041202000000380220000000604c42000000005802200000000580e20000000300c1202000000480220100000068c1200000004640620100000300c12000000000806201000003040e2000000010402201
  | 8, 19 => 0x604c4202000000010410400000364062020000004806204000000000000100000650c12020000060515201000004100220400000104402020000005802202000000000000400000049152010000004806201000000000000500000300c1200000001050120100000000000040000036402200000000380620200000360022000000036440200000003644120200000008062000000031002202000004604120400000600c52020000041115201000006010520100000610c1200000003101620000000604c520200000038c5202
  | 8, 20 => 0x604c420200000604c4200000003041620200000611012010000065402200000000600e200000003040e2000000000006103000000080620000000058022000000065504201000004110520100000410022010000006006202000000000000400000068d5202000000000210300000058062000000000000004000003604120200000300c120200000000000030000000105104000000580e2000000046041201000000600e20200000000000030000046402201000000480620400000068c120200000038022020000040101201
  | 8, 21 => 0x80e20200000604c520000000068402020000000840202000000080620100000300c12020000000002103000000000000300000104c12020000000000000000001044020200000008d5200000003604120000000000000040000006406202000000000000300000000021040000005806202000000580e202000000580e20000000614d52000000010440200000001044020000000018d52000000030016202000000000000200000038062000000046402201000000000210300000300c120200000038402000000003806202
  | 8, 22 => 0x4000003000620200000000000040000000104104000000580e2000000010440204000003600220200000000000050000065041200000006540620200000018d52020000000000000000000581220100000008062020000015406200000000380620000000604c4200000000000000300000104162020000006855200000001040620200000001001040000016002202000006540220000000038062000000030016202000000640620000000410162010000000806202000004110520100000464402040000004840201
  | 8, 23 => 0x4000000000000000000405152010000000101104000000581220100000604c420200000008122010000036041200000001540e20200000104402020000004806201000000080e200000003604120000000000021030000036041200000000080e200000001600e20000000068402020000000000003000000540e200000000010110400000104402020000060504201000003600620000000104022000000000100104000004040220100000104022010000040412201000000000610300000000000050000000012104
  | 8, 24 => 0x654c02020000036006202000004010120400000000021030000000000000000000580e202000000480620100000064062010000030406202000001540620100000600d5200000000380620000000058062000000000840204000003044020200000104122010000065402201000004010120100000604c420200000048062010000000002103000000544120200000300c120200000068c5202000006540620000000310c520000000610d520200000654c520000000650c1202000000000210400000314062020000000006104
  | 8, 25 => 0x40412201000000080620100000610c120000000008c5202000004100620400000104062000000010402202000000000210300000008d5200000000580e202000000010410400000058c52000000016012201000001601520100000054122010000016402200000003100620200000614d5200000001050120100000604c4202000001040220100000310c5202000000000000300000060062020000000000001000001540620100000464062040000065402202000000000000400000654c420200000400062010000000000003
  | 8, 26 => 0x380620200000008d52020000060504201000000580220000000600c520000000058c5202000000600e20000000038c520000000104c1202000000080620100000160022020000000000003000004100620100000605042040000003806200000000000610300000604c42020000040101204000000000000400000000000030000000002104000000000000300000000000000000000002104000006504120000000008062000000000105104000006504120100000600d52020000003806202000000000000100000300c1202
  | 8, 27 => 0x68c120000000104c1202000000080e20200000310c52000000000000003000006045520200000310d520000000018d5200000006050420400000104c5202000000581220100000164022020000016500201000000080e200000000580e20200000000000030000036440200000000000000500000104402010000000000005000006050420100000300c1200000004110520400000104402010000015402200000000000000300000654402000000000000004000000000000300000604c420200000164022010000061515201
  | 8, 28 => 0x1601220400000000000030000004905201000006005520200000000000020000065041202000000080e20000000068412000000036041200000001600e20200000610c1202000004644020100000650412020000000000003000001044020100000000000040000000006104000000600620000000000000030000006406200000000080e200000000004010400000464062010000000000003000006504120100000058062010000000806202000000001210400000068c5202000000000210300000018402020000000006103
  | 8, 29 => 0x69012010000003806200000000000000300000000061040000010440200000006540220200000614c1202000000080e202000000080e202000000640620200000654c42000000004806201000000580e2020000036002200000003644020200000038062000000036402200000000080e20200000000000050000005802200000006544020200000604c4202000001040620000000404062010000000840200000000010510400000104062010000060105201000000010010400000310d520200000460412010000000002104
  | 8, 30 => 0x3640220200000300c12020000030016202000000580e202000000000210400000008c52000000004915201000000000000300000104062010000000006104000000580e200000000000610300000104402000000005806202000000580e200000001040220000000604c420200000008062010000006841202000000580220200000604c4200000000080620200000604c4200000000600620100000018402040000005802201000003604120200000001041040000000100104000000000000200000058062000000030402202
  | 8, 31 => 0x401040000005802201000006050420100000000000030000006406202000000600e202000000000000100000058c52020000000000004000006151520100000000000030000000806202000003604120000000000411040000060504201000000010010400000000000040000000000002000006540220200000314062020000000000000000000000000100000038d52020000010440202000001040620200000038d520000000018d5200000000000000300000164c0202000001541220100000000061040000000000002
  | 8, 32 => 0x3101620200000008122010000000000003000000080e202000000380620200000360412020000015406200000003604120200000038d52000000040101201000004001620100000018d52020000065402200000000000000300000058062000000065406202000003604120000000360412000000030416202000000580e2000000030406202000000081220100000310c5202000000000000100000068d5202000000581220100000604c420000000000000000000000000003000000000000300000064062020000005402202
  | 8, 33 => 0x410162010000010440202000001044020000000360412020000000016103000000000210400000000021030000065406200000001044020000000054c12020000005802200000000580e20200000038062000000005802201000004604120400000300c12000000065501201000000000610300000104402040000006855202000003040220200000000021040000003806202000001041620000000654022000000036041202000000600e200000000380620000000068152020000004802201000000580620000000038d5202
  | 8, 34 => 0x58402020000000040104000000001610300000654402010000000101104000000000000000000060122010000030406202000000080620000000008c5202000000004010400000614d520000000411052010000010440201000000600620100000000000030000003806202000000001210400000000000030000000100104000001550120100000000000020000003840202000001040e202000000600e202000000080620400000160152000000005802201000000184020000000604c520000000008062040000040101201
  | 8, 35 => 0x58022000000010416200000000480620400000404162010000010416201000003100220000000104022020000000104104000000491520100000604c42000000036440200000000000610400000314062000000065440200000001040e20000000300c120000000604c520200000000000030000005806202000000080e200000000000210400000000141030000000000000000000004110400000000061040000000002104000000081220100000654062020000005806202000000000000300000310c52000000000000002
  | 8, 36 => 0x69012010000036406202000000540220200000300c12000000006841200000000000000300000000000030000040101201000000540620200000304c520200000000000040000005806201000000000000100000614d5200000000684120200000310c520200000000000040000000006104000000080620100000300c12000000031002202000000000000000000364022000000016015200000000581220100000104c120000000604c4200000000000000500000001041040000000016103000000580e20000000068c1202
  | 8, 37 => 0x1601520200000104c120200000000000030000000012104000006111520100000058022020000004806201000000000000100000310d5202000000480620100000038062020000010416201000000000210400000038402020000000012104000000000000100000464402010000060455201000000000000400000000000040000036402200000006050420100000654402010000000016103000001040e202000001040220200000009052040000015402202000001540220000000300c120200000060062000000046041201
  | 8, 38 => 0x6045520100000068d5200000000080e2000000000806200000000000210400000000401040000065041202000000684120100000300c12020000065101201000000000210400000655002010000005806201000003640620000000610d520200000300c1202000000600620100000008122040000000000002000000000000000000058c520200000364022000000000006104000000000000400000310c5202000001600e200000000380620000000304062020000000000004000000000610400000104162020000016402200
  | 8, 39 => 0x65041202000006544020200000650c1202000001600e2020000031406202000000080e20200000604c420200000000000030000000000001000003600620200000360412000000036402202000000000000300000604c42000000006006202000001040220100000610c12020000036041202000000000000100000038d52000000036406202000000000000400000654c420200000464022010000000806200000000580620100000604d520200000000000010000065402200000006045520200000000000010000000040104
  | 8, 40 => 0x806201000000000210400000604d5202000000000000300000655042010000000006104000000380620000000000061040000000000002000000600620200000054022000000000006104000000580e2000000000000003000001044020100000000000010000000000000000006540620100000164022010000000002103000000580e20200000104d52020000005402200000000600620000000000000040000036406202000001600220200000105002010000000000001000000010510400000360412000000040402204
  | 8, 41 => 0x604d5200000000010110400000604552000000031006202000000580e2020000003806202000004645520100000000000040000016402200000004604120100000000000010000000105104000006510120100000008062010000046041201000000010410400000604c4202000000600e20000000058062000000003802202000003040e2020000005840200000001540e200000003100620000000000000010000004915201000001040620200000650c120000000604c420200000000000010000010440200000000080e200
  | 8, 42 => 0x1210400000058c520000000460412040000000006104000001540e2020000000104104000000000000400000164022000000010406202000004140620400000154062020000005806201000001540620000000604c52000000005806202000000080e200000001040e202000006540220200000650412010000010402200000004110520100000000000050000005406202000006540620000000600552010000010504201000003000220000000304162020000000806200000004010120100000058022000000000041104
  | 8, 43 => 0x6006200000000000000500000605052010000003806200000001044020200000364402020000031002200000000000000300000160022020000065406201000000000210300000000061040000030002202000000580220100000300c1202000000000210300000068412010000004806204000000000000300000000000000000036041200000000081220400000614d5200000001600e20000000160022000000036406202000001600e2020000060455200000000540e202000000000000300000054122010000000000002
  | 8, 44 => 0x65402202000000000000100000001011040000040406204000003600620200000000411040000005812201000001040220000000654402000000000000003000001600e20000000600c520000000000021030000005812201000000580e2020000065440200000006504120000000300c120000000160152000000016402202000006050420100000614d5202000000004010400000104062010000000806202000006050420100000650c1200000001044020100000300c12000000000002104000000000210300000610d5202
  | 8, 45 => 0x121040000000840200000004604120100000600d52020000005802200000000380620200000600c52020000000040104000000080e20000000038c5202000004600620100000058022000000000000004000000000610400000001041040000040402201000000000210400000300c1200000000081220100000054062000000031002202000000010110400000000021030000065402201000000001210400000310c5200000003041620200000310c52020000005406200000004640220400000060062020000006915201
  | 8, 46 => 0x40101204000000000000400000068402000000006006202000000001210400000604c4200000000380620000000104402000000060504201000004040220100000104062000000000806200000001044020100000048062010000006406201000003000620000000008d520200000068c12020000036002200000000000000500000058c5202000000010510400000000000020000036406200000003645520000000604c420200000048022010000016002200000001600e200000000080620000000310c52020000016015201
  | 8, 47 => 0x464062010000000806204000000580220100000068c52000000016012201000001600220200000008062020000031016200000000080620200000650c1202000001041620200000300c120000000000121040000065402202000004110520100000008062000000000105104000001640220100000000000030000000000003000000080e2000000000000003000001040220200000008402020000005802201000000090520100000104402010000000000005000000580e200000000000000100000160022020000016402202
  | 8, 48 => 0x610300000000061030000010440202000000380620200000000000030000015402202000000080e2020000000806202000000010510400000304d5202000000684020200000310062000000005802200000003000220000000008122010000010440202000004644120100000654412020000000006103000000000000300000038062000000030006202000000084020200000008062000000000000000000000000610300000654c0200000003040220200000310162020000036002202000000000210300000038d5200
  | 8, 49 => 0x10000036402200000003000220000000654c0202000000080e20200000104022000000000806201000000000000300000605042040000010455202000000010410400000650c120000000001011040000000000002000004040220100000460412010000000000003000000000000300000000061030000030402200000000000000300000104402020000000000000000004600220100000610c1202000001041620200000038d5202000001540e20000000000000030000010402200000000000610300000654c0202
  | 8, 50 => 0x64062020000003806200000001050120100000000021040000000000003000003040e20200000154122010000000000002000000580e200000001040220200000104402020000000012104000000380220000000104c02000000006006200000000690520100000604c42000000004806201000000000000000000064062020000036041200000006005520000000000401040000031006202000006504120200000008062000000000000005000000000610300000008c52000000000105104000000000000300000038c5202
  | 8, 51 => 0x4040620100000000161030000004802201000000000000000000001001040000031002200000000080620100000018d52020000010440202000006005520000000068c1200000001040e20000000650412000000040002201000000000610400000105012010000004806201000000380620000000160022010000010416201000000580220200000000000050000010406201000000004010400000068c52000000015412201000000184020000000000000020000010402204000000000000300000000000040000005806200
  | 8, 52 => 0x10000000806204000000000000100000000000030000000000000000000000000300000000000040000061101201000000580e2020000036402200000000640620000000304022000000005441201000000000000100000068c520200000104062020000001840202000000000210400000058062010000000812201000004140620100000068552020000000100104000006504120000000650c120000000104c4200000000640620000000655002010000000806200000000080e20000000000061040000040101201
  | 8, 53 => 0x154062020000003806202000000010010400000360022000000000000001000000080e20200000300162000000000000002000000580620000000038402020000030006200000001600e2020000006855201000000600e20200000000000030000041002201000001044020200000038d520000000008062020000001840202000006005520200000008062000000030406202000003604120200000064062020000000000005000000684020000000058022000000005402202000003644020000000008062000000005806201
  | 8, 54 => 0x1041220100000160022000000000002104000003644020200000304062000000000002104000000600e2000000000806202000000080620000000401012010000030402202000003640620200000104402040000065440202000001600220200000654412020000000840200000001600e2020000000000003000000380620200000104062000000065101201000000580e2000000000012104000001540220100000000021040000006406202000000000000000000164c020000000310c520000000104162000000006841200
  | 8, 55 => 0x16002201000000684020000000000161030000065406200000003140620000000654062010000010440200000000000210400000000061040000036041202000003604120000000605152010000000000003000003000620000000300c12000000003806202000001040620000000068d5200000003600220000000058022020000040406201000001044020000000000000030000003802202000000080620200000364022000000000040104000000580220000000054022000000016402200000001040e2000000040412201
  | 8, 56 => 0x36402202000000600e202000001040620400000411052010000000040104000000001610300000310c520200000008402010000000016103000000000000300000000401040000010505201000000580220200000008402010000010406202000000681520000000048402040000031016200000001600220400000000000010000041105201000004010120100000654022010000000000002000003600620200000164c0202000000080620000000154022000000006841202000000000000300000038062000000000016103
  | 8, 57 => 0x1040e2020000036002202000001640220100000154022020000000806202000004000620100000310c5200000003604120000000654c020000000651012010000046002201000000001610300000068d520200000654c0200000001044020000000000121040000000000003000003040220200000165002010000000012104000000080620200000058062020000005402202000000684120000000104122010000006006201000001600220100000000000040000000000001000000000000300000008062010000000905201
  | 8, 58 => 0x400000654c1202000000000000000000058022020000000000005000006540620000000104c12020000006815202000000000000400000601152010000010402200000000580220000000300022000000000016103000000000000000000310d520200000000061030000000806202000004604120100000104022020000006012201000006050420100000068402010000004806201000000080e202000001044020100000604c420000000310062000000000000002000006540620200000038c520200000300c1202
  | 8, 59 => 0x3040220000000058122010000041105201000000580220200000360412020000005806200000006550020100000054062020000000006104000001540e2000000005840200000000540220100000360412020000030016202000006540220100000038d520200000300c120200000000000030000000000003000000580e20000000304062000000000806202000000684020000000000401040000000006104000006540220000000008c5200000000480620100000000021040000041105204000000000000400000604c4200
  | 8, 60 => 0x610400000059052010000016002200000001044020000000008062020000004802204000003040620200000068c520000000008c520200000018402000000036406200000000000000100000310c52020000036441200000000580220000000000000000000000012104000001540620100000601152010000000006104000003640220200000104022010000040416201000000000210300000610c1202000000600e2020000000000003000000580220000000154c1202000004100620100000654c42020000000006104
  | 8, 61 => 0x58022000000005840202000000080e200000000580e2000000006406202000003041620200000650c1202000000580620000000310c520000000000000010000000000001000000080620400000000401040000060055200000000000000300000364062000000005806202000003101620200000650412000000016415202000000000000400000009152010000003806202000003100220200000058062000000000812204000000080620100000104162020000005406200000006504120200000000000040000003840200
  | 8, 62 => 0x1040220200000008402000000041406201000000080620200000104162000000006905201000003040220000000614d520200000018402010000000055103000000004010400000604c5202000000480620100000000000000000016500204000000580e2020000005806202000000380620200000018402010000000101104000003001620000000000000030000000041104000000691520100000154062000000006406200000006540620200000604c4202000003040e202000000580220200000104402020000006901201
  | 8, 63 => 0x104062000000060455200000003640620000000310c520000000054022000000000000003000000000000300000404162010000010440201000004010120100000654022010000015406202000006005520100000654062020000010440201000000600620000000650412010000036406202000006540220200000104c1200000003040620200000304162000000005802202000000580220000000360412020000000806200000000001210400000038c5200000000540620200000300c1200000001044020100000310c5200
  | 8, 64 => 0x580e20000000654c12020000000000001000001600e20200000104062000000005802201000000584020200000001041040000000000004000000540e2020000000806200000000000610300000300062000000005812201000000640620100000104402000000000000002000000000210400000058c520000000164c0200000001041220100000008122010000016012201000000600620200000604d52000000003806202000003001620000000164c02020000000840201000000580e20200000104162000000000000003
  | 8, 65 => 0x54412000000005806202000001601520200000068d520000000058022010000041105204000000540620100000360412020000000104104000001540220200000008062010000016002200000000000000300000300c1202000000540220000000600d5200000003600220200000310c5202000006050520100000000000040000031406200000000000000000000310c5202000004040220100000310c52000000036441202000000600e20000000000021040000005802200000000681520200000058062020000000806201
  | 8, 66 => 0x6406204000000580220200000001011040000000806201000001040620100000038022000000005812201000006110120100000008062000000006815200000001640220200000614d5202000003101620000000604c42000000016500201000000580620100000104022010000005806200000003600620000000310c5202000003040e202000000081220400000000121040000000000003000000000000400000605042010000005802202000004001620100000604d5202000003040620000000604552020000065406200
  | 8, 67 => 0x1600e2020000061515201000003100220200000038c52000000001915201000001044020200000411052010000006915201000003100620200000655012010000030416200000000000000500000654c420000000058022020000000000004000000080e200000000581220100000160022020000004806204000000540220100000160152020000000104104000000001210400000060122010000031406202000000080e200000006050420100000364152020000003802200000000580620000000604c52020000000000003
  | 8, 68 => 0x104402010000030406200000000001210400000008c520000000068152010000046440201000000684120000000000021030000000806200000000681520100000068552010000046006201000000380220200000600c520200000654c02000000041016201000000000210300000604c4202000000580620000000600c520200000000000030000000002104000000000000400000038c5202000001041620200000650c1202000003644020200000364062020000000000000000004040220100000058062000000065406201
  | 8, 69 => 0x300c120200000300c120000000008062020000000100104000001600e2000000000812201000000580e202000001044020000000464022010000046415201000000580220100000060062020000036402200000000580e200000001040e202000000580220200000058062020000005806200000006504120100000104c520000000614c1202000000081220100000068c1202000000000000400000058402000000001840200000000080620200000000000020000010440200000000001210400000300c12020000000000003
  | 8, 70 => 0x1540e20200000000000030000036006200000001540e2000000005840201000004040620100000104402010000036441200000000000610400000300c1202000000090520100000058062000000000000001000000540e2020000000002104000001044020000000615152010000030002200000000080e200000000580620100000000000040000040101204000000000000000000310c5200000001044020400000104c120200000008122010000000000002000000001210400000610d520000000018402010000000002104
  | 8, 71 => 0x1044020400000604c420200000610d52020000016002200000000000000500000008062000000030416202000001044020200000104402020000000000003000000001210400000600552020000010440200000000001210400000000000050000036406200000000580620100000059052010000005802202000001540620200000310c5200000000600620000000008062000000000000002000006540220000000008062000000005840201000001600220100000105152010000005406200000001040e2020000004905204
  | 8, 72 => 0x300c1200000000600e2000000000915201000000000000000000360062020000005802201000000684120200000360412000000005806202000000000610300000310c52000000010440202000000380620000000104162000000005802200000003001620000000604c5200000003604120000000058062020000010416202000003041620200000600d5200000000380620000000600552000000030402202000000000000300000104062010000016402202000000600e202000000480620400000300022020000040002201
  | 8, 73 => 0x4040620100000604d52000000041115201000000000000200000068c1202000004044020100000604552000000000000005000000000610400000068412000000010412201000000080e2020000000000003000003600620000000008d52020000031006202000003040220200000008d52000000046406201000000000000400000001051040000005806202000001540220100000058c5200000000380620000000310c5202000000600620200000000000040000065402202000000540620100000001041040000005802202
  | 8, 74 => 0x1044020000000411052010000010416201000000540e2000000000000003000000000000400000314062000000000041104000001600220200000058022000000000000000000004604120100000000061030000000000003000000540e20000000600d5202000000380620200000310022020000000000003000000000000500000164022000000000000002000004041220400000310c52000000030416200000000000210300000610c120000000104402010000000006104000001640220000000614d5200
  | 8, 75 => 0x80e20000000464412010000000806202000000480620100000360412000000031016202000000000610400000604552010000005806201000006550420100000008062000000005806202000004604120400000008d52020000000000004000000000000200000614c120000000048062010000006841201000000080620200000310c520200000604c52020000000000003000000001210400000000000050000046041201000006050420400000008d5200000004010120100000650c120200000160022000000003802200
  | 8, 76 => 0x360412000000060455200000001040e20000000310c5202000000000000200000000000030000041406201000001040e200000000080e20000000654062000000000006103000000000000100000310c52000000030006200000000380620000000310d520000000000021040000010440200000001040620200000048062010000003802200000000000210400000068d520000000038022020000000100104000000600620000000604c420000000310c52020000000006104000001640220200000364022020000060515201
  | 8, 77 => 0x300c1200000004110520400000300062020000060504201000000000610400000400062010000010440200000003600220200000000000040000003802202000000080e202000000080e200000000580620000000008062020000060505201000001600220200000000000040000000100104000000080620200000000021030000000002104000000584020000000058062020000000100104000001050120100000008402020000030416200000000080620200000310c5202000000000000400000160022010000010440200
  | 8, 78 => 0x68402020000036440202000000000000300000000021040000006406200000001044020200000654c0200000003040620200000058c52020000005840201000000580220200000654402020000004802201000000081220400000604c4202
  | 9, 0 => 0x1011010000000000001000000010410100000000551010000000055102000000000610200000000021040000000000004000000000610200000000021020000000002102000000004110000000000061010000000040102000000000210000000000000030000000000000000000005510000000000411010000000100101000000000210000000000d51000000000002101000000000000100000001001010000000000003000000005510200000000021000000000015100000000000e1020000000002101
  | 9, 1 => 0x61010000000006101000000000210200000000551000000000101101000000004010100000000c51020000000000003000000004110200000000d510000000000d510200000000d5100000000004110100000000000030000000006102000000000210100000000551020000000000004000000001210100000000061000000000012101000000000e10200000000c510000000001041010000000012101000000000000300000000000030000000000003000000000e100000000000210200000000000040000000105104
  | 9, 2 => 0x21000000000100104000000000e1020000000041101000000000000300000000021040000000040100000000000210400000000c4102000000001510000000000c01020000000040102000000000e100000000001510100000000000030000000100104000000000e102000000005510000000000c0102000000000e10000000000c410000000000061000000000002100000000000e100000000005510000000000d510200000000161000000000006100000000000610100000000c0102000000004010100000000c1100
  | 9, 3 => 0x2102000000010110100000000121010000000012101000000000e1020000000002102000000005510000000000c51000000000002102000000001510200000000161010000000002101000000000610200000001041040000000105101000000004010200000000000030000000002100000000000e1000000000000004000000000000000000001151010000000115101000000000610200000000121040000000104101000000000000100000000161020000000006102000000004110100000000c11020000000002102
  | 9, 4 => 0x41102000000005510200000000021010000000000003000000005510000000000000030000000015101000000000e10000000000000040000000002104000000000000400000000021010000000002102000000001510100000000c510200000000c010000000000551020000000041102000000000e1000000000002100000000001610100000000061010000000006104000000004010400000000000040000000002100000000010110100000000d51000000000016101000000000610100000000c11020000000000004
  | 9, 5 => 0x1041010000000105101000000000610200000000121040000000104101000000000e10000000000c110200000001051010000000000004000000000210000000001001010000000012101000000000000300000000c01000000000041102000000000000400000000551020000000000000000000000000200000000411040000000002100000000010010100000000d510000000000c4100000000000000300000000021020000000000002000000010010100000000000040000000002101000000001610000000000c4100
  | 9, 6 => 0x6100000000004010000000000000030000000002100000000005510000000000061010000000040101000000000e10200000001041010000000006104000000000610100000000000040000000055101000000004010100000000551010000000101104000000001510000000001041040000000000003000000000000000000000c0102000000000000400000000151020000000055101000000000000100000000021020000000000003000000000210000000000c410000000000061000000000040100000000000e100
  | 9, 7 => 0x3000000000000300000000d51000000000002102000000010010400000000c41000000000041101000000000000300000000c010200000000c0102000000000000300000000c0100000000011510100000000551000000000002100000000000000300000000021040000000002102000000000210200000000c5102000000000210000000000c010000000000000040000000015101000000000e100000000000e102000000000000300000000411000000000002100000000004110000000000c010000000000c4102
  | 9, 8 => 0x1000000000000300000000c410200000000061000000000040100000000000000400000000161000000000006100000000000e10000000000d5102000000010410400000000c1100000000010010100000000c41020000000105104000000001210100000000c41020000000002100000000000000300000000c41000000000115101000000000210100000000121010000000000003000000004110000000000c0102000000000610200000000c41000000000000003000000004010200000000121010000000041101
  | 9, 9 => 0xc110200000000c110000000000061040000000016101000000000610100000000401040000000006102000000000610200000000c0100000000000610000000000401020000000101101000000000000200000000401020000000016101000000000610100000000401000000000105101000000001510000000001041010000000101101000000000210000000000411020000000002102000000010110100000000d51000000000006100000000000210000000000d5102000000004010000000000551000000000040104
  | 9, 10 => 0xc010200000000c0100000000000e10200000000000000000000115101000000000610100000000000010000000041100000000004010100000000c4100000000001510100000000000000000000002102000000000210000000000151010000000041100000000000e1020000000000002000000000e1020000000006102000000001610000000000551020000000000000000000004010200000000061000000000002102000000000210200000000411000000000040102000000004110100000000000000000000000003
  | 9, 11 => 0x1210100000000c010200000000c410200000000c410000000000061010000000002101000000000210100000000411020000000002102000000010010100000000121040000000002102000000000000300000000161020000000006102000000000210100000000c01000000000000004000000004110400000000c110200000000411020000000041102000000004110000000001151010000000002100000000000e10000000000c51000000000115101000000004010000000000c510000000000151000000000041101
  | 9, 12 => 0x40102000000004010000000000000040000000000001000000000000400000000c4102000000000610000000000000030000000055100000000010410100000000c110000000000c010200000000161000000000015102000000005510100000000c51000000000006100000000000000400000000c410000000000c11000000000041101000000001510200000000021020000000000004000000001210100000000c0102000000010510100000000c51020000000006100000000010510100000000401000000000002102
  | 9, 13 => 0x5510000000000c4102000000004010000000000c11020000000015100000000010010100000000c41020000000041100000000000610400000000c0102000000000210400000000c410000000000d510200000000161020000000006102000000000e1020000000006102000000010110400000000161000000000006100000000000210100000000151000000000000004000000000210000000000c4102000000000210200000000c11020000000006102000000000610000000000c1102000000000210100000000c1100
  | 9, 14 => 0xc01000000000000003000000010410100000000061020000000041102000000000e10200000000c410200000000401020000000006101000000000e100000000005510200000000c010200000000000040000000101101000000000000200000000061020000000000004000000001510200000000151020000000040102000000001510000000000061010000000000001000000000210200000000401010000000012104000000001610200000000c51020000000040101000000000610200000000061000000000100104
  | 9, 15 => 0x161000000000006100000000000000300000000411010000000002100000000001210100000000c110000000000021020000000016100000000000610100000000c410200000000c11000000000012101000000004110000000000c5100000000001510100000000161020000000015101000000000210000000000c0100000000000610200000000c51000000000040102000000000000400000001041040000000016102000000000210100000000021040000000041102000000004110000000000021000000000015102
  | 9, 16 => 0x610200000000c110200000000c11000000000040102000000001510000000000411020000000055101000000001610000000000c510200000000061040000000041102000000000210000000000401040000000115101000000005510100000000c410200000000c41000000000006101000000010510400000000061020000000012104000000004010100000000c0100000000000e10000000000c5102000000004010200000000c51020000000041102000000001210100000000c510200000000c5100
  | 9, 17 => 0x161010000000055102000000000610100000000c1102000000000000000000000021000000000041104000000001510200000000151000000000101101000000000000400000000d510000000000161000000000041101000000000610000000000411020000000016101000000000610000000000c11000000000040100000000000e102000000000000100000000000020000000000003000000004110200000000161020000000016100000000010510100000000c41000000000006102000000000610000000000c1102
  | 9, 18 => 0x210000000000c410200000000151020000000055102000000011510100000000161020000000006102000000000e100000000000e1000000000015101000000000210100000000c110200000001151010000000000000000000000000400000000161020000000006101000000000610200000000151000000000041102000000000e10000000000061000000000041101000000004010000000000c5100000000001210400000000d510200000000c510000000000c110200000000c010000000000000030000000006102
  | 9, 19 => 0x15102000000000210200000000411000000000012101000000001610100000001011040000000006101000000000e1020000000002100000000001610200000000061020000000041100000000001210100000001011010000000015102000000000000200000000c110200000000c5102000000001210400000000c510000000000c010000000000000030000000006100000000000e102000000000e102000000000e100000000001510200000000c4100000000000000400000000d510000000000000010000000041100
  | 9, 20 => 0x100000000c510200000000000000000000000004000000000210200000000021020000000015101000000001610200000000d51000000000006102000000010110400000000061000000000002102000000001510200000000d510200000000c51020000000040100000000000210100000000c1102000000001210100000001051010000000000004000000000000300000000c0100000000000000400000000c0102000000000e100000000001210100000000c010000000000c510000000000000040000000006104
  | 9, 21 => 0x500000000c51020000000016100000000000000100000000061000000000041100000000001510000000000c410200000000c110000000000d510000000000000030000000000003000000001510000000001051040000000015100000000000e100000000000e1020000000000002000000004010200000000d5100000000005510100000000151020000000016102000000000000100000000c4102000000001610000000000c5102000000000610000000000c410000000000c110200000000c110000000000c0102
  | 9, 22 => 0x61020000000000004000000004010200000000c5102000000000e100000000005510000000000d51020000000015100000000000e102000000000e1000000000041102000000000000200000001001010000000100101000000000e10000000000061020000000000004000000000210100000000401020000000006100000000000000300000000d51020000000002101000000010510400000000d51020000000002101000000004010000000000d5100000000000610200000000d510000000001051010000000002101
  | 9, 23 => 0x30000000055100000000010110100000000161000000000006100000000000e10200000000c0100000000000610400000000411020000000115101000000005510100000000c1100000000000e1020000000041100000000004110000000000c010000000000021000000000055101000000000e10200000000021010000000000004000000010410100000001041010000000012101000000001210400000000c5100000000000e1020000000000003000000000e1020000000115101000000000e100000000000e100
  | 9, 24 => 0xc0100000000000000000000000d510200000000d51000000000101101000000000e1000000000055102000000001210400000000c1100000000010010400000000021000000000012101000000000e10200000000401010000000002104000000000610000000000c410000000000061010000000006101000000001510000000000401010000000000002000000000000400000000401010000000002102000000004110200000000d5100000000005510100000000121010000000041104000000000e10200000000c5100
  | 9, 25 => 0x4000000001510200000000161020000000006102000000000e102000000000e1000000000000002000000000e10000000000d510200000000c4100000000001510000000000c1102000000005510000000001151010000000002100000000010410400000000c5100000000004110100000000411010000000006100000000000000400000000d51000000000040100000000000e10200000000021040000000016102000000000610200000000021040000000002102000000000610000000000c110200000000c1100
  | 9, 26 => 0xd5102000000010110100000000c51000000000101101000000000e102000000004010000000000061000000000040100000000005510200000000411000000000006104000000000e1020000000000004000000000000400000000401040000000012101000000000e10000000000000040000000006104000000001510200000000000010000000055102000000005510200000000d51020000000055100000000000e100000000000000200000000c0102000000010410100000000d510200000001051010000000055100
  | 9, 27 => 0xc0100000000000e102000000000000500000000151010000000041104000000001510100000000d51020000000002100000000010010100000000c110200000000c51020000000000003000000000210100000000c410200000000000040000000002100000000000000400000000161010000000002100000000000610100000000551010000000016101000000000e10200000000401010000000006101000000000000300000000c510000000000c510000000000c5102000000011510100000000151020000000000005
  | 9, 28 => 0x6102000000000e1000000000002102000000001510000000000d51000000000002101000000000610000000000c410000000000d51000000000000003000000000e10200000000c1100000000000000400000001041010000000000003000000000210000000000021000000000016100000000000610000000000000040000000002101000000010010100000000d5100000000001210100000000c11000000000055100000000000e10000000000121040000000006101000000000210100000000411000000000012101
  | 9, 29 => 0xc410200000000551010000000055102000000000e1000000000100101000000000610000000000000020000000055101000000000e100000000000e1020000000040100000000001610000000000061000000000012101000000000e1000000000105101000000000610100000000c110000000000021020000000055100000000004010100000000061040000000000002000000010110400000000c01020000000015101000000010510100000000d510200000000551020000000055100000000000e1000000000105101
  | 9, 30 => 0xc510000000000551020000000000004000000004110000000000000040000000006100
  | 10, 0 => 0x40000000000000000000000000100000000000010000000000002000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000200000000000040000000000001000000000000200000000000020000000000002000000000000200000000000010000000000000000000000000200000000000000000000000000000000000000100000000000020000000000004000000000000200000000000020000000000000000000000000000000000000000000000000002
  | 10, 1 => 0x10000000000001000000000000000000000000040000000000002000000000000100000000000010000000000002000000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 10 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 10 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 10 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 274 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 274 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 595 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 595 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 194 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 192 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 194 → Z 9 i = true := (range_split (range_split (range_split z9_0 (range_split z9_16 z9_32)) (range_split z9_48 (range_split z9_64 z9_80))) (range_split (range_split z9_96 (range_split z9_112 z9_128)) (range_split (range_split z9_144 z9_160) (range_split z9_176 z9_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (22685572574616065893990268988752336191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97304__k12_aux

theorem PEqualNP.Outside.V_meta_97304__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685572574616065893990268988752336191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685572574616065893990268988752336191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97304__k12_aux.upper, PEqualNP.Outside.V_meta_97304__k12_aux.lower⟩
