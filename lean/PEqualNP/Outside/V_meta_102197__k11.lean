import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102197__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffa0a0aa0000000000000000000000ffffa0a0aa0000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000c0000000c000c00000000000ffffc000c0000000c000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffe0a0ea000000c000c00000000000ffffe0a0ea000000c000c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(25, 89), (29, 93), (37, 101), (45, 109), (48, 112), (49, 113), (52, 116), (53, 117), (56, 120), (57, 121), (60, 124), (61, 125), (69, 101), (73, 89), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 116), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124)]
def r1sG : List Nat := [25, 29, 37, 45, 48, 49, 52, 53, 56, 57, 60, 61, 69, 73, 77, 77, 80, 81, 81, 84, 85, 85, 88, 88, 92, 92, 96, 97, 97, 100, 100, 104, 105, 105, 108, 108]
def r2sG : List Nat := [89, 93, 101, 109, 112, 113, 116, 117, 120, 121, 124, 125, 101, 89, 93, 109, 112, 89, 113, 116, 93, 117, 89, 120, 93, 124, 112, 101, 113, 101, 116, 120, 109, 121, 109, 124]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [119113626507632, 101487600824409, 119079517646949]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000ffc003ff0ff3f83c0ef0bc6338dcce31836faafffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffead9ffcad7ff6ff3f83d2ef0bd6b38dcce73976faaffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (30, 62), (30, 94), (38, 46), (42, 46), (44, 46), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (78, 94), (78, 110), (80, 112), (82, 114), (84, 116), (86, 94), (86, 118), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 30, 30, 38, 42, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 78, 78, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [46, 62, 94, 46, 46, 46, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 94, 110, 112, 114, 116, 94, 118, 120, 94, 122, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [94790437711472, 112520868015728]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x16584d47
  | 4, 0 => 0x599c3ec00ecf36de
  | 5, 0 => 0xd19c7bab52132857
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955540001555400015554000155540002aaaaaaaaaaaaaaa8000000000000000505050505050505050505050505050508800880088008800880088008800880155555554000000015555555400000002000200020002000200020002000200055550000555500000000000000000000
  | 0, 1 => 0x55005500550055005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2615424304
  | 5, 0, 0 => 0x284705264355
  | 6, 0, 0 => 0x2684756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x368dacda7c00ffcffc6fffffc00031cc73c72f300c0cc05fff000fff800000c001c00ffc0000
  | 0, 1 => 0x3e0f83f837
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x769daddafeb7ffdffc6fffffeb7135cd73d73f721c8dc8ffffadefffb52148d48feb7ffdadc4
  | 0, 1 => 0x3e8fa3fa3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (25, 89), (27, 91), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (38, 46), (39, 47), (39, 103), (42, 46), (43, 47), (44, 46), (45, 47), (45, 109), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (69, 101), (71, 103), (73, 89), (75, 91), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124), (96, 112), (97, 101), (97, 113), (98, 114), (99, 103), (99, 115), (100, 101), (100, 116), (102, 103), (102, 110), (102, 118), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 25, 27, 29, 30, 30, 31, 31, 37, 38, 39, 39, 42, 43, 44, 45, 45, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 69, 71, 73, 75, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 90, 90, 90, 92, 92, 92, 96, 97, 97, 98, 99, 99, 100, 100, 102, 102, 102, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108]
def r2sG : List Nat := [46, 47, 89, 91, 93, 62, 94, 63, 95, 101, 46, 47, 103, 46, 47, 46, 47, 109, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 101, 103, 89, 91, 93, 109, 94, 110, 95, 111, 112, 89, 113, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 89, 120, 91, 94, 122, 93, 94, 124, 112, 101, 113, 114, 103, 115, 101, 116, 103, 110, 118, 120, 109, 121, 110, 122, 111, 123, 109, 110, 124]
def mpG : Nat := 0x3ffffffffffffffffffffff
def pool6G : List Nat := [118022738368880, 101289240195166, 112611263666535, 99297066840153, 60607748993070, 99297149922910, 67204902973486, 89305781251696, 99331426561625, 93790919601753, 117988562727013, 91720358126960, 91513797553753, 99090186186334, 89512744791664, 94790451419504, 99090988691550, 118022332117081, 115815125310320, 93721007439472, 91479034375792]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 22
  | 6 => 515
  | 7 => 2092
  | 8 => 1230
  | 9 => 61
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd606221ec3ef370d61fe2eac8f21721b9ce20beb26fa315aa45828177905c20733796cd7164a9c270d6de8d70ad629f5cd944844bf717964b8a40733e67d0fb31d2cfb92a0be87a278aa54a2536663d1ffc94091a7f62fc
  | 6, 0 => 0x21fe232b21b7d722202af72b1d7b666a1cb882a01bcc5b181b3880531a52723219d67d0d1952af83190401e31849ce951834b18a17f6bf5a17e4f428172c972316acae381658498614f19b61149f8aba149dbdfb1486977c147efb6e13ee8285137199141348e38e133958aa121d848011f49c3411cc76e710e577ac10d68a690fd80c9c0f4255c90f1a39050e3b57f50dfdc9e40d40be1b0cf5cfdc0be405d20ae0a36a0ad7278f0a98de8309425a5808e24ef3081451000752ae670726e93106f2be9406a787cd061ee6bc04e3e879047c4d100425aabe03eb20ac0315128502fb651402e36a52023b238b0207ef2c01c6b55201b1e652011b67b40062c82d
  | 6, 1 => 0x442f1a904320af3f423d27f94220b0d841db439641c117104188c3bd40c4e22c40a394eb406b1781404264fd3d937f7e3d8e5ba93d4adaa13c32b2d53c04c6613ba4e7a03ba1f7003b1209703b0740603a7640ba3a24909639078c23386e5ce63855afb037ea9a4a37e1ea7f37dbcef537b555da3701c37136d5b77a35f2943a358bcbd4355effc33521f6df351a2db434dac27333354f0431489f18311e6e9a30f33ee830d6b87e30d4b5e1302a7d072f4399db2f210d512db311b02d266f0c2c5aabf92c0753bf2ba07f7f2b103b572a5fe5f229ceb3ad29473fab2927534328c8976827c3f2dc270d9af626a3039d2554cb7b253c766322b24235222debe1
  | 6, 2 => 0x60726b0760468088601e514f600f235a60082fa85f93c5ed5f0090775e4f72a25e0cd01e5ce2d4e55cce54835cb52d155ca5c0405bab3b2c5b3a94025a69aca75a5f06865a4d115359e939f1594311d4591643f2591270ca586ed32e5841486957f8d24657ef3e9f57cc0bcb575b64a1568419125676e21b55b599ea55076d4453f9b25952862a14527d34025207971551c57f315192e158503a4af75031eb074ffb64624febebbc4ecd273d4e5d17a64db3b1f74c5840254c1573b74b9eec824af818d34ad473fa4a8180af4a722e714a219f0049e798174973901c49733e67486797c74822ec1347bae5484707c17746f2989c457ae7c64554ad2c44d79c8d
  | 6, 3 => 0x7d7c3f017cbf41307c5bb0eb7c42b5b87c2d56747ba544237b8065917a7fede979f5db2079cd74b17914a2a978f6f0dd78d3608f78cacdd3789afcba76f29c6076e082727680a13d7616abbf75ce0e2475b9ee20756cf2637521280874f4312e741a191f73f5b07a735478b673036c76721714f371fb1f4671690851704f6ccc700b5ece7009635a6f757dd26f6f01fa6f6ce1206f6609b36f617d356e95811f6dfb31fe6d68f0006d484e216d17509f6ca713606c06cb486b9505566ad7cd4869eb2818696355c568223d0b67b257b6675c983866ac4a076683cde9664f42da63b0975263562bd4624384bf622bb4b861f9e7ad61f6be0d61e1a28060c2359d
  | 6, 4 => 0x9d9a64689d7a1f5f9ce25f549bd263579ba8e7699aabe5bb9a584fad9a09a400988976e1986e653797cfd25c974bde059685e2be965048c595f2250095c87529955448fb94c1a9d7939cd69293955790930122c892b58e1a91b4c06d90f9bbb490952a70907c231a8f9bb08d8f53a7978e427e658d817df48d3707788cf978fa8cdb9e198bf897b48b72df238918c46b88abdbf987d4c94e87bad805875e0c5e86a3082386740abf865e3c678603639585ba96b5858214c684c119e584b558c683f60577836b2d9e828f47168104405780f48f6b80d6296580511482802fb1347fe8ce9e7fc6f6717fadbb227f198f047ed0f1177eb9839f7e4cac7c7de191a7
  | 6, 5 => 0xbbd4a6a3baaef098b9ddd3b2b96108cfb904a668b8a6d252b8595edbb80ece41b7b57dd7b6ff4604b5fcfb75b4e89566b36cc8c7b32de9fdb3109da1b24e2a89b21dcc14b1dbfb0db1c02771b169cf96b0856746b014c01caf7e2859af7c1df3af002c46aecc446daea6c858ae8efcc8ae5895bdadf4fb33ad3ef66ead2ea661ad1d1fd6ad193da3ac9c22c6ac21df0faa52c829a9fe4452a9a19171a980c3a4a92efbeba8d305f3a895137ea7f9c59ba66d0d72a5614ba7a4beaab3a4635603a4416bbaa3efa2dca3d13f0ea39c3022a3994a96a36fcea8a2998cfea28be0eaa224aebea1f26200a1c7d1cca038174b9f612b6d9f395bfc9f10b2649ddabe23
  | 6, 6 => 0xdc1e1678daa34a47d9e16da7d98f84e0d755e02bd690940ed64a693ed541074bd4f1d992d4ecb1fdd4a997d4d4813268d46d1391d434528ed410636bd2727675d26ab654d24490aad1e0bdaad1df8b0ed12d4ba0cf8ef8ecced0073acec49cddce28adb5cde12d76cdad8ca9cd4050bfcc65880ecc497c2ccc26ece2cb6394b1cb5c71a2caca242fcab23545cab14746c9439cb4c6f4f36dc6d2baefc520c3d7c4d737dbc405e489c39a5b9ac3631f65c294fbe9c259306fc18e893ec001035dbfdadce2bf9dad69bf91000dbf740300bf557c39bf2e0c2ebf00ef3abe904810bdf8c20abdeaaff3bdbdd455bd8bb334bd559667bd35bea9bd10509cbd091240
  | 6, 7 => 0xfdfbf72cfd262a8ffcf167bbfc3258c9fbfeb414fa3eb93af98cd538f8ea7046f89be0eef863b3bdf7d0388df7be1364f73034c2f6de033af6c4c068f68596d3f5d78a13f4c9566bf490ecd5f33c7986f3284a41f2f0831ef2bca052f219fef5f158d64af0ba736cef73d3d4ee31b70fec1f8961ec0361ccea946691ea30fafce99a5c1ce9960b32e9534fb4e83b0c22e824142ae80b0cd4e7ac0757e7a26240e74f12ace704dad0e570a1f7e546c071e508611de4c9a588e3d217cee34c9d40e3157cc8e26a13bde0ca01e7e0c5cb08e0a272b6e05d2cebe024a241df4548b4deecb636ded8d5f3dd6b27dfdd4b8f2edd07ee8adca8b956dc5f7956dc29149d
  | 6, 8 => 0xff64e739fed3f6a6feaaaf92
  | 7, 0 => 0x975d7d2093c1ffd09380fd408ff05a508c604af0891d3ec084fd4ed0819a56c08145100080ed28007b3f6a507a3a9d6076ca8b507682a9a0752c675072f7f9a06eb86ba06cb4f900693111506702c4b0670001306477c68062a64c905fab79005e0128305d54973059368410587632c0562d82e05386cf70534e27e052a474c04dcf27104d04f7504c9cdcd04c274a2048b09aa045ad59203ffb21a03d1490503ab2eb5039fdf87037b8987032b7c5c03037fac02d6b59702c3a51a02b5072002a8b17402608f5601db182601d9bbc601c0a2e701a3c08d017af4b1014b17eb0145ee08010daddf00e3454100bd3370006f4674006590fa0062c82d0013caee
  | 7, 1 => 0x12373fbc1217d2181214acd5120d0f3e11a24094119b4df511523d8b1129b4bb11191dab10c2f50510b8574d1090d49310856c4710667ef81055792e10042c160fee7d350fa26a3a0f544ec70eb4685e0e9ae28d0e602a860e41ea2f0e150fb00dba13390d69f8b30d4d055b0ce706bd0cd582ae0cd142340cb169890c5e15e80c56ccd00c52c6710c51f0e90c19d8830bda75390bc14fd20b840eb90b790ba90b74babf0b719dfe0b66c6c60b5dff560b4e86960b37ca880b31ff410b1365b80b106e100a91bd830a7fb23b0a6e173a0a5779500a4627ff0a3ba75e0a3b04730a3ab76a0a35e04f0a15f3e709e6949509c3bd870990f8f6098f4acd097dd11a
  | 7, 2 => 0x196927d3195f3bea195e111b195cd326193520121931313f1919e216190ee44f190d62d619011df918ee90b718d47d7e18c6294d1881bb0a187ebe00187aa23a1815c0da180d010817f3691517c4581e17bf34b4179f56e0175808f01726493816fee69616f48f3c16db87d516d5794f166030cc165ad6cc161db57d1610978315e1007b15ce4e6915c9631715bd1ec415a27d0d15670eae15622a0e152fb4ee152e337514e9bf2214ba806414a27132149b4fdf14918ffc146ac20b144ed47e1441992f13fc7e5d13fb9da313d56078137d159a135c295e13525e14134bd769132cda2a130d36ff13093ac91306919e12f0f52612d65d86129de70a1288ee5b
  | 7, 3 => 0x2174f91120d44a1520ae554020a24590208cfc252086e9f02084c1bd205b4efb2014f6c6200418631ff036351fd811c61fc4db351f8a97fe1f714bb31f5c86281f3a81811ec9a6f71ec642f01ec5cdd51ebb6f221e99ebb21e89ccb61e706c7e1e4bb9171df8bd821db8251c1d1043301cf51ab41cbc460c1cb882a01cb72b1e1caf01861cadccc41c9097a41c8e841f1c71e4881c60ea6b1c58d3871c545b141c359b2d1c1b4f211bf5e1041bd7173a1bb5f8361b6e1adc1b41a32a1aefe2661ae869901ad32a771ac96d751ac91fd31abab8251aa030a61a8af6b41a7a907b1a64ce491a4307a919f6988819edad7f19d2b00a19c15bb219a37236199cc2f1
  | 7, 4 => 0x28ab0abf28a985ec2899f5ac28727a44283e12892831dca627dc8a7c27b0a806279ef905278bc274277ca5ed2757fe68274327e326bde4b62699e792267858ab26668a43265ef0f4265d765726089d152604191425fbf88525ba81a2257f0c5b256d331d25615580254d36b0253c7663253a3e04251ff9a024dbb8c024b64aa324a7ac5a24a7126b249ed592246cacb8244f8714241b425324115f1d23f4142323e5f51023e44d0523daaaca239e17062378220f233cdc41233bb589231f235d231c17d7231151c22303c0fb22ee679722e906b422cbbd5722bd47b2227764612271615e224177ba223317b122296db4221a2c9c21c0453221af3d442192358f
  | 7, 5 => 0x2fca71a22fa77c282fa0901b2f9746aa2f8b44352f89bf642f3605002f2ce4cc2efc0c8a2edfd7012ed47f692ea2529b2e44bd4a2e30869a2e2d98992e17c79a2e10974f2df7d7e62d920e5c2d6d22ea2d46e0c92d3b36c72d36a8552cd3970b2cc663a72cafab932c9b14692c76e7bc2c5edd722c15a8582c0e6a0c2bc090202bbf38c12bacdc4f2b6264c42b57f9062b4d2cc72b2ee6b12ae907422adb17f52ab8bc422aafe87f2a9d14172a6230c02a5c92ff2a529f2e2a23f4e02a11350a29ffda8d29ecf39b29e3487529cea10f298ce10529872c7129689b07293cc1c1293a71f92931c029291bb89a29118cb729018c1128f77bf628e7344628c747de
  | 7, 6 => 0x37751c73373c43c536ee023836d04aee36c2c61036ae2358367e3a473675ac1536630e693652973f364a855436286a7d35d77e8e35d2ac593594634d3582d5673575812335182b3f350338fa35001e8d34fd8f9434c1eb7a34b1ebf2347febe2347ab70e3449c641343ddf2233d34bc133a2557d339b8194338d7ef4335a973e3352c3963334c9633315346132bf066232b539f6328181fc328060c9325632be3233e70f322aa14b3226858532226dfb321b92e7320592b631ee435e31df1fd531d1f65631cb1f3231a30c973188b390311e6e9a30f8a76830ea050630e893b330c1874830be63353065364c305d900f2ffe65202ff316df2fdf6d432fce003c
  | 7, 7 => 0x3ff50f153fed202b3fc90f903fc23a413f66c3a93f61959f3f4cc78b3f0ca2f23f0028873e97322d3e956d863e43a00d3e2281c93e02b9c43dbcd7213db910c83dab0aa53da1925e3d6d90453d6446dd3d5b4a8c3d49fa513d46296d3d24bfa33d21c0753d1524cf3cabcc2d3c857be93c763adf3c58ab683c26095c3c1464d73c10a32f3c04c6613be0fc763bdd40a63bce382f3b8dcaae3b801cbc3b56b80b3b41eb9b3ae486833a969e1f3a15bdcf3a04e49639b52a9d39a480be399b3f9c3976a0a93969f3d6395d73d23927368d391d2efe390150a338dddf4338ae67c7386fe1ce386169bc384a29033836f913383173ce37e3a95837a654823785e04c
  | 7, 8 => 0x48d1af4748ce6b2848a6f85548a0f85a48977e174884a17c485aadf0484b38dc48471d16483e998a47f4ffc147da95af47c2e0ae47bc7a9a47b4076a47690df2472c79c24729b9fe46ec3db946e3fac8464e6ea446343317462bb237461ee80045cebaee4598f8e745553f88454df6fc45434052453e4e04452fd3f844f1f742446036eb444e344d43dd4b3943d7b3e243d6326943c3903843a7e3b543a169a24398d6e6434e2aa44345535f42e5da0542d0432442b5b8a042ac823a428bfec142749ce7421ddd714211d02241e127b141dca50e41ba6c90416478b3414eaa50413e9ec74128b85840c821be40bdba3d406ff8b64062af314044574840438986
  | 7, 9 => 0x52bede4352b0354c529eb812529265b752411d3d51bceae6516161f9510ba27b510786b550ffbcde50d16ca84fdc9dd44fd24aa64f9b58fd4f8361d94f55e7254f3dc68f4f2f8ef04edfaee24ec40e8a4e4f973e4e3b135b4e04f6154e04851c4deb8f024daf738d4dadc6ff4d95b4044d8676594d005ddb4cdeec904cd1460b4cd089404cbf4ce24cafc42b4ca055284c83a5fa4c30b8a94c26d1e64bf834c04be803844bd606374ba432784b9d19a84b55cbb84b526d134ac5b9a74ab6d7b14aa191504a77870c49f3b1cf49dd75b749c8cacf49a2a269499efa2a498c6bec4982a83a496638ed494dc8ea493c1125493727804924aa35491384b748eba986
  | 7, 10 => 0x5b5bdba75b4a2c2d5b2f385c5b2601d15b1e81915ae63bb05ac05dc05a9e3d925a9269665a659f515a3f1ea55a25d2055a04736659fde2ca59f52bbb59e968a859cbb91359b96e7759a76ea15982fb385973576b596704bc593190ac58fc3f3e58b6388d5821f3d657fe302e57ccd25a5795859a578f333a577cac465744d1d6571ac8f057070c4f56c6a0c756b5173b56b3e7e056b3893555eca32755e5f96d55de241e55cf12405596417f5574ae3e556ef3b35565e3aa555b6abc55440f9954ff352254c5c3a154ac1808549851f05497707f5476faa35462dc165442c4755422d80d5410e65d53fe502253da855c536a91e25346d486532dee8453274ea5
  | 7, 11 => 0x6279d816626611496236c44d621c3cdc620cfb8261d13c4461c56d4a61c4ca096181971b6105ed1760ad96c660927ba86062c174601d7ba9601628c45fe8db155fd6473d5fbf91bb5fb94ce95f722f0b5f57bf115f24d4995efdb0f25ef28c9d5ee1b02f5eb6a6ab5e7a70745e3f459e5e21f32a5e0501665dfd2e695dde03f45ddd22a35ddd122b5dd4e3c05dcf2bdb5da43b845da346425d87d5f55d83972d5d8215b45d81b6995d4a518f5d3cf1d25d2a089a5d2039a05ca815a85c911fb65c8581a55c6f7e7f5c6f06355c5f392f5c539b3d5c4423e25c2afb815c09abb45bf9ce315bf685265beec3b25be9bf4c5bd03aab5bc1c96e5b73dee65b72c709
  | 7, 12 => 0x6af397156ad7cd486ac1df556a7ae5b86a5d6d8d6a31dc946a2f34806a1c89146a09992e6a061bbb69d17f0b699823836989a0f66937a9b76927007e68e6710468e44eaa68dd93a068c9207468afb5526884795d687ffb5a685310e8681828b06810395f67e462e867d9a4b667b06867679e9220679d2e7c67938b90679287cf67828600672b96f966fc8cd366e9484066d972c2669d7bca6634f8106602c52a66028f3c65a3f96a6571c5846566451d6548fcf36501af0364e7d4c564e4a61b64cfb05664bc79c5647e4f746401096263d7187c63b3586e637b8abd6351347a630a18df62ece91062d1bbfe62c3078962afc3ac62a48ea1629bae856289c89c
  | 7, 13 => 0x731e70dd7318b350730835df72e38dfd72bce2ca72b66a1272854a2d725cb80172562a0c722e46e5721be5d971f9328571ee1d6671cd02fa716ac3be713b168570abd6ca709007b3708c04e0705eacfd70509656703d20ac7001187e6feafa706fb0790f6f11c6f56f0d31046e94f23d6e93a4626e7d88a06e6c0d696e6a39356e6463096e57fb536e295eb96dfbdf4f6def1a866dee6d9f6de910696de78ef06dd475796dc9ac696da50fba6d3d6c7a6d38acc36cf2b7d16cf2899a6cec92016c8448876c4707fb6c3955c36c0ef7276bdbbe3f6bc734426ba53ddb6b9f19b56b91a0936b9178b06b7f01cc6b7b391f6b5c883c6b34f9f16b181bb96b12ba75
  | 7, 14 => 0x7b2246947b205a2c7af6e92c7ae5581c7ae2c92f7a9c15567a9af9cf7a94adbc7a4c316c79f31e1879cdee2c79a807f87996a38a79945916797f781b7974d16b792b006d79269ed07915f68778af36c178975718786ac26e785591a877fcaf7477f6ef0277f5cd5477eb28e977ccf2b177c14bf177919002779100c67780c70b776a2bd97756b3d077552b707753c4ef7713c9a176d780d676abe47e76a42ad4769aab27769a714c768628ac7655c9c17654765275d861e675ae762f75904a58758df98c7567283f75517b8274ffc07c74c34c0c746f70fc746f14e6743ee0ce73a42ebe73a2ad4573a10f06738459b9736600f473631c917332ee947321822a
  | 7, 15 => 0x83bdb7d783b3d10983af9dc38395fa128374db65836a57f883134f6282eac36982c7909582af60f182649a2082483f6781d5aa26816145a2815d8ac98159c9f08142ead88141899c81123de180d89b0680d6296580b0623380980f6f80761e00804fcc117fefb15a7fb69e797f7740317f43c67b7f1aac2e7f0d5c5f7ec54ab97ebd748f7eb966ab7e61588b7e36f1407e1cc0b37e0913087ddea6b47dd0fff87dbea5f77dab30647d96e0037d87add67d7f39fa7d58310d7caee35a7c8e66227c8c87a77c8b92417c64985d7c6316e47c558fa17bfd909a7bf6f8de7bd4fcb57bc7e97e7b92d5907b7562417b6994847b4e07a07b35e3317b35cfc17b22aca0
  | 7, 16 => 0x898c180c8973e9a4896d434e895e512389517772890870db88dc4f8288db1f0e88d4e9c988cdd0f988bb8eed88a5e1be8850a225884a06e78822531b880cee8687ef607b87e6404787de59af87c77d858799327c876543ae875bae168750769e86e9adc286d07f6f86a6bff68698f62586916997868e9052868ac88b8687d549868151188671c5fe8624ab3a8612a8a9860b054585fcbcd385c8c0fd85b558cd85af0b4385ad787d85666c8385325e8684e4bebb84b558c684b54a5f8496e31e848f9194847892e484606b2484554d618447b5258429fe2384219e82841c76e0841b59318411c8bc8406884283e2b03383d8973a83d55b4e83c67bf483c1538f
  | 7, 17 => 0x9113a2ba9110daea90fb7e4b90faa97290f0952e90eacf4990e847ba906cc8fd9035c38c901c6615901c17b58ff1716e8f9568fc8f4736618f203fe48edb91a18ed7b53c8ebddac68e999fa78e6864ad8e51afca8e4eecf88e4a8ecf8e441ff08e40b9f28e1d882c8e112fb38e0bc07a8df3f5888df2c8258de4625f8dc931fe8da15e9c8d9a8b918d98777c8d817df48d4c72af8d44168d8d43fbcf8d3ef1a38d38fc838d31ab898d2739828d1a424e8cdd274a8cd964bb8cb4192a8c3351a28bee0bd78bd8affb8bd3b9018bbf66068b5110288b46c07c8b313f378ab1aaa88aa8e5f58a5f09208a420c138a0e8f9289fc154189da4aa789c6808589c1a697
  | 7, 18 => 0x9a1ae87b99ed0e1c99d39a8b99a96ef699a7df6a999572f6998ff080993a6305991a769d9900379898f6b6c898c48808987b95bc983c5c4797ed280797b87b5b97a2982a979656a2974ec90197457b0a973391219709c67596cc2a1996952d7696908a20966ae86f9661c83b965daa8996319dc49614ba7095d7360a9575994b95738f3a9509619594cd206b94a40e8993ff3e4593da54a193b4f3169394e275937bc7e49347b7de9334d6a192dde49892addc8092ac19a9928f374992821036925b576292581d029254013c9248a434922e1c5991d10b0191c827d091b217d391abe7fd919a97cf91945fd9918535209181ceca9172b724914db187914b90ad
  | 7, 19 => 0xa0a13179a08ce95fa02cd5eda02b5c09a0254276a01da061a00816c69fd08e859f66573d9f5f43ea9f5aee8e9f4f3b7b9f3b1ca49f3780289f3403d49f2dd7079f017de09f0120089ef5815a9ef135449ecddde99e7e74ea9e5a14da9e57715f9e3c8ef89e1bb3ea9dede79d9dbfc3e49d94ea5e9d65f69e9d407f889d2587949d1992669d1299bd9ccbec609cbee8b19cbc98229cb31c739ca0039b9c96a6b49c8253ef9c6c5b109c54ffba9c542b6c9c30737d9c1b8ba89c1267809bab27c59b8fb2109b4af1969b0e5f319b06e3989ad5a06a9a9a9c9d9a8db0ae9a74c3bf9a71029c9a6a86c49a5d01ff9a5a1d339a552cae9a53094c9a4611429a1f0441
  | 7, 20 => 0xaa1d5a1caa1513cea9cc75e1a9c9db72a9c19100a9b0b1b9a9998792a964a337a93de178a92d2baba89574a1a872fa8ea82e5aaba75735b5a7466edca6f71db0a6f165d1a6d67604a6c8dad4a69dcc48a6971700a67bea5ba638dc61a6292400a616e4bfa5feb2c4a5ecd2b1a5ca50f5a5b70c88a53e5d47a5151a39a4d55030a4cde5cda488fc3ea45d8df3a454e127a44f2b4aa4102773a3f7377ea3f275a7a3c6529da39daa41a3994a96a32dd63ca3120dc9a30438a1a302407da2d4b0bba2cdcad7a2c6791ca28ae4e9a279b444a20951b7a1d49452a1c4a359a1bba7cca1b31c21a1af4b50a18c6aafa17419bfa1631757a13bc272a12ecd69a0c97d86
  | 7, 21 => 0xb2de4f3db2d915e7b2cbb00fb2b73e45b2b65ccfb2b0923cb2789a5bb2754e97b2706b53b2115aa0b1dbfb0db1935d20b17be717b16f8f89b1575fe5b12b8a76b1108cb0b0b93c27b096b845b08b28f8b07fffe4b0545d2cb03607c1aff6235bafc067caafbc9eafafb0dd90afa095e0af7e2859af7c2f46af586127af4ca8e9af1e1cf4aef18a41ae996afaae775653ae46bcf3ae322b3fadf88a58adc0bf04ad5428b2ad0468fbacbd1471ac9d4b7eac942925ac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac2c6002ac16f3faac05a4c8abd1ae2faba17a17ab951a5aab8d39dcab88b128ab5dfb1eab392a54ab2b35feab122ea8ab0b0b7baafa63ba
  | 7, 22 => 0xbc9dbe19bc8c5f21bc6cb3e9bc4b637fbbe8538dbbd9aa7dbbc864ccbbc3745abbbb3b4dbb887c7fbb77a7e4bb3418a8bb144307bb0ba955bb0557aabace1b3bba97ccefba7e2584ba4d14c4b966b376b951b987b94fde4eb8ec665fb8dfe71fb89a4bd5b888e3f1b875425cb85cbcd7b84bc6d0b846c6edb8328c42b8160f6db8154242b7ae08a2b7abe818b7a1f54db78e6097b77ce8bdb777c4cfb76678ceb754e947b739b4d9b732f888b710088cb7006928b6d16adfb6b87180b6a0808bb678c9cab6149251b5f12616b5a4d64fb59fa9bab57b861fb55bb435b5574195b54488cab53d267fb500b7beb4dfd255b40f1e9bb3d7dd0cb35d4953b2df2d80
  | 7, 23 => 0xc3487105c33e8f23c33a5035c3246cf4c31dbbbfc313fc70c2dfd697c2d5e48fc2ac51bfc2931cfdc25b691bc2536500c24e5a2fc227d23ec21e179cc1ef4465c1e6d52bc18604b2c17e92afc16ce0f6c1609695c15ab574c138de42c132c639c1322c55c1031900c0eda9cac0c99b53c0b3447cc07bc497c05b6139c049af93c047c27ec03c5ecdbfee87bcbfe2099ebfbd2ea1bfb78c9abf9f4a40bf975f7ebf96f89dbf7ad17dbf602095bf16cc31bef15d26bebb03bdbeb18fb5be8e421abe3befbebe08d541bdbe8c31bdb112e4bda6d551bd8aa965bd816734bd6dcc8ebd67066dbd5c6637bd2f0dafbd18fb95bd093273bcf6ebecbcf52ed7bce80808
  | 7, 24 => 0xcaaacbaaca9d12e7ca5cb037ca3efc4ec9dbe0cfc952a32ec945605bc9172d44c909674cc8f9ad78c8ee1036c8ca003fc8c84686c89102e4c8844109c871f6cbc861f688c843ea41c83e3575c7f433a2c7e261f9c7dde41ec7d6f5bac7adb006c78415e0c7185bc7c6f4f36dc6e45b3bc6ccbd27c6c5b6d5c67ed741c66834e2c639282cc627700cc61e73d1c5ce7ccec5ce5269c5c6048cc5c38ed1c5bbbe75c5afee9bc577fa23c57678aac56630fac55a2346c5464492c537b917c5321e52c53154c8c5248bebc50cc24dc506b13dc4d737dbc490a242c47e3942c47709d4c45af3f8c427aa15c4198dc8c3df3122c3db220fc3b87959c384fbabc369ea01
  | 7, 25 => 0xd1516c83d140e82ed1154594d10f5981d0f9b3c2d0e5aa67d0d19668d0af28cfd0aaf3fad0a2f2ecd06dac55d045cd86d02833bad0100f4bd008803ecff89383cfcce651cfb91ec9cfa4cb5dcf407144cf1b5330cf1008b0cf007eb0ce860bb7ce85770ace7c4248ce4fd9a5ce143b7dce0d0bd6cde31b98cdd53e1bcdc71827cd9d804ecd8b460ccd88a925cd886acdcd679067cd3d5fe9cd2dcdf1cd203388cd092c9eccfe52ceccf20270ccede6cacc9c318dcc8c7c48cc88d239cc669e25cc6544b9cc496e56cc3ce952cc057ca9cbedf5bbcb93de72cb82671bcb8040fecb4be2eacb40666dcb214f4fcb1b72d4cb03894ccb034330cae83bddcab28e00
  | 7, 26 => 0xd8b3a6c1d8444f58d83a5d53d823e535d818a4a0d7c0e84fd7b888aed7b762f6d7a57b10d79fc674d786c149d76134f7d755e02bd74fbb92d74b9fccd72631afd723b091d71006a7d6cee20ad66a4724d654ba97d64c5e49d633f60ad63069a2d624b7ebd5fe0f03d5b7f70fd5b26c0fd5858dc8d582a74bd5723b89d4fca1f7d4f474f5d4e71ac7d4c61c2dd4c4beb8d4b4ce09d4a27a0dd47c486ed46da0e1d466244cd43ee6d4d42cda16d41a7bfbd40d082cd3ce8abdd3ab40f6d39c51fed39c40ead3984e2ad2f72a3ed2f4a8c9d2bf91f9d2b1965ad2807de2d271b2e9d240b5b8d1d9204fd1d4c5dad1c1258dd1a91410d17590e0d168923cd15acd80
  | 7, 27 => 0xdf281c36df0374f0deea97d0dedfcd84de8b973fde50faa1de4894d4de471fb8de0c226bde096a95dda7b50cdd749ccbdd6ea5dadd4169eedd1950dedd191330dcda2a33dcd3cf97dcc2863adca64ce1dc9f5b07dc9a36badc97c0ccdc432faddc198727dc185a64dbfccd39dbef145fdbb49797dbb380bfdba99926db9571fcdb8b9fa6db8828b0db80ec10db57c61adb5565aedb2d59dedb234179dae8fa02dae355f5dae1bdf2dabef2eedaa84752da79ad23da49790bda208f12d9ec8cf9d9e84218d9d910ead9c7c937d9c529f5d9b7986dd9a24d22d9a0bd29d98f84e0d969bdaed9541a87d92f797bd92e15f4d8c55910d8c49050d8c02ba6d8b8d13e
  | 7, 28 => 0xe5cf83e1e5ba54d6e5abbc3ae592816be570a1f7e53031e4e4d7559fe4cb9d88e485ba91e47c4251e455e574e44b8c35e441dd62e43165f4e4069780e403b329e4002b32e3d9d697e3d20e2be3a8b6b2e3a64fdee3a2571ce37b7936e36d6b55e36cade1e354e3a5e329c42fe2fbba84e2e37376e2e25028e2dbfd61e2a7f762e2a5312be25b285ee2279065e2269ec9e1e899f6e1db0a1ce1d906c6e19c86b9e18e4544e14cbadce13c0a65e123dac1e0f8803fe0d92635e05786c3e056ecece02fe6a6e02ea024e0277a65e01c9ac7dfe41a30dfdf8bdfdfc332e7dfc005fcdfbfa474df7e4a35df6f9a27df56673fdf565032df358e02df30909bdf2ab0c3
  | 7, 29 => 0xec18f9fbec007132ebea2dceebcdba36eba62559eba35667eb7388ebeb50b2f4eb477ce2eb1ba777eaf3ab7deaf18009ead661aceab89a10ea9f905bea993233ea86bbddea80d8dfea4dbb54ea2c7e8aea0d7966ea04f79ae9fc7404e9ecc5f3e9e44460e9d6bf0ce9d2a346e97b99cce96612c8e95de944e8d5c756e8bdf12de8b96856e8773174e8439837e83af8b5e8314373e824142ae80b0cd4e7f9ecdfe7f7dd42e7e61875e7e545a2e7e1bd1ee7d186bee7cf96f2e7bf7392e7ab016fe7962871e788ef9ce74bdd42e74256dbe716cb7ce7084873e69c1567e668c321e63a5bb8e619fd63e603d098e5fce83be5eb0704e5e8cc9de5d3c32de5d309aa
  | 7, 30 => 0xf3e928d1f3bf6d37f3667e36f35e7998f3006995f2713c5bf264f621f25c94edf25616d1f2536c16f2411646f239e115f2366f09f1ee5b8bf1d41850f1c5bab3f19ff405f180fe26f1710cb0f10d2761f0f5b7c2f0c94cbff0af8180f0a226bdf08ed41ff05a6807f00a7f76f009cd38f008d9a9f007c874efd50b66efc75da9efb6ebeeef8f0254ef68ee2cef23c38bef1f004ceefdf988eeefc172eeddb2bbeec41471ee9f484bee95e064ee5ea42fee5c41c7ee587d50ee42a838ee0f2c2aee0badebedf84031edb5ee6dedb4ffc6edb1d2a7edaa811fed8889f2ed784389ed0e748aecb0f16cecad6d1ceca30d89ec806974ec4ed445ec296628ec1a55b1
  | 7, 31 => 0xfaf8861afaa06856fa72eb9afa6b5027fa0eb0fff9ff19d6f9edf692f9deadd5f9c94e43f9573119f94511dbf926833ff905cab7f8d54773f8c94348f8b68fc1f8ac6ee8f88a64e1f85763bff7f624edf7f4781ff7d05fdbf7bb82e7f7aedcd5f7ae3510f7a652a3f77e567bf771dbe4f766e720f76190cff7610cd8f73f9542f71cb87af6be1b59f6819ca5f67b1b51f65f197bf64e45d9f610d0d1f5ef30d3f5e03c05f5c84f53f583d067f55cc17ef55246cef5353541f52def05f5240c81f523895df51b9b1bf4f61812f4ba130ef4b52652f4a87c20f49cbcc0f494a606f48dc47df47c8197f4694b06f4668ef8f425906ef41548bef40e2feef3f55c56
  | 7, 32 => 0xffeffff2ffed5e5cffe836c7ffdf9f6affd52eb8ffcfb59fffbd4488ffa8cb86ff95b1a9ff713fb6ff68985bff56714eff27f417ff0e5f39ff083842feff169ffef68ba2fee089d4fe6a0aaffe611dbdfe4df67ffe3e28e3fe0093cffdfcc605fdfbf72cfd9c6aa0fd3f3366fd3b8b21fd0886c5fc7bcbd9fc792c06fc5978d2fc37d61efc16a82bfc09642efbeca637fbec77adfbb3eaeffb9fd784fb7b65c8fb763187fb44f4a7fb0e9d19fafe024e
  | 8, 0 => 0xdadfa5a0d82bce40d3268a60c96cc030c773f860c5d09e50c51f0e90bfe0a830bec28f30b8bc3500b66c6c60b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a3509362f25090539cd08f35af207db97c807c4f17b078c2302074f5184072f7f9a06f85203069910f8068a022605dedabf0542e9eb04c06354048b09aa04782a160455b2390449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c002b1b26b029f3d030207384501dbcf08019e5401012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1b23c1681afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e1a64ce4919d9378519cec22119adf713194af0fa191da05119056fde18f6971718d249fc17beeb92179e9253168f19c1165c071915ecdf7b15c9f8f41526407d14e4c638143b447a13fb9da313f2b34813e03d4013d5d67113b9b29913a0aeff1398ef50137f559c13741cbf13525e14133beb4813172ba71306919e12d340b412afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f710bf01891082a12f100673930fd78a7a0fc3b1df0f597a970f3ad1d20f0eb80d0ebf39420ea43b7c0e0815b50dcb36fc
  | 8, 2 => 0x299e18fb2946da27292cd5a028f77bf628e43b1e28e371b928d33cda28c93b4a28501ec7283e128927b71d74279ef905278bc2742770017727335ae826e82b01263c19f42629e4ba2617efd52603f20d258b0893257f0c5b254a64ef25050bbd24bbdf5924582c842406283b23d4433c23c8f7f1237cdf7522cbe4a522a83ace227957f7224ab559224177ba2192b39b217a73ff21746136211ed87820e76f1520d53b2f20d44a15209f6777207f55312073dbac20413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51df557b81dedaf2f1d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d8
  | 8, 3 => 0x35d77e8e35d682b235c8138a357b3705351f28e73517af4534fd8f9434f241283415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32f7a62632d3b4783281b02f326090e23242a89b321af59831e4c1ee31caa44b31a90883316461b031579351311e6e9a30f8a76830ef0df930be63352f407caf2efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42d9c2f0a2d85324f2d0125432c76797b2c54b4db2c07c3d52bacdc4f2b7606152b6edaf12b61d0852b1fd4852af013f42adb030f2a92cbe42a709c152a4383fa2a2e847a2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2
  | 8, 4 => 0x422334834210a9cf41dca50e41bedf3841a5e610416b83fa4157e95441579f7d4129e34b4123d2d440fbaa5140bb7374404f1c0b404bf1993ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383f236fb03eeef4383ea9d6383e97322d3e95daab3e8e344a3e70b6583dd5d1c13d79f0be3d5b38783d421e443cd658e83c82caf53c7335f03c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b6203c23b26574a3ac240543ab903833a93fdb63a5d6d8d3a4adc8f39b588833969f3d63958a0f3394fb8b4392c4c5d391d2efe38e1339038b59803379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f8936650291362d840b360eea82360b2631
  | 8, 5 => 0x4fb656414f8361d94f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934ba432784b9d19a84b8bd0864b7de2204afeb5044a3e12424a225d604982a83a490f85aa48c49ed04884a17c4881287348729a87485d335648262bfc47b4076a47aa8650479eb2bf475dbbe84747e7a847311ff74729fcca4719203d46f7d7e6467d24f3466ebc01465f8381462e36a1460f732745c4a49d4553225e455186bb454ab35b451cc42c451c491b44fac76444a1f912449bf73f4464ac9d43ce3f7143a7e3b54328eb01431145a443007ac4429afbc4428f55044273a13c426ce24242315488
  | 8, 6 => 0x5ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d7a22bc5d2960755d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c4f4d0e5c2d31435c19f3645c09abb45be9bf4c5b642e405b104e755b03cc9f5ad971495abc8ed05ab1743c5a659f515a3189ca5a07587a58d9d41758afec955843cc1457fe302e57897d185709eed656f6dacc56cab36256bc14ea561f193b55802c59555817c954faa4b65497707f548865cf547a381d53af9a6d53ad0ab153a138d5536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f651e8ca4851b693ab5169f3c25146eedb50f2b44d4fd86023
  | 8, 7 => 0x6aa615616a9e97986a37b70669a020e9699823836992b6f76990f250698745fb696c7d4d6905f1de68cac957686b79bd6820446d67fd978d67e462e867c38335679d2e7c670c27f966a00faf66963696668492776633c4bb661c891c65b7cff065a9e55465a3f96a658d4dec6589e6d0657e3cb16548fcf3653f837665386bc565141a55650d0185648b31c7640b0b2163edca6b63e0daa363ce40ab637cf86f632cf89862ece91062e4a82462df2e226256236e623d59bb61cbcfb861c4ca0961aab76f619d587e61705634615fcb7161437d3a6123ef47611f4c9560de9ed76067bfc35ffebdc45fe8db155faa0f485f42f66a5f0070025ee1b02f5ed81461
  | 8, 8 => 0x75d9148e75ae762f75a33844757c98e9757993917546e97a7506df3b75001a6b749a9120744b2fc67433b9e77432ac4a74202eff73f2d57473effae773d6544573c806ee739aba4d736600f47349f80672f0848b723112c2722f1a6071ed8a3971d9b716716e180b712eded37124643070c409cc709f29e0709007b3704437e3701382ee6ffb47d66ff842d26fe72bac6fe334a96fbcfbd86efb5b9c6ecbe70b6e9f6f316e6463096def1a866def14606ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16d58edfc6ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916ba28d866b6945db6af34b896aad1ab5
  | 8, 9 => 0x81544ac580f8674380bf2f2980761e00805cdfa18059a252800163fe7fd0a08c7faddb687f4e6f717f3218677f1aac2e7f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dbe67387cd1c3137caee35a7cacc4a47c5cd0ed7c5b23ec7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07bc5fc4b7ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a73dcc57a72d5957a4c316c7a4a86af79eed83c79eac4a479e4cdcf796de2c778bbf1df789c2ad678684b4e781bbe88781b5a2d7761408c775fe21d7703944876f5200b76ce82737656ba3b7646b1b376104223
  | 8, 10 => 0x904481bd9016997d8ff294fe8fd5b8278f7e85b78ebfc4d98e51afca8d8d8c8c8d7d2b808d7050208d6196138d1ef3018cf9d90f8cf5db518ca08ee28c39ef2c8bfe1f158bf9ac1f8bf8ef468bd8affb8bd5dd3d8b44b64e8b313f378af104c38abc432d8ab1aaa88a80765f8a59084f8a31c07589bf663989b41fc0897f98c8891d8b73890870db88d988be88d6de54887fc317887d9a7e8836d17687d44ae6878f7c00873abcfc873a7812869920c38679d8ee863e8dca85e9baae85618e7785096e7584a4eb09848e733984833e2e84554d618429fe2383a2a3aa8379858d8335bccb82bdd06b82af41db82912c538245fc6c81a96b4a81825f16815d8ac9
  | 8, 11 => 0x9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4e86f59d4346a79cc887c49c702a6a9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d9838f144980b9786975a855b973ed5bb971b78fa971576b396bfd52d9676bde9960e6f8095f6170295beaa3695b644f09575775e9501a08594ba15be94a40e89943c37c094354ce09422854893ef512a93bc194993b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e7691d4f78c9193bfe8916cbbed913ca0a890e558af90bdf75290bb5efa906cc8fd9052b663
  | 8, 12 => 0xaba938e9aba72f48ab8d39dcab8343f3ab80dad7ab623f55ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faa9fe99aea9dcb0daa9167427a8f285a3a8a06769a87d0737a854886da850758ba8249728a81cf1a1a7d6ccb2a7b45779a787170ba7451c10a7325707a6cad64ca6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a54897d8a53e5d47a4c972f6a477a994a45d8df3a4219285a3bc95ada2dc573ea2bcd0bba2856c09a250b03aa22ad984a1f93924a1227608a11191f4a0d911b6a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9f8dc5079f7083209f697f699f665d639e7fde839e6b37349e57715f9e3da5289e2ebeaa
  | 8, 13 => 0xba84f501ba7e2584ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526ddb8a6039ab893fc46b873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b5f3d32ab54ee1f2b5416367b521d7e2b4bc9425b3a73663b398956eb36f1e86b359fd8cb3491b5db3294770b2eae545b2d915e7b2840b19b270e6dfb1e4d48fb1b9b89cb1935d20b1835a13b12b8a76b0ba412eb02a5e0aafe6373aafb0dd90afb0ccd5af22ab5caf1e1cf4aedf1bd4aed3962eae42d19aae13f666adeac070ade1302badb40031ad59fbe6ad3efc7bad0ecbffacd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abd6dc81abd1ae2f
  | 8, 14 => 0xc665ab70c65c11b6c5d12534c5bd75a7c5abd77cc5abd254c57e8c6bc577fa23c57678aac56e85b2c541960cc4fea445c4c3a943c401c7bcc3fbbc62c3cac511c3c94e1ec397ce49c37a77fbc35c2706c33e8f23c31a71ffc2f82f95c29e68eec25b793ec24a4dcbc22f99e2c2054b3fc1c961a3c1c7c6d9c1a17268c188a4c0c1666d39c1162fb5c0ded9e4c0b1d38bc05ae385c01f313fbffa6377bf344d4bbf043721be91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bda79e73bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bc358b80bc2f8825bbec2fc5bbe65413bba1d803bb73ec4ebb314856baf6b536bac7e909
  | 8, 15 => 0xd3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d2239776d220727dd2093797d1bae1c4d18f0176d170931fd134612bd0cad57cd0c5d5bfd0a58c92d0a04b2ccfe6e6c3cfa4cb5dcf7e006acf2bfc21cee4c0d7cecdbb2dce88a557ce295b06cdfdc547cd8669b3cd75390ecd3d5fe9ccf611f9ccc2315bccaea0ebcc48fdc4cbeb459bcbc2a3a1cb9ed109cb56f0a8cb56e80ccb4cccc0cb0bf4d2caea6e3dcacc134fcaada87dcaa8a944ca61dc07ca247a61c9d64155c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec8ca003fc89dcc01c88e04d1c8056c20c7ca2bc0c78ef939c74fc98cc749d4ecc705df31c6baaf4a
  | 8, 16 => 0xdfdf8bdfdfdc66f4dfdbee33df995cf2df7e4a35df752a01df6958f2df632782df4c7c1bdf333469df3041e7df281c36deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dc73032bdb9cc1d4db9571fcdb34880bdb22e5a3db1f1e4fdb1011a3daaf06cdda79ad23da67937eda3e4308da3bba91d9d7a6ccd980a4dad965f631d92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d72c1efbd7202886d70629ebd702bf77d6d9413cd6cc961cd64c5e49d6069045d5f04245d5e16ecbd5a17579d5785759d56e1b5dd54dbb4ed54d50f2d513ef94d4f48d21d4e71ac7d4950c5cd46d5c29d4029aa7
  | 8, 17 => 0xee5c5056ee43f5cfedaebc5ded529dd5ed4cb68ced235708ec49cb77ec02065ceb9a0147eb6e52dfeb693e5be9ece1f0e9c11186e9b0e5b2e98d012ee98519f3e955a311e93f53c7e90c618ae905cf20e8b74285e879b903e857eb01e815afe5e7f270b6e7b46f4be7ab06f8e7ab016fe7a23e5ee79942e3e7919837e7484ecae6c9add1e6b6c017e646e807e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae59728e6e548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e2409462e1daa23be1b418c1e17f6a1ee1693461e145aa89e11b01c6e052c65fe02ff8c6dffc3c88dff6d8e6
  | 8, 18 => 0xfbec77adfbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382faea3f8cfa46cffdfa3b72c5fa15893bf9f4cbb4f9305a69f886cad6f8213c27f7e6f7f4f7705476f6e3b16bf6ba45b7f6b1a46cf65cc7a3f65a6128f5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4c26ffbf4a87c20f45aea18f43ab31cf42ebc7ef425906ef412b20ef3f7ad9df3e99500f2d80fa1f2d2750bf2b86089f29d48ebf2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef0787967f02010b5f00a7f76efced22eef8f5aa1ef602a22ef56e089ef463ff4eeddb2bbee9ef714
  | 8, 19 => 0xff42f187ff27f417ff1600c5fea82cddfe4a5a22fe2600bafe1aa226fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc481500
  | 9, 0 => 0xfbec77adfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaa0a0aaaaa0a0aaaa0000aaaa0000ffffffff00000000ffffffff00000000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccffff0000ffff00000000000000000000aaa0aaa0aaa0aaa00000000000000000
  | 0, 1 => 0xaaaaa0a0aaaaa0a00000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae0a0e0a0e0a0e0a0c000c000c000c000ee00ee00ee00ee00cc00cc00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ea00ea00ea00ea00c000c000c000c000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 2 => 0xffff0000ffffffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc00ffff0000ff0000000000000000000000fffff0f000000000fffff0f000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000fffffffffffff0f000000000f0f0f0f000000000
  | 0, 3 => 0xffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000fffff0f0fffff0f00000000000000000ff00ff0000000000ff00ff0000000000aaaaaaaaaa00aa000000000000000000eaaaeaaaeaaaeaaac000c000c000c0001f1f1f1f1f1f1f1f3f3f3f3f3f3f3f3f11ff11ff11ff11ff33ff33ff33ff33ff
  | 0, 4 => 0x55555555555555555555555555555555ffffffffff00ff000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000
  | 0, 5 => 0xf0f0f0f0f000f000f0f0f0f0f000f000cccccccccccccccccccccccc00000000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffcc0000ffff0000ffcc0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ff00ff00ff00ff00f000f000f000f000
  | 0, 6 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000eeeeeeeeeeeeeeeecccccccccccccccc5555555555555555ffffffffffffffffffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0c000c000c000c00011111111111111113333333333333333ccffccffccffccffccffccffccffccff
  | 0, 7 => 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa0000ffff0000ffff0000ffff0000ffffffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaa00aa00aaaaaaaa000000000000000000000000ffffffffffffffffaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0cccccccccccc0000cccccccccccc0000
  | 0, 8 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f000000000ff000000ff000000ff000000ff000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffff00000000cccccccc00000000ffff0000aaaa0000ffff0000aaaa0000ffffaaaaffffaaaa0000000000000000
  | 0, 9 => 0x33333333333333333333333333333333ff00f000ff00f000ff00f000ff00f0003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005ff05ff05ff05ff05ff05ff05ff05ff0ff00ff00ff00ff00ff00ff00ff00ff0ffff0000ff000000ffff0000ff000000c000c000c000c000c000c000c000c000
  | 0, 10 => 0xfffffffff0f0f0f00000000000000000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0fff0fff0fff0fff00000000000000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ff00ff0000ff00ffff00ff0000ff00ff0000555500005555ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a
  | 0, 11 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000033ff33ff33ff33ff33ff33ff33ff33ffffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c000000000fffffffffffffffffffffffffffffcfc00000000fffffcfc00000000f0f0f0f000000000f0f0f0f000000000
  | 0, 12 => 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaffff0000ffff0000c0c00000c0c00000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffff0000000000000000000000cccccc00cccccc00cccccc00cccccc00ff000000ff0000000000000000000000
  | 0, 13 => 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00ea00ea00ea00ea00ea00ea00ea00ea00ffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaa00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 14 => 0xfffffffff0f0f0f0fffffffff0f0f0f0eeaaeeaaeeaaeeaacc00cc00cc00cc00aaaaaaaaaaaaaaaa8888888888888888aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0a0f0a0f0a0f0a0f000f000f000f000ffff0000ffff00000000ffff0000ffffe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 15 => 0xffffaaaaaaaaaaaaffff000000000000cccccccccccccccccc00cc00cc00cc00ffccffccffccffccffccffccffccffccfa00fa00fa00fa00fa00fa00fa00fa00ff00cc00ff00cc00ff00cc00ff00cc00aaaaaaaaaaaaaaaaaaaa000000000000ffffffff00000000cc00cc0000000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 0 => 0xffff00ffffff0000ffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfff00f000ff00f000f000f000f000f00000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 1, 1 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffff0000ffff0000cccc0000cccc000000000000ffffffffffffffff0000000033003300330033003300330033003300f00ff00ff00ff00ff00ff00ff00ff00fffff0000ffff0000aaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 1, 2 => 0xff00ff00ff000000ff00ff00000000005555555555ff55ff5555555555ff55ffaaaaa0a0aaaa0000aaaaa0a0aaaa000055555555555555555555ffff5555ffff3030303030303030303030303030303088888888888888888888888888888888f0f0f0f0f0f00000f0f0f0f0f0f00000aaaaaaaa55555555aaaaaaaa55555555
  | 1, 3 => 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaaaaaaaaaaaaa8800880088008800f0f00000f0f00000f0f00000f0f000000000ffffffff00000000ffffffff0000f0f0f0f0000000000000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffcccccccc0000000000000000cccccccccccc0000cccccccc00000000
  | 1, 4 => 0xcccccc00cccccc00cc00cc00cc00cc0055555f5f55555f5f55555f5f55555f5fff00ff00ff00ff00f000f0000000000000000000ffffffff00ff00ffffffffffbbbbbbbbbbbbbbbb33333333333333330f0f0f0f0f0f0f0fffffffffffffffffcccc3333cccc3333cccc3333cccc3333cccccccccc00cc00cccccccccc00cc00
  | 1, 5 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555fcfcfcfcfcfcfcfc0000000000000000555f555f555f555f555f555f555f555ffff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f00000f0f0f0f000000000aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a00000000000ff00ffffffffffffffffff
  | 1, 6 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f00000f0fffffffff00000f0fffffffffaaaaaaaaaaaa0000aaaa0000aaaa0000cc88cc88cc88cc88cc00cc00cc00cc00ee00cc00ee00cc00cc00cc00cc00cc00e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0aaa0aaa0aaa0aaa0aa00aa00aa00aa00f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 7 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c080c080c080c080c080c080c080c0800000ffff0000ffff5555ffff5555ffffaaaaaaaaaaaaaaaaaa000000aa00000000000f0f00000f0fffffffffffffffffeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0cc00cc00ee00ee00cc00cc00ee00ee0000ff00ff00ff00ff00ff00ffffffffff
  | 1, 8 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ff00ff00ff00ff00cc00cc0000000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00fffffffffffffff0f0ffff00000000000000000000fffff0f0fffff0f0ffff0000ffff0000
  | 1, 9 => 0xffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff000fff0fff0fff0fff0fff0fff0fff0fffaaaaaaaaaaaa00000000000000000000c800c800c800c800c800c800c800c800ffff0000ff000000ffff000000000000ff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 10 => 0xffffffffff00ff00ffffffff0000000000ffff0000ffff0000ffff0000ffff00ffffffff00000000f000f00000000000cccccccc33333333cccccccc33333333aaaaaaaaaaaaaaaa00000000aaaaaaaaffff0000ff000000ff000000ff000000ffff0000ffff0000ff000000ff00000099999999999999999999999999999999
  | 1, 11 => 0xfffffcfcfffffcfc0000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaaaaaaaaa0a00000a0a00000ff00cc00ff00cc00cc00cc00cc00cc00ffffa0a0ffffa0a00000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaaa000000aaaaaaaaaa000000
  | 1, 12 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaa8888000088880000ffffffff0000000000000000ffffffffeeeeeeeeeeeeeeee0000000000000000
  | 1, 13 => 0xffffaaaaaaaaaaaa0000000000000000fffff0f0ffff0000fffff0f0ffff00000000ffff0000ffffffff0000ffff000000ff00ff00ff00ffffffffffffffffffffffff00ffffff00ff00ff00ff00ff00fa00fa00fa00fa00f000f000f000f000aaaaaaaaaa00aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a00000000000000000
  | 1, 14 => 0xcc00cc00cc00cc00cc00cc0000000000aaaa5555aaaa5555aaaa5555aaaa5555ffffffffffccffcc0000000000000000ffffccccffffcccccccccccccccccccccccc0000cccc00000000000000000000ffffffffffff0000ffffffff00000000ffff0000000000000000000000000000fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 15 => 0x11ff11ff11ff11ff11ff11ff11ff11ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 2, 0 => 0xffffffffffffffffffffffffffaaffffffaa00000000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffffff0000ffff0000fffff0f0fffff0f0ffffcc00ffffcc00ffffcc00ffffcc000000ffff0000ffff0000000000000000cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff00
  | 2, 1 => 0xffff0000ffff0000aaaa000000000000ffff0000ffff00008888000088880000aa000000aa000000aa000000aa00000033333333333300003333333333330000ffff0000ffff0000a0a00000a0a00000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffff0000ffff0000
  | 2, 2 => 0xffffff0000000000ffffff0000000000fffffffff000f000fffffffff000f000ffffffffff00ff00ff00ff00ff00ff00cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c55505550555055505550555055505550ccccccccccccccccccccccccffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffff0000ffffffffffff0000
  | 2, 3 => 0xffffffffffffffff000000000000fffff0f0f0f0c000c000f0f0f0f0c000c000ff0fff0fff00ff00ff0fff0fff00ff000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffaaaaaaaaaaaaffffaaaaaaaaaaaac0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0cccccccceeeeeeeecccccccceeeeeeee
  | 2, 4 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f00000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaffffffffffffffffff00c000ff00c000ff00c000ff00c000ffff0000ffff0000ffffffffffff0000cc00cc00ff00ff00cc00cc00ff00ff00
  | 2, 5 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffccccccccccccccccfffffffff0f00000fffffffff0f00000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f0000000000000f0f00000f0f00000f0f00000f0fffff0000ffff0000ffffffffffffffff
  | 2, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffff0000ffff000000000000ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00c0c0c0c0c0c0c0c0c000c000c000c000ffffffffffffffffffff000000000000
  | 2, 7 => 0xccfcccfcccfcccfcccfcccfcccfcccfcffff0000fafa0000ffff0000fafa0000ffff0000ffff00ffffff0000ffff00ffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f00ff0fff00ff0fff00ff0fff00ff0fffffcc0000ffcc0000ffcc0000ffcc0000fffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffff
  | 2, 8 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0cc00c000cc00c000cc00c000cc00c000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000
  | 2, 9 => 0xf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505aaaaaaaaaaaaaaaaffffffffaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f000000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0cccccccccccccccc
  | 2, 10 => 0x55555555555555550000000000000000cfcfcfcfcfcfcfcfcccccccccccccccc00000000ff00ff0000000000ff00ff000000ffff0000ff000000ffff0000ff00aaaaaaaa00000000aaaaaaaa00000000f000f0f0f000f0f0f000f0f0f000f0f0ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 11 => 0xfe00fe00fe00fe00fe00fe00fe00fe00ffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffff000000ff00000033333030333330303333303033333030ffffaaaaffff00000000000000000000fafafafafafafafafafafafafafafafaf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 2, 12 => 0xff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0f0f0f000f000000000001111111111111111111111111111111100ff00ff00ffffff00ff00ff00ffffff
  | 2, 13 => 0x55555555550055005555555555005500f0f0f0f0c0c0c0c0f0f0f0f00000000000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f00aa00aa00aa00aa00aa00aa00aa00aa
  | 2, 14 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ffff0000ffff0000ffffaaaaffffaaaaf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0ffffffffffffffffcccccccc00000000aaaaaaaaaaaaaaaa0000aaaa0000aaaaeecceecceecceecceecceecceecceecc55555555555555555500550055005500
  | 2, 15 => 0xffff0000ffff000000ff000000ff0000ff00ff00ff00ffffff00ff00ff00fffffffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fcfcfcfcccccccccfcfcfcfcccccccccffffffffaaaaaaaaffffffff0000000000ff00f000ff00f000ff00f000ff00f0c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff
  | 3, 0 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000f0f0f0f0f000f000f0f0f0f00000000000ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafff0f0f0f0f0000000f0f0f0f0f0000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffff0000ffaa0000ffff0000ffaa0000
  | 3, 1 => 0xffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc0000cccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffcc0000000000000000ffffffffffffffffc0c0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 3, 2 => 0xffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000cf00cf00cf00cf00cf00cf00cf00cf00ccccccccccffccffccccccccccffccff00000000000000005555555555555555fffffcfcfffffcfcfffffcfcfffffcfc
  | 3, 3 => 0xffffffffffffffff0000ffff0000ffffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffff0000f0f00000ffff0000f0f0000000003333000033330000333300003333fffffff000000000fffffff000000000ffffffff00000000c0c0c0c000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 3, 4 => 0xccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefffffffffffffffff0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f00000ffff0000ffff3333ffff3333ffffc0c0c0c0c0c00000c0c0c0c0c0c00000
  | 3, 5 => 0xaaaaaaaaaaaaaaaa8080808080808080ff00ff00ff00ff00c000c000c000c000ffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccffffffffffffffffaaaaaaaaaaaaaaaa0000ffff0000ffff0000aaaa0000aaaaffff0000ffff0000ffff0000cccc0000
  | 3, 6 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee00000000000000000033333333333333330000000000000000ffffaaaaffffaaaafff0fff0ff00ff00fff0fff0ff00ff00ff00ffffff00ffffff00ffffff00ffffffff0000ffff0000f0f0000000000000
  | 3, 7 => 0xfffffffffffffffff000f000f000f000ffff0000ffff0000ffffccccffffccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0cc00cccccc00cccccc00cccccc00ccccffffeeeeffffeeee0000000000000000ffffffffeeeeeeee0000000000000000ffff0000ffff0000ffffff00ffffff00cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 3, 8 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000fafafafafafafafa000000000000000055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000ffccffcc00000000cc00cc00cc000000cc00cc00cc000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 3, 9 => 0xff00ff00ff00ff00aa00aa00aa00aa000000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccffffaaaaffffaaaaffff0000ffff0000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff11ff11ff11ff11ff11ff11ff11ff110f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affff0000eeee0000ffff0000eeee0000
  | 3, 10 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffffffffc0c0c0c0ffffffffc0c0c0c0fcfcfcfc00000000fcfcfcfc00000000ffff0000ffff0000ffff0000ff000000ffaaffaaffaaffaaff00ff00ff00ff00ff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccff
  | 3, 11 => 0xffffccccffffcccc000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000fffffffffffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aa
  | 3, 12 => 0xffffffffaa00aa00ffffffffaa00aa00ffff0000ffff0000cc000000cc000000faf0faf0faf0faf0faf0faf0faf0faf055555555555500005555555555550000ffffffffffccffccffffffffffccffccfffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00fa
  | 3, 13 => 0xffffffffffffffff0f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcccccccccccccccccff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00ffffffffffffffffffffffffffffffff0000000000ff00ff
  | 3, 14 => 0xcc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000f0000000f0000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33eeeecccceeeeccccccccccccccccccccffffffffffffffffff00ff0000000000
  | 3, 15 => 0xcececececececececececececececece00000000ffffffff0f0f0f0fffffffffffffffffffffaaaa0000000000000000f0f0f0f0fffffffff0f0f0f0ffffffff33223322332233223322332233223322f0fff0f0f0fff0f0f0fff0f0f0fff0f0afafafafafafafafafafafafafafafafffff0000ffff00000f0f00000f0f0000
  | 4, 0 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccee00cc00ee00cc00ee00cc00ee00cc00fa00f000fa00f000fa00f000fa00f000ffffffff00000000ffff0000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 4, 1 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00ccffccccccffccccccffccccccffccccffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00
  | 4, 2 => 0xffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000faaafaaafaaafaaafaaafaaafaaafaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 4, 3 => 0x33333333330033003333333333003300fffffffffff0fff000000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0fffffffff0f0f0f0fffffffff0000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee00000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 4, 4 => 0x330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee0000000000000000ffffffff00000000ff00ff00ececececececececececececececececc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 4, 5 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f0000000003232323232323232323232323232323230003000300030003000300030003000cc00cc00cc00cc00c000c000c000c0000f0f0f0f0f0f0f0f000000000000000000000000ffffffff00000000f0f0f0f0ffff0f0fffff0f0fffff0f0fffff0f0f
  | 4, 6 => 0xffff0000ffff0000f0f00000f0f0ffffff00ffffff000000000000000000ffffffffffff0000ffff0000ffff0000ff00ff00aa00aa00ff00ff00aa00aa00cccccccccfcfcfcfcccccccccfcfcfcf0f0f00000f0f00000f0f00000f0f0000ffffffffffffffff00000000ffffffff0f0fffff0f0fffff0f0fffff0f0fffff
  | 4, 7 => 0xf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c000000000555555550000000055555555ff00aa00ff00aa00ff00aa00ff00aa00ffffffff00000000eeeeeeee00000000555555555555555550505050505050503f003f003f003f003f003f003f003f00000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000
  | 4, 8 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff00ff00ff00ff00ffaa88aa88aa88aa88aa88aa88aa88aa88
  | 4, 9 => 0xcc00cc00cc00cc00ccccccccccccccccffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffff0000ffff0000aa000000aa000000f0a0f0a0f000f000f0a0f0a0f000f000ffffffff00000000ffffcccc00000000f0f0f0f0fafafafaf0f0f0f0fafafafa0000000000000000ff00ff00ff00ff00
  | 4, 10 => 0xffffffaa00000000ffffffaa00000000f0f0f0f0f000f000f000f000f000f000c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e00000000000ff00ff0000000000ff00fffffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffff
  | 4, 11 => 0xffccffccffccffcccccccccccccccccc00005555555555550000555555555555ffffaaaa00000000ffffaaaa00000000ff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0efafaaaaaaaaaaaaafafaaaaaaaaaaaaa
  | 4, 12 => 0xf0f0f0f000000000f0f0f0f00000000ffffffff00ff00ffffffffff00ff00ffcceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000
  | 4, 13 => 0xff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0fffffffff0f0f0f0fffffffff0f0f0f0f
  | 4, 14 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccf0f0f0f0c0c00000f0f0f0f0c0c00000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00ffffffffffffffffaaaa0000aaaa0000
  | 4, 15 => 0xffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00cc00cc00cc00ccffffffffcccccccccccccccccccccccce0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaccccccccccccffffccccccccccccffff
  | 5, 0 => 0xfffffafafffffafa0000000000000000c0c0c0c0c0c0c0c0c0c0c0c00000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0faaaa0000aaaa00000000000000000000ff00ff00ff00ff00ff00ff00aa00aa00
  | 5, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 5, 2 => 0xfff0fff0fff0fff0ff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff0000ee00ee00ee00ee00ee00ee00ee00ee0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff30f030f030f030f030f030f030f030f000ff00cc00ff00cc00ff00cc00ff00cc
  | 5, 3 => 0xffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000fffff0f0f0f0f0f0f0f0c0c0c0c000000000aaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00ff000000ff000000fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0ffffff00ff00ff00ffffff00ff00ff00
  | 5, 4 => 0xffffffffffffcccc0000000000000000aaaaaaaaaaaa0000aaaaaaaa00000000ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000ff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff
  | 5, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f00000ff00ff0000000000ff00ff00000000ff00f000ff000000ff00f000ff0000000000ffff0000ffff0000cccc0000cccc00ff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330ffffffff00000000ffffffff33333333
  | 5, 6 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cfffcfffcfffcfffcfffcfffcfffcfffc0c0c0c0ccccccccc0c0c0c0ccccccccaaffaaffaaffaaffaaffaaffaaffaaff0000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055ffaaffaaffaaffaa0000000000000000
  | 5, 7 => 0xff00cc00ff000000ff00cc00ff00000000000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff0000000000000000fffff0f0fffff0f0c0c0c0c0c000c000c0c0c0c0c000c000
  | 5, 8 => 0xff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff33ff33ff33ff33ffffffffff00000000ffffffffffffffff000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 5, 9 => 0xfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccceeeeeeee00000000eeeeeeee00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff05
  | 5, 10 => 0xffccffccff00ff00ffccffccff00ff00f0f0000000000000f0f0000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeecccc
  | 5, 11 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033333333000000003333333300000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 5, 12 => 0xffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444
  | 5, 13 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f0000000000000000000eeee0000eeee0000eeee0000eeee0000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000ffffffffcc00cc00ffffffffcc00cc00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 5, 14 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 5, 15 => 0xfff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaaff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffff0000cccc0000ffff0000cccc0000
  | 6, 0 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fafa0000fafa0000fafa0000fafa0000f0000000f0000000f0000000f0000000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000
  | 6, 1 => 0xffffaaaaffff0000ffffaaaaffff0000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888
  | 6, 2 => 0xffccff00ffccff00ffccff00ffccff00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff0055005500550055005500550055005500ffffff00ffffff00ffff0000ffff000022222222222222222222222222222222
  | 6, 3 => 0xffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0
  | 6, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f05555555500000000555555550000000055550000555500005555000055550000eeeeeeeecccccccceeeeeeeecccccccc
  | 6, 5 => 0xff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 6, 6 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaafff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffa0a0a0a0a0a0a0a0
  | 6, 7 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1007064010214040281800408505c040280c02140402816054085050070180102140403013004085010130480102140a0301100408501c100180102140401c060040f5010070340e00540401c0d0040850100c02c0102140402809004085010070180500540400c02004005
  | 5, 0, 1 => 0x5c0401c1302141c028020541b501c1304401021404028160541b50100a0580106d40401c0a068015
  | 6, 0, 0 => 0x1007028310040860100a0c0120040860101e0bc160a41f6010070280c004086094070282e0382360782d0280209c2c60101e0282b0381f60100a018120040860102a028160381f60100a0582907c0160100a0a0020040860101e0281609c266094240280203823608821028020382060780704c1107c0860101e01c060381d6
  | 6, 0, 1 => 0x780a10c420381f60104101c0a00840601c2d028020040860100a0583f0f81f60783d0a0020383c60101e028160ec1f60e814078070180e60101e01c060e41f608807028380dc1f6010070083602c0160100a0d40c0040860000401c130040850780704c0e0441f60d00401c0a0080160cc22028160381f60100705832038016
  | 6, 0, 2 => 0x782d0280e13c2c601c100180e07c01601007018010f00860501e138060381f60101e028160981b6078240280209c2360101e01c0e1341d60101e0084c12c1f60e8040780a0300860101e0582902c1f60101e0080e1281f601049028480381f60101e11c061181f60782411402038236010440281600408605c0401c060383c6
  | 6, 0, 3 => 0x880702838038206078240282e038236010071705b0383c61681e0900a0080e6010070180e0043c61641e01c060381f60e8040780a0300e601c580080e15c016010071580e0043c601007028160d80160100a058290f81f6010030080e0045560101e01c061501f607853028020381f61480401c0a0085160100702802140016
  | 6, 0, 4 => 0x780a108650386460101e01c0218c1f6010470084607c0160101e0281603862601007028610040860100a058011800860100713c0b0040860102102802004086010490bc160381f60101e01c060740f6078240280e13c2360100717c021780860781c0280209c26605c0401c0a00808601007008130040860101e028291741f6
  | 6, 0, 5 => 0x101e028161bc1f60101e1b8061301f61b40402816004086078070f4020f0086010071b00200408607807114021ac236010071a8060040860100702802004086010071a40e0046460101e028021a01f6010070384d0043c60100a058010b008601c0a0083604401607807018670441f601007018660383c60100202c12004086
  | 6, 0, 6 => 0x50070180e07c0160100a05812004086010071e0020040861dc071600200408601007028760040860101e01c701d41f60101e018740481f6078070080e1cc1f6010071c8020040860781c028020981b601c3d170020383c60781c0280e13c2660780a058290441f60100702802038716010071c002004086010490580e02c1f6
  | 6, 0, 7 => 0x782d0287e0382c6078070282e1ac23601007028760380160100a0301f004086010070280201401601047008460f81f60107d028160040860101e1f04c13c1f60107b0280200408607824028021ac23601007028020540860101e01c0609c1d601007028021e80160780a058790382c60100a0580e07c1560101e01c130381f6
  | 6, 0, 8 => 0x101e01c060141f60100a214020040860101e11c161181f60101e2100a0080e60780720c020381f60100a0300e07c01601007028380040860101e0284803826601c0a1080e004646010072080200408620407028800040860501e01c061d01f60107f01c0a0080160101e00c0207c0060782d028060382c6010490280e1741f6
  | 6, 0, 9 => 0x101e0180e0481d60101e0300b07c0860101e00c482241f60101e028162201f6050070180e0f81f6028020481100408601007008320380160101e0280907c086010070285b0040860100a0580e21c1f60e804078070187460781c0280203862601c0a13c1100408601007028860040861241c0bc020381f6010070d40b004086
  | 6, 0, 10 => 0x1240a0580e0441f60101e0300e02c1f601007018270043c62341e01c0a0080e6010070288c0040860101e22c020381f61b41c028020040860100a0303e07c0860101e028090381f6010070180b0040860d00401c0a13c016010070288a13c08605c0401c0a0083660101e138061d01f607824028060382360101e01c0d07c086
  | 6, 0, 11 => 0x7847008460441f601007028020040f60101e0bc160382660101e028160fc1f60100a0300e0f81f60101e10c702481f60b40a0080e0042c608807244020dc1f607807028022401f60100a0580e0980160101e01c0d0381f60101e11c8f1181f601007238690386460d004028020480160100a0088a0480860e8040787c0084c6
  | 6, 0, 12 => 0x25c0a0080e08c0160101e01c0607c0f60101e028162581f601c0a0f40200408601007008690040860101e00c8913c1f60781c028060382660101e01c062541f6010070280225001601049028160a41f60101e01c0619c1f601c450080e08c0160501e01c060381d60101e0280c00408601007028930040860501e01c480381f6
  | 6, 0, 13 => 0x1c0a0d41100408601c0a0080e2701f6010280080e0043c6010070180e0049b60101e1f0061301f60782d0080e02c2c60900a0080e08c0160101e1f09a1301f601c0a2000e26401601c0a040020040860101e0580e02c26601c0a2600e08c01601007028480040860100a0580e09815601007114020040860101e028160a41f6
  | 6, 0, 14 => 0x781c028a00382660100702898004086010070285113c4060101e01c0627c1f6010070280200400608807244020382060b40a0080e0f82c605c0401c0a13c08601c0a1088e038646010070281627801601097028020040860100a0580e0f826601c0a0b80e08c0160504e274020381f60101e138060381d601006038120043c6
  | 6, 0, 15 => 0x10070187407c01608821244020381f601c0a018110040860101e01c062981f60101e0280e1742660780a29402038236010070282e004086078071600215c0860100a008510484060780a0080e2902c601007028a30040862880401c0603801605c0402802048086010240280200408601007028a10381f60780a0301107c086
  | 6, 1, 0 => 0x10ab00c020040860781c0bc0203826601caa0080e08c0160101e00c022a41f62a0040780a0580e6010070284f0040860e804078030088960700a0080e09801601007028a7004086078240080e02c23601007170060383c6000040280c00408501c0a008420040860780a0300e0441f607807040060381f60782d028160382c6
  | 6, 1, 1 => 0x2bc07028020381f6010072a8020040860101e01c0a008ae60107c0084c07c01601007028020041b60101e04c1207c086010070180e004ad60101e00c022b01f61241c028020a41f60d00401c0a0180160780a008790382c60100702806228086010490281607c0860900a0080e0f82360106c0080e0042c60100a00812004086
  | 6, 1, 2 => 0x101e00c062241f6010070d41300408601007018740f81f60101e2c8161181f60100717c0600408605007028020040860780a0580e0442660101e00c022c41f60781c0080e02c266010070580b0040860101e04c0e0481f60700a0080e098156078240281603823601049028160381f601c0a05879038016010072c0020381f6
  | 6, 1, 3 => 0xe8040780704c0860101e008462dc1f601007244020040860501e01c0607c0860101e0301307c0860101e028160a426607807028421d4646078070180e2d81f60100a0080c004086010070180e07401601007028020541b605c0401c0a0d408601007028022d40160700a0080e0f826601007028b40040860100a2cc0e07c016
  | 6, 1, 4 => 0x2a01e0700a0080e6010070183907c0160101e01c061d01d605c0401c0a0180860501e01c060381f60101e030130381f60101e01c481d01f60101e0281807c0860104e0280200408601007028ba0040860780a2e40e0441f60780a0080e2e0236010070285d0040860107c0084c0f81f60781c02816038266078071c0420381f6
  | 6, 1, 5 => 0x100a008650040860101e0281611840601007028560040860101e028431d41f60101e0280e0601f601007028022f00162ec04078070180e601007028130040860101e00c021bc1f60100a10c0200408607807028421900860101e1f0161301f601c0202c110040860e8040780704c0e6010070280614440605007274021d01f6
  | 6, 1, 6 => 0x10070283613c0160101e0280c0381f60101e01c0a038c360780a0080e3082660d00401c0202c016010070088a02c08601007028060040860101e01c06038c16010030088907c016010c001c06038016010070289a004086010070180e0f81d6010070287e0040860101e01cbf0381f60101e11cbe1181f601007028022f4086
  | 6, 1, 7 => 0x100702802004cc60101e1f0cb1301f6010ca028160381f60101e02802038c96010073200603801601007028c700408601007028c6004086010850080e0043c60501e01c0e1341f60101e1b8021301f60100a0083604801601c0a058110040860101e01cc50080e60780a008c4038236010070283000408607807018740441f6
  | 6, 1, 8 => 0x1007028a0004086010070080b14001601007028cf004086010ce0280200408605007274020381d60782d028020b00860d00401c0a05801601007028162280860781c028020a42660787c0084c0441f60101e008893341f60101e01c480381d601049028160382660100716c0e0043c60101e028160980860100702802278016
  | 6, 1, 9 => 0x101e028163601f635c1e02816038236010490281609c1f60782d1b0020382c60100a0080e3581f60782d028020382c60780a354020382c601003008890f81f60101e0281603826607807028d40381f6010070284d00408601c0a0081134c016010d2028160381f6078071140208c0860b4d1028020382c60101e01c0a3401f6
  | 6, 1, 10 => 0x105c0a0020383c6078070282e08c0860101e01c06038db607897028020382360101e01c02038da6078240280208c086010070085102c4060104e274020381d607807028802640860101e00c162241f605c0401c0202c086078070180e0441d6010070bc020040860100704c1f0040860101e1c0650381f601007028d9004086
  | 6, 1, 11 => 0x1007274060381d601c100080e0043c6010071200e0043c6010070080b00408607824028020382360101e00cde2241f601c0a008790380160101e01c1907c0860d0070280204401601c3d0080e0043c6010070280237401601c0a0088a0440860100a13c120040860e8040780a0582960100704c0e07c0160100a008dc004086
  | 6, 1, 12 => 0x782d0280238c2c60100704c3e07c0860501e01c0609c1f601007028060d80161241c028020382660781c0280209808601007028023880160780702802038e160780702842038e060101e00c021501f60101e01c0a0681f601007028161444060101e01c0e0641f60101e2c8021181f60101e01c06038df605c0401c0a058086
  | 6, 1, 13 => 0x10070180e004e8601c06038110043c601c580180e08c016078070f40239c3c60781c0280203826601007028160040860780a0080e3981f60107c02802004086010d11b0020382c6010e5028020381f60101e01c061d01f601007274c70381d6010070080e3901f60101e0281607c1b607803008890441f60101e11c4613c1f6
  | 6, 1, 14 => 0x10ed01c0a0080e6010072180b004086094071140203823601c0a008510444063b01e0b40a0080e6010eb02802180086010071600600408605c07028020440860100a3a80200408601007028de0040860101e028480a41f60101e028163a41f60101e01c130040860100711c0200408608821028020dc1f60100704c0e0f81f6
  | 6, 1, 15 => 0x1c0a0081100408601007028f43cc0860e804078470084660d017010070280263c807028023c4086010070288f0040860101e01c741341f6010f001c060040860101e01c060740860101e10c690381f601007028023bc0163b82201c060381f60501e0180e0481f60e8041240a0580e60100a0d412004086010070280234c016
  | 6, 2, 0 => 0x7824028f703823601007028023d81f60101e02816038f56
  | 7, 0, 0 => 0x501e01c0a0082707dc040780a0080e3fc1f70780a0a0020381107dc040780a0b80e0481f7010fe02802038fd07dc0401c700080e07c017010070280205801021c1e01c0a1080e13c1f707807028021e40e07dc043f007028020381f70101e01cfb0384f0f1cfa09407028020382370101e01c1609c0b07dc04078073e4021301f700004078070180e0758040780a3e0021181f7
  | 7, 0, 1 => 0x101e01c480381f0f1c04124070080e02c1f70101e01c0a0587507dc04078fb0080e0483c70101e01c0202c1f021c04078210080e02c1f71b40401c0a00801021c3a078070283d0080e7011031100a0080e07dc0401c0a0081f0210270e8040780700869039c6d0101e0bc160381f70101e01d010380b07dc04079000080e02c2c701007028020383e081c1e02806038120441f7
  | 7, 0, 2 => 0x1007344020380b07dd070101e01c0a0080e707807028020a41107dc04078ab00c0e13c1f70100a0580e0481f005c1e02830038120441f7010070281609c3e07dc070280209c1107c017010071e0020381f005c7701c580080e07c0170101e01c610380b07dc0407807028020390670101e01c020390507dc0441007028020381f70101e028023700e07dc1e028021080e0481f7
  | 7, 0, 3 => 0x101e01d0a0080e07dc04078070280214440707807029092481107dc0442007028020d80170e8040780702848039c044000a0080e0f82c7010070180e1301f005c170101e01c0a00808700034010070280200587707807160d90381f70e8040780711402039c0001007028022280860101e01c450086b07dc043c007274060381f701007170020380b07dc040780a0384f0481f7
  | 7, 0, 4 => 0x1007028020381f055d1008807028020dc1f7010070280204801021c3a0101e01c0a00827707807028020dc1107dc0401c0a0083e07c087010070285c008e707dc0401c0a0080e43c1f701007028022241f005c0401c0e13c0b0f81f701021028020383e07dc0401c0a0080e4381f70101e028160390d07dc6d0781c028060381f70101e01c0a0390c07dc0401c0a0080e42c1f7
  | 7, 0, 5 => 0x107d028160381f005c0407915028020382c70101e01c020380b07dc04078074500e02c1f70101e01c0a0091307dc0407807028060d81f70101e01c0a0580e081c0401c0a0080e004e8701c0a0080e044010f1c041ec0a0080e07c01701007028020381f409c04078160380b07c2c701007028610383e07dc0407807029120381f701c0a1600203823005d110100702802004087
  | 7, 0, 6 => 0x101e01c060391c07dc0401c0a0088a09c1f70101e01c0a09c5d07dc04078070080e46c1f70e8044681e01c0a009c0407807009190381f707807029180381107dc040080e02c120f81f70e80401c020380b005ca20101e01cfb0080e7011171100a0080e07dc0401c0a008660381f70101e01c910082707dd1607807160020381f70102501c0a0180e07dc0401c0a00801190087
  | 7, 0, 7 => 0x10071a8060383e07dc040784e0280209c1f70101e01c0a0180e099c0401c0a0080e0f81f7010070280210001021c0401c0a0088e1d41f70101e4000a0580e0b1c0407807028020391f70100a0580e0f81f0b1cfa07807114020382370101e01d1e0580e07dc043c007274c70381f707844028160381107dc041f407028020040871b404078160380b07dc040791d028020381f7
  | 7, 0, 8 => 0x1007028380381f005c0401c0a0080e4940170101e01c0a00801021c1e02816038460441f73e81e01c0a0082708dc04078070180e4901f748c04078070280207dc0412407028160381f70101e4880a0180e07dc3a4840401c0a0080e70780a009200381107dc04078070281607c08701007208020381f005c0407821028160381f70101e1f00a0081f021c8101c0a2000e07c017
  | 7, 0, 9 => 0x101e01c020392a07dc0401c0a170160381f7010071b0020383e07dc04078070180e4a41f70100a214020381f005c0401cd1028160381f74a03a01c0a0080e045c14078070280e13c1f70e804078070284f021c3a0101e0900a0080e748c3a0100702802005c0407824028021ac1f7010070285800801021c1e01c060381107c3c70101e49c020392607dc1e01c580180e07c237
  | 7, 0, 10 => 0x113001c0a0080e005c0401c0a008e307c0170101e4bc0a0080e07dc0401c700080e0f81f70101e01c0a4b875191c3a0101e01c0a0b80e70101e01c0a0b86b07dc0401c0a2180e07c0170101e01c470081f021c000101e00c022241f64b41e01c580080e07dc04078160380b0481f7078070082702c1107dc0401c0a4b00e4ac1f70101e008651a40e07dc6d0100a0580e0f81f7
  | 7, 0, 11 => 0x10070280203840005c040780711c021181f70101e01c020393607dc0401c0a0080e4d41f70113401c021440b07dc04078074cc020381f70101e01c0a00899021c140780a0080e0481f70e8040780a00812021c044c8440080e02c1f70101e01c6c4c40e07dc1e01c0a0f4060381f70101e028430082707dc070280e13c1107c0170101e01c690180e07dc3a0780702806038117
  | 7, 0, 12 => 0x101e028020393b07dc040793a028160381f7010070285b0381f005c043c0070280200408707807028021d41107dc04078070088902c1f70101e01c0a0080e4e5c0407807028020740870101e1f00a0080e07dc040780a0385d07c2c701132028020393807dc6d0781c028a00381f70101e01c020180e075c0401c0a0080e0d80170101e01c860393707dcee08807028020381f7
  | 7, 0, 13 => 0x110801c0a00827005c04078070286b13c1f70100a0580e0483e07dc044f407028020381f7168fa0780702802039c0a0080e0481107c0174a00401c0a0082707dc040780a3a80207c0870e80401c0a0580e005c070280209c3e0441f71dc07160020383e07dc040787b0080e02c1f70101e01c0a3781f021c04078070293c0381f70101e01c704b80e07dc3a07807028021080e7
  | 7, 0, 14 => 0x1b4040780a0385d07dc0401c0a0080e21c1f70101e01cb20580e07dc040780711c020381f70113e01c0a0080e07dc04078070289a09c1f70101e01c6c0580e07dc0401c060384c0f81f70101e01c0a1f82707dcfa07824028020382370101e01c580181f021c040780a0086509c1f70e804078070280e13dc040787d0580e02c1f70000401c06038010f180407807114060381f7
  | 7, 0, 15 => 0x78070280203811081c3a0101e028020381273e81e01c0a0b80e08dc040780a424650381f70101e028021ac1207dc0407943028020381f70101e01c700580e07dc0401c0a008890f81f70e804078ab00c02039d4207807028020381f70114101c0a5001f021c0401c0a0088e07c0870101e01c8602c1f021c04078070293f0381f70101e01c0a0182707dc04078072440e13c1f7
  | 7, 1, 0 => 0x101e01c060394707dc0401d460080e5141f70101e01c0a0c02707dc81078072000e02c1f70101e1380a5100e07dc04078070280207cef7010070180e02c1f005c041f40a0580e0f81f70101e01c0a2800e099c0407807028020381d70101e028160382907dc0401c0a0388a13c1f70100717c02038010f1c040780a0d41207c0874402201c0a0080e081c041ec0a0080e0f81f7
  | 7, 1, 1 => 0x101e01c582680e07dc04078070e00e02c1f70101e1380a0384f07dd4c0101e01c0a0081f70101e52c070180e07dc040780a3a8020381f707807028020394a07dc0407807524020381f7010f0078070181f021c0401c0a0388c07c0170e80401c020380b0f9c044681e01c0a0181f70e8040780702948039c6d0700a0080e07c0170101e244020381207dc0401c5f274020381f7
  | 7, 1, 2 => 0x10075440a0080e07dc000100702802144406540040780753c02039c04028020388a0481f73e81e01c0a0384f08dc04078070292e1900870101e0280e1741207dc0407807160060381f701007028020d81f005c04078075380a0081f70101e01c021314d07dc0005c0401c0a0080860101e01c0a23c1f021d230e804078070080b7078070281609c1107dc7707807160160381f7
  | 7, 1, 3 => 0x101e01c02038b707dc8101c0a2000e0f81f70101e01c0a31c2707dc0407807008e302c1f70101e01c0a0081f55dc0407807029560381f70101e028160395507dc044d007028161441f701007028022380e07dc04078072180e02c1f7011321100a0580e07dc0401c0a0080e5501f70790002802038110b1d11078070295313c1f70101e01d520080e07dc6d0781c0bc020381f7
  | 7, 1, 4 => 0x7807028610381107dc0407824028060381f73e81e028020381208dc04078070080e02c407010075640a00801021c040780a0d40e0481f70101e01d580080e07dc4901c0a0080e0441f70101e0287e0381f0b1d10088070280207c0870101e01c0a0588907dc0401c820080e0f81f7440220840a0080e07dc1e01c0a0081107c087078070384f02c1107dc1e0840a0080e0441f7
  | 7, 1, 5 => 0x1c0a170020381107dc043c01e01c060381f748c040780702802495c073440a0080e0441f70101e028430384f07dc040780716c0e02c1f70115e01c0a0080e07dd230e80401c0a0083e7010070180e0f94507dc040780a0095d0382c74441e0280254c1207dc0401c0a0e00e0f81f7010075700a0080e005c040787b028160381f70101e01c0a0395b07dc0407807028020395a7
  | 7, 1, 6 => 0x101e028060481f021c0407807028925841f70780a008421940e07dc04078071200e1301f701007028860383e07dc17010070280209c1f70101e028280081f021c040780a0080e5801f7078020380b0481107dc0401c0a0389307c0170e804078070580e02dc043c007274021d01f70101e57c0a0080e07dc043ac0702802004087010070280209c23005c0401c0a0080e098017
  | 7, 1, 7 => 0x780a0580e0441f0b1c04078070280e5941f70780a590020381107dc040780a1940e13c1f70101e01cfb0180e0f1c0401c0a0080e0f84070110801c0a0384f005c04079630284613c1f70101e01c2f0080e099d28010070280e13c1f70e8140780702802039c070280e13c3e0441f70101e01d620080e07dc0407807028020dc207010070280238c3e07dc04078070285b39c1f7
  | 7, 1, 8 => 0x101e01c820580e07dc0407807028de2241f70101e028300481f021c0401c0a574160380170000401c0a0080102191008807028020381f7010070285b0383e07dc1e01c6a0180e0441f70101e02802039670b1c1e01c0a0080e0441f70101e028300580e07dc0407807028020396670100a170280080e07dc1e01c0a108060381f70101e01c0a0301f021c0407807028a009c1f7
  | 7, 1, 9 => 0x101e01c0a0096b07dc0407807028025a8087011080280203812005d280100a0080e0481f705c0401c0a0080e0f1c0a0080e0483e0441f701c0a0f4020381f005c3a01007028160383e70104901c0a0082907dc0401c021a40e07c0170e8070280203811005c0407807058320381f70101e01c020396907dc040780a0580e5a01f70101e01c0a0c41f021c040780700c021d01f7
  | 7, 1, 10 => 0x101e01d6e0080e07dc04078ab00c060381f71680401c0a0080e005c040780a2680e0481f70101e028280080e07dc6d0780a0580e0441f70101e0287e0381207dc0401c0a008515b41f7078071b0020381107dc04078070388c02c1f7000040780704c1f0218040780a11c021181f71b41e070020380b07dd230e804078070281670101e01c0a09c4d07dc04078075b0020381f7
  | 7, 1, 11 => 0x1007028480381f005c045047b029400381f70101e01c0a058e307dc0401c0a008010f00870102501c020380b07dc0407807028025c01f70501e1380a0080e07dc1e01c700080e0441f701007114020381f005c3a0101e01c0a0086b70101e01c0a0096f07dc0401c020180e0043c70101e028060381207dc04078070083602c1f70101e028350301f021c0407821028020dc1f7
  | 7, 1, 12 => 0x7807028025cc0e08dc040780a0c00e0481f71b41c028020383e07dc0401c0a0083e5c81f7010070280209c1f005c3a0101e01c910080e7010070180e02c3e07dc040780a5c4160381f70101e01c472f80e07dc1e4002d028020382c70101e01c0a0580e101c07028100080e07c017010070280e13c01021c0458c07028020040870101e01c0a0300e07dc3a0101e01c0a0d4087
  | 7, 1, 13 => 0x100a0080e04801021c000101e01c130381f60101e1100a0581f021c0407976028020381f70e80401c0a0080e229c0401c0a008360f81f70e804078070280e175c0407807028d909c1f70780a0580e0481107dc0401c0a0080e0981570e8045d40702802039c1e01c2d0280207c087010070280e2303e07dc04078070280e0c41f70101e01d740384f07dc04078071600e1341f7
  | 7, 1, 14 => 0x1641e01c0a0080e07dd3401c0a008510441f74c844028020381107dc04078075ec060381f70101e028350300e07dc04468070280207c0170101e028020384b07dd7a0100702802004087078070180e1301107dc04078070389302c1f70101e028020397907dc0407807029780381f701c2d3440a0080e07dc04078070bc0209c1f70101e01c020380b099c04078070180e5dc1f7
  | 7, 1, 15 => 0x10f001c9d0580e07dc04078070181f0f0087010f0078070384d07dc17010070280e13c1f70101e5f80a0080e07dcfa07807028021ac2370e8040780702835039c1e01c0a008890441f70101e028c70381207dc0401c0a0080e0043c7010070280e13c23005c3a0101e1380a0080e701097028020381f005d7d07807028020381f70101e01c020397c07dc6d0101e028160a41f7
  | 7, 2, 0 => 0x100a0080e04823005c6d0781c028160381f70101e01d091c09207dc0401c0a0080e0f8267078070b40a0080e07dc1e01c0a354020381f70101e01c583640e07dc0401c0a2600e07c0170101e01d820080e07dc1e1f40a0580e0441f70101e01d810080e07dd280e80401c0a0080870118001c0a0080e07dc3a4441e01c0a0095370100a0080e0497f07dc1e1ec0a0080e0441f7
  | 7, 2, 1 => 0x101e0282713c1207dc0407807028160d81f7010070284f07c01021c1407807028060381f70e8040780702806021c040780a0080e6101f70101e1100a0580e07dc170100a0080e0481f701024028020381f005c04078070280260c1f70101e00c020381f155c1e01c3d0080e02c1f7010070280e24c3e07dc0401c0a0080e004e07010ee078070180e07dc3a078070080e02c117
  | 7, 2, 2 => 0x101e01c0a62c0e07dc07028060381107c0170101e028160381f629c0407807624060383c7010070282e0381f005c040780a2800e0481f70101e028024800e07dc0407807620060381f7078070283d008e707dc1e01c2d1b0020381f761c07028020398607dc1e01c580080e07c5770101e01c0a00836005c0409407028160381f70101e01d850080e07dc3a0101e028430080e7
  | 7, 2, 3 => 0xe8040796302802119c046401e01c060381f70101e01c0a0080e63dc070283d0080e0f81f7010070280209c1f409d280e80401c0a0080e70118e01c0a0080e07dc0401c021a40e0f81f70e807028020383e045c0463407028020381f701007028026300e005c04078071200e02c1f707807208020381107dc04028020481f0040870101e01c060381f0f1c043c007274020381d7
  | 7, 2, 4 => 0x101e01c0a0580e099c3a0101e01c0a1f80e70101e0280e1341207dd9501c0a0080e6501f70101e01c0a64c0e07dc0407807028020740f701c0a008420381f005d230e81e01c0a0081170101e01c0209c0b07dc0407807029920381f74402201c0a0e00e07dc3a0101e028021940e7010073ec02038010f1d10010070280200408707807028380381107dc040780702802644087
  | 7, 2, 5 => 0x101e01c0a00820021c1e01c2d028020382c701007029400399b07dc04078210280203820701007114020383e07dd9a07807028020381f707807028066640e07dc1e01c0a2180e0441f70101e660070280207dc0401d97028020381f7010070280e13c1f005c3a0101e01c0a0180e70101e01c0a0186b07dc040780a6580e0481f70e804078070289a039c0401c0a29c0e07c017
  | 7, 2, 6 => 0x10070280209c3e07dc3a0101e01c0a0c00e70101e01c2f0384f07dc042ac030080e07c0170101e01c0a0099f021c1e01c0a0080e0444070119e01c0a0080e07dc0407807244060381f70101e6740a0080e07dc044681e01c0202c1f70101e01c0204c1f021c0401c0a1200e0f81f70799c01c580080e07dc1407807028c70381f7078070280238c1107dc040780700c020381d7
  | 7, 2, 7 => 0x101e0bc020381207dc04079a200c020381f70101e4000a0082c021c0401c0a0080e6841f70cc040780a0580e07dc040780a3640e0481f7078070283d0580e07dc0407807058690381f70e81e01c0a0580e045c1e01c0a008670441f701007028060388a07dc040780a294020381f72a0040780702802039c1e01c0a16c0e0441f70100a0080e0481f005c0407807245a00381f7
  | 7, 2, 8 => 0x11003440a0080e0b1c3a0101e01c0a31c0e73e81e01c0a0180e08dc04124070280207c0870101e01c0a0080e081c6d0780a0080e3081f70101e01c0a039a507dc040780713c0b07c0870101e0840a0081f021c3a0101e01c0a6900270101e090020380b07dc040780a0a05b0381f70111a01c0a0083e07dc040784e028060381f701007029a30080e005c0401c6a02802004087
  | 7, 2, 9 => 0x10070285c0081f021c04078070287413c1f7010072a8020381f005c046a007028020381f70101e01c2e0380b07dc0401cd10280207c0873c81e01c0a0080e08dcf001c9d0080e0441f70101e02816038230b1c0407807028380dc1f70101e01c0a69c0e07dc0407807008130381f70101e01c0a009a607dd11078070280654c1f70101e01c0a1841f021c0407807114160381f7
  | 7, 2, 10 => 0x101e01d1e0080e07dc040900a0080e0f81f701134104070280207dc040780a019ae0381f701007028026b40e07dc170e80401c0a0080e70e8046b01e01c0a009c04078076ac0e02c1f7078070280e2301107dc040780202c1207c0870101e01c0a0582707dc040780a10c800381f70101e1f00a0082707dc1e01c060380b0441f70101e01c0a6a84f021c0401c0a0080e6a41f7
  | 7, 2, 11 => 0x101e028026a812021c0401c160380b07c01709407028020381107dc040780a0581f0b0087010070280e13c1f409c040780a008740481f7011b1028160383e07dc0401c0a6c0020381f70101e01c0a4040e07dc0407900028020382c707807028020d81107dc3a0101e01c0a09c4f707807008420380b07dc0401c0a13c3e07c0870101e028430180e07dc0407807028066bc1f7
  | 7, 2, 12 => 0x101e01cfb008e70f1c040784e028c70381f7010070282e0383e07dc0412407028020381f70101e01c0a4b80e381c04078071a80607c0870111a078070281607dc04078070384f02c1f70e80407807028a0039c040780711c0209c1f70101e01c690381f191c0407821028020381f70101e01c0e1341f0f1c04078070280e6d0647011b30780702802039c04079b200c020381f7
  | 7, 2, 13 => 0x10070088e1a40e07dc04028020483e07c0870101e58c0a0184607dc0401c5f0180e07c0170101e01c0a6e00e07dc040787c160020381f74a00401c0a0180e07dc1401c0a0080e07c0170e80401c0a00801021c04078ab0080e3341f701c0a0180e0f81107dc0401c0a009b707c0170101e6d80a0580e07dc1e01c24028020382370101e029b50080e07dc040780a0580e07c607
  | 7, 2, 14 => 0x101e01c6c0081f021c07028021080e0f81f70e804078070280e135c04078070280209c1d7010073ec020383e0f1c3a011b901c0a0080e70100a0080e0481f409c0407807028e713c1f7010070285c0080e07dc040780a1b8060381f7010073440a0080e07dc040780a194060381f70101e4006c0080e0b1c3a0101e0280209c127078070b40a008e307dc044200702806038017
  | 7, 2, 15 => 0x101e0900a0580e07dc0001007028020d8016010073446c0080e07ddbd07807160020381f701007029bc0383e07dc04078071c00207c0870101e01c0a0080e6edc0401c0a0384f0f81f7078070280e24c1107dc6d0781c028020a41f70101e01c0a3782707dc1e01c0a0080e0442671b4041240a0580e07dc6d0101e0281607c0870101e01c0a0080e6e9c04078020380b0481f7
  | 7, 3, 0 => 0x1007028022382707dc04078072182702c1f70101e01dc30080e07dc04078074b869038647079c201c0a0080e07dc04078070284f0040870101e0840a7040e07dc04078071c80207c08748c04078070284f07dc040780a0580e07c2c70101e0280239c1207dc040780a590020381f70101e01c580182707dc0407807700060381f70101e029bf0080e0b1c3a011be01c0a0080e7
  | 7, 3, 1 => 0xe80407807028d9039c0401c0a0080e005c6707807008690381107dd230101e028020481f7010070280603801021c040780a0581207c087010070283507c01021c77078071600207c0870101e01c0a009c507dc0402802038120f81f70101e01c0a1d81f021c0407807009c402c1f70e80401c0a0080e005c0401c0a0086b07c0170114101c0a5002707dc042ac030080e0f81f7
  | 7, 3, 2 => 0x101e7280a0080e07dc043c01e01c0609c1f7011321100a0081f021c04078070080e7241f70e804078070bc02039c1e01c0a108160381f75403a0101e01c06039c04078073ec160383c7011c801c0a0080e07dc6d0101e028160381f70101e01cb20080e07dc0401c910080e07c0170101e01dc70080e07dc04078071b0020381f70782201c910080e07dc040780a00812004087
  | 7, 3, 3 => 0x101e01c0a4b827191c000101e028160a41f601014078070180e07dc040780a0580e73c1f7011b102802039ce07dc04078070288f09c1f7010070280e1741f005c040787c0280e13c1f707807029cd0381107dc047300702802004087011321100a1840e07dc04078071c0020381f70101e01c0a00829099c040780772c020381f70100700c02038010f1c1407807028021d01f7
  | 7, 3, 4 => 0x101e1f40a0581f021c1e01c0a1200e0441f7011d91100a0080e07dc040780a008127601f70101e01dd70080e07dc0407807758020383c77541e01c580080e07dc040787b0280207c0870101e01dd40180e07dc1e0283d0a0020381f7011d301c0a0080e07dc0474807028020040870101e7440a0080e07dc1e01c450080e0441f70101e01c720080e07dc0407807029d00381f7
  | 7, 3, 5 => 0x101e028160381207dcfa01c0a0080e08c0174402201c0a0082707dc0401c0a0d40e07c017078070280209c1107dc1e01c1c028020382670501e01c020380b07dc3a0101e01c0202c0870101e01c780080e07dc7707807160020381f70101e2ac030580e07dc0401c0a0180e08c0170101e01c0a1d80e07dc041380a0080e07c0170780702802039da08dc040780702838038207
  | 7, 3, 6 => 0xe80407807028021d1c044c844028020381f70e8040780a0384f049c0407849028160381f77881e01c580080e07dc04078070080e7841f70101e02802039e007dc04078070280277c0870101e028160381f779d1101c0a0095307c0170100702802039dd07dc3a0110401c0a0080e70101e01c0a009dc07dc040780711c0e13c1f70101e01c0a76c0e07dc1701007028060381f7
  | 7, 3, 7 => 0x101e01c820081f021c0401c9d0080e4a41f70101e0280609c1207dc520101e01c0a0080e701007028f45000e07dc81078070288007c087010070280607c01021c04078470080e0481f74411a088070280207dc040780a0a00209c1f74681e01c0a0081107dc04078070280e13c1d70101e1fc070280207dc047300702802038017010070580e02c3e07dc070080e02c1107c017
  | 7, 3, 8 => 0xcc1e0700a0080e07dc04078070086b02c1f701c0a008422380e07dc0407807028027901f70e80401c0a0080e409c040780a0080e2e01f70101e01c0a0e01f021c0407821028380381f705007028020383e07dc3a01007028020f80870100a10c020381f005c0401c0a0080e0045570101e1ec0a0080e07dc1e01c0a1080e07c64778c040780a0580e07dc040780a4fc0e0481f7
  | 7, 3, 9 => 0x1007028560381f005c0401c0a2380e13c1f7010070280250001021c04078070288607c0870101e028de0381207dc04078071f0021301f70101e01c860180e07dc0401c0a059e60381f70101e0283009c1207dc04078070d40b07c0870101e4000a008e30b1c0401c0a009aa2280870101e2ac033780e07dc040780a0080e0481d70e804078070080e02dc04079e500c020381f7
  | 7, 3, 10 => 0x781c02802038230b1c0401c0a1f80e07c0170101e160060381207dc1e01c0a13c1107c0870e804078070280239dc1e0900a0080e0441f70101e1380a0087407dc0401c0a0080e2f41f7010490700a0080e07dc04078070284f07d5770100a008650381f005c0401c0a008013c40873e80401c0a00801021c040780702802039e8779c040780a0580e07dc0458c0a0084607c017
  | 7, 3, 11 => 0x1007028021ac3e07dc1e01c0a0b80e0441f70101e01c0a16c1f021c0407807208020381f7010070080e2280b07dc0401c0a0095d038017010073440a008e307dc04078070385d02c1f701007028060381f005c04078070280e7b01f7010070280202c01021c04079eb028020381f70101e01c0a00840021c04078077a8020381f77a4040780a0580e07dc0401c0a2680e07c017
  | 7, 3, 12 => 0x101e01c060394507dc0401c02039ef02c0170501e01c0a0580e07dc3a0101e01c0a05808701007028350f81f021c04078077b8060381f70101e01c0a00846101c040780a0081207d577010070280209c010f1c04079ed028020381f7078070292e1080e191c3a01007028020383e701141029400381207dc04028022380e0481f70101e01c020c80e07dc04078860380b0481f7
  | 7, 3, 13 => 0x3e81e01c020380b08dc040780a00c020a41f70101e01c350380b07dc04078077cc020381f70101e7c80a0080e07dc1e01cfb0080e0443c701007028300381f005c0401c910080e0f81f7010070285c16c0e07dc0401c0a7c40e07c0170101e028850080e07dc04078070bc060381f7078077c00a0080e08dc040784e0080e02c1f748c3a0101e01c0a009c1e028020481107c087
  | 7, 3, 14 => 0x102501c0a0080e08dc043c0072740207c08701007029f40080e07dc04078440281609c1f70000401c0a13c01021910088070280e13c1f70101e0288f0381207dc1e01c0a0384f0441f7010070280e1743e07dc04078076fc020383c701c0a0580e0441f005d11078070095302c1f7010f0078060381207dc0407807028860381f7078070b40a0082707dc04078073e4061301f7
  | 7, 3, 15 => 0x101e01c6c008e307dc040780a0c00e7dc1f71b4490700a0080e07dc1e2ac030080e0441f701007028c70381f005c6d0781c0280207c0870104e028020383e07dc04078070180b07c0870d004078070284f07dc04078075644c13c1f74a0047d80702802039c04078fb0a0020383c70100716002038010f1c047d444028020381f70101e01c0a0080e101c040780a4b80e048647
  | 7, 4, 0 => 0x44022028020381207dcfa01c0a0080e0f82370101e01c0e1304d07dc1e02802038120441f70101e028020582907dc3a0101e01c0a0580e70101e01dfa0080e07dc0401c0a0d40e0f81f70101e01c021a47507dc04078070288c07c0870101e10c020380b07dc0407807028161ac1f70501e01c0a0080e075c0407807009f94701f7010070080e02df807dc3a0101e1f00a0080e7
  | 7, 4, 1 => 0x101e01c0203a0107dc048001e01c060381f70101e01c0a019aa021c04078077fc0e02c1f70101e01c0a0d401021c0407844028610381f70780702802039fe07dd280e80401c0a0082770101e01c0a0187407dc040780702802039fd7078077f0060381107dd1101c0a009530f81f70101e01c0609c1f0f1c000100a008120040860101e028280384f07dc04078070280e7ec1f7
  | 7, 4, 2 => 0x110801c020380b005c04079630084602c1f70101e028160381f099c04078078140e02c1f74a00401c020380b07dc040780a008c40381f701c020380b0f81107dc040780a810020381f70101e028025ac1207dc0407a03028020381f70d0040780a0081207dcec0101e4000a0080e70101e01c910580e07dc04079590084c0481f70102501c0a0081f021c048080702802038017
  | 7, 4, 3 => 0x101e01c7e0380b07dc0482c07028020381f70101e01c0a0a44f07dc0401c0a0580e2281f70101e01e0a0080e07dc043c007274020381f70120901c0a0080e07dc0407a08028020381f7010070282713c1f005c3a0101e01c0a018277010ca01c0a0080e07dc0401c0a0183e07c0870101e008650380b07dc04078070280281c1f70e8040780711c02039c0407807818020381f7
  | 7, 4, 4 => 0x101e01c0a00826021c04078070280e2301f70101e1380a0580e07dc040780702a0c0381f7010070290900801021c0401c0a018660381f71b41e0700a0080e07dc04078070180e02c1f701007028a00381f005c0401c0a33c0e07c017010ce028020381f005c040780717c020383c70782d028020381f0b1c04078072680e02c1f701007028060381f409c04028430080e0f81f7
  | 7, 4, 5 => 0x1163028021183e07dc04078070280639c1f70100783c0a00801021c0001049028160381f60101e028020a41207dc0483807028020381f73c014078070180e07dc040780a10d2e0381f73e81e01c0a0580e08dc04078070283713c1f707807114020381f08dc04078070080e8341f70101e01c0a24c1f021c3a0101e01c0a3780e70100a008270481f005c041240702802038267
  | 7, 4, 6 => 0x101e01c0a31c7407dc3a0101e01d4e0280274a123010070280207dc0401c0a0384d07c0170102501c0a0080e07dc0401c0a0384f0043c70101e848030080e07dc04078070c00e02c1f70113401c0a00851101c040782d028020382c70101e8440a0080e07dc04028021940e0f81f70101e01e100080e07dd11078070281654c1f70101e01c2f2800e07dc3a5300407807028027
  | 7, 4, 7 => 0xe8045040702940039c040780a008370481f70e80401c0a0088e039c1e01c580080e8501f70121301c0a0080e07dc0401c020380b0040870e804078072180e02dc0401c0a0180e0f81f70102201c0a00801021c040780a5e00e0481f7078070580e02c1107dc040780a424920481f7010070289a0383e07dc0401c0a1f80e0f81f73b0040780a0580e07dc3a0101e01c580180e7
  | 7, 4, 8 => 0x101e01c0a01801021c04078070086907c0870e81e01c0a00811021c0407807860020381f70100a0080e048010f1c0485c07028020381f70101e01c0a00827081d230101e01c0a0181f70121601c0a0080e005c3a0101e01c0a009577078070b40a0384f07dc0407a15028021181f72041e01c822000e07dc0401cd2028020381f701007028020380126dc040787c028021301f7
  | 7, 4, 9 => 0x782d028020381207dc3a010f0078070180e70101e4880a0080e07dc04078070280e24c1f701007028300383e07dc040780731c0e02c1f70101e01c0a0080e099c000101e11c021181f6010070280203a1b07dc040784e028020381d70100702a1a0080e07dd110101e01c061301f7078070283d0081f021c8101007028020040870101e01c0203a1907dc040780a10c160381f7
  | 7, 4, 10 => 0x101e01c0a1201f021c04079000280209c2c7010070080e02c23005c04078070080e8741f7010070bc020381f005d2801007028020380170101e028650580e07dc04078070180e8701f70101e01c450081f021c0442007028160380170101e58c0a0584607dc3a0101e01c0a23c0e701007028d90381f005d2801007028160381f701c0a0580e0f81107dc070283d170020381f7
  | 7, 4, 11 => 0xe81e01c0a0080e045c040780a0580e3f41f707807028021ac1107dc04078070280203a1e735c1e01c0a0080e08dc0401c0a31c0e0f81f70104901c0a0082707dc040780709c4f02c1f70101e0840a0082707dc044d0070280200408707807028800381f265c040787c028060381f705c0401c020380b07dd280e80401c0a0384f70101e1f00a2680e07dc6d0101e02816038267
  | 7, 4, 12 => 0x7807028021087507dc04078060381207c3c70101e01ca00380b07dc1e01c0a0d41107c0872880401c0a0080e005c1e01c0a00a218801f70101e01c0a03a1f07dc1e01c0a0f4020381f70101e0a0020381f0f1c04078070180e07c9b707824028020381f08dc040796311c021181f70e9100880702802039c04078070286109c1f7010070280213c01021c0407807008690381f7
  | 7, 4, 13 => 0x101e0082702c1207dc1e01c0a0b80e07c2370101e01c060387407dc040780700c022241f74402201c910080e07dc043c01e138060381f7078070280203a2407dc0401c0202c1f00408707807244020381107dc340e804078070280270101e01e230180e07dc3a0101e01d590084c70101e01c0a8880e07dd280e80402802038127010070285c0082707dc0401cd10280209c1f7
  | 7, 4, 14 => 0x35c040780a0580e07dc1e01c0a0385d0441f7010070282713c3e07dc0407807028162781f70101e01c0e1340b07dc0407824028020382370e8040780a0a002039c0407807114020381f7010070280203857005c048a01e01c060381f70101e0281603a2707dc0407a26028020381f70101e01c0a1d44f07de2507807028020381f70100a008dc0381f005c040780711c060381f7
  | 7, 4, 15 => 0x101e01c0a0180e075c04078070280e8b01f70101e1ec0a5000e07dc1e01c0a040020381f705c0401c0a00801021c040780a0582707c2c7010ee01c9d0080e07dc0401c0a009aa004087010070281603801021c040780a0a22b0381f701007028021d01f005c07028020388a0441f70100a0384f0481f005c04078070180e07e2a70e8040780a0180e049c1e01c0a0080e8a41f7
  | 7, 5, 0 => 0x7807028350381107dc3a0101e028300381270110001c0a00801021c3a010070280209c017010f001c0203a3007dc04078070080e8bc1f70784e028020381107de2e07807028020381f7010070294f0080e005c040780a1940e07c647010070285c0080e0f1c040780a008750481f701049028030080e07dc04078071a80609c1f70101e01c0a03a2d07dc0401c0a2800e0f81f7
  | 7, 5, 1 => 0x101e01c6c0082707dc0401c0a0384d0f81f7010070080e02c1f005c048a0070080e8c81f70101e01c0a0384f081c0407807028a307c087444040780702802101ca20101e01c060381f70101e0900a0081f021c0402802238650381f700014078070180e07d80001007028350040860e80407807028020a5c0401c0a0096a1441f701c0a0080e8c411005c040280209c120f81f7
  | 7, 5, 2 => 0x1049028020580e07dc3a0101e01c0a0083770101e01c700082707dc04078070280607d5770101e01cd90380b07dc04078070282e07c0870123501c0a0080e005c0407a34028160381f70101e25c0a0080e07dc0401c0a238060381f70101e01c0a8cc0e07dc0401c0a0580e08c0170e8040780702909249c044681e01c0a0081f71b4040780a0582707dc043ac44028020381f7
  | 7, 5, 3 => 0x101e4000a0384f0b1c000101e0280c07c08607807028021081f021c0407807028c70381d70101e0292e1940e191d2101007028020381f70100702802038012b5c04078073ec020f00870101e01c910083707dc040780a69c0e0481f70101e58c0a23c4607dc1e028430080e0441f70101e0280203812081c1e01c0a0181107c087010070280239c1f005c1701007028160381f7
  | 7, 5, 4 => 0x7963028021181107dc0401c0a3640e0f81f7010073ec5c0080e0f1c04124070280e13c1f74a007028020381107dc04078070284f07c0870101e0840a0384f07dc040780a058270481f70101e0900a0080e07dc0407807028028d808748c0401c0a0081f005c3a078070b40a0080e70781c028020381f099c0401c0a0581f0040870114101c0a00801021c77078071600209c1f7
  | 7, 5, 5 => 0x7807028060381107dc04078ab00c0207c087010070285c0384f07dc04078070280e8e81f7078070289a0381107dc0401cd10280e13c1f7078070287e0381107dc044c8440280209c1f7010070bc020383e07dc3a0101e1100a0580e70780a008650381107dc041100a0080e8e41f70101e6c40a0580e07dc1e01c0a0080e8c6387420070280203811005c0401c0a0080e8dc1f7
  | 7, 5, 6 => 0xe804078070180e0f1c040780a1840e0481f70101e1ec0a0082707dc0407807029ab0381f70101e01d592684c07dc3a0101e028160384670101e01c026a80b021c041240a0080e0481f70101e01c021d00b07dc040786c0080e07c2c70101e028020481f021c040780e13c0b0481f70000401c0a0180102180407807028028ec1f74402201c0a0180e07dc040781c02802038267
  | 7, 5, 7 => 0x78070280254e3e07dc0401c0a0580e07c0170101e8f40a0580e07dc0401c0202c3e07c0870101e01c060381f2b5c1e01c0a0c00e0441f70100a170020381207dc1e01c0a8f0020381f70107c028020381f005c043440a0080e0481f7000040780a0300e07d81e01c0a008420381f70101e1f40a0582707dc340101e01c0a0181f70101e01d590184c07dc04078073ec020383c7
  | 7, 5, 8 => 0x10070280290e4207dc04078070bc160381f701007028026a83e021c040780a0080e905de70101e0281603a4007dc0401c0a008740f81f70100a0384f0483e07dc0702802038110040870e8040799801c0a009c040780700a3f0381f70e80401c0a0384f005c0401c5f028020040870101e0290910c9207dc0401c020380b07d0270101e028280180e07dc3a0101e01c0209c0b7
  | 7, 5, 9 => 0x101e01c0a0182907dc81078070288009c1f70101e01c0239c0b07dc040786a0180e0481f70101e9180a0080e07dc0401c0a0182707c0170101e028020381207dc1701007028020390270101e01c6c0384f07dc3a0101e01c0a0087570101e028030088907dc04078070280203a4570101e028f80584607dc0401c470080e07c0170101e2ac030080e07dc040780702a440381f7
  | 7, 5, 10 => 0x11031100a0580e07dc0401c020380b0f81f701007028020381d005c04078070283809c1f7078070283d16c0e07dc04078071c00e13c1f7010070280203899005c3a0100a0080e0480170e80401c0a008270f9c04078077f0060381f70101e474020380b07dc0407915028160381f791c1e01c0a0080e07dc1e01c0a31c0e0441f707807028161e40e07dc04078072080209c1f7
  | 7, 5, 11 => 0x10070283500801021c0401c024640e0f81f70101e01c0202c01021c04078070288609c1f70780702802038b607dc0407807028060dc1f79281e01c0a0080e07dd230101e01c0202c1f701c0a0080e04423005c0401c0a3780e07c0170101e01c1602c1f021c040786c0080e0481f70101e7440a0384f07dc1e01e490080e0441f71b41e0700a0080e099de90101e9200a0080e7
  | 7, 5, 12 => 0x101e01c0a0587407dc0401c0a00801178087010eb028020381f181c14078070280207c087078070282713c1107dc0401c580180e07c0171dc1e01c580384f07dc1e08807160060381f7010070280239c3e07dc07028022000e08c0170101e1c0020381207dc040780792c020381f70501e01c020180e07dc0401c0a0180e0043c70101e01c0a009c407dc1701c0a0080e0441f7
  | 7, 5, 13 => 0x11321100a0384f07dc1e01c2d028060381f70101e01c0a16c2707dc0408844028160381f70101e01c3504c1f021c0401c0a009e60381f7078079380a0080e07dc0401c860380b07c01707a4d01c0a0080e07dc1e01c0a2800e0441f7010070280203a4c07dc1e01c2d0287e0381f71dc0401c0a00801021c04078072a8020381f70101e01c0a059aa021c04078070280209c407
  | 7, 5, 14 => 0x101e01c0a2244f07dc1e0280209c120441f748c0401c0a0083e07dc040780794c020381f71dc1e160020381207dc3a0101e01c0a0582770101e0281603a5207dc0401c0a0583e07c08707807944580080e07dc07028020441f0040870101e01c0a2d01f021c0407a50028020381f70e8040780702a4f039c044d0070285113c1f70101e01c910080e081c0401c0a0081f005577
  | 7, 5, 15 => 0x10070280203801409c04078070580e02c1f7078070280e1341107dc04078070280296c1f70101e1ec0a0384f07dc1e01c0a0080e9681f70101e01c0203a5907dc040787c0080e02c1f70101e01e580280207de5707807028020381f70101e01e560080e07dc0401c0a0580e07d02735c1e0700a0080e07dc0401c0a0083e0040870101e02a550381207dc04078030080e9501f7
  | 7, 6, 0 => 0x101e01c0a009b707dc0401c0a00811004087010070288f0381f005c04078ab00c022241f7000040780a0580e0998040780a97c160381f70101e01c0a00a5e07dd119741e01c0a0081f701134028021441207dc046f41e01c060381f70101e9700a0080e07dc04078074f00e02c1f70101e0180e1301207dc043c0070180e07c0170101e028020301f021c04078070180e07c1d7
  | 7, 6, 1 => 0x10f001c9d0082707dc04078070281639c1f70780702a6403a6307dc0401c0a4b80e00464701007028020e41f005c040780a008890481f70101e01c5f0180e07dc3a0104901c0a0080e70101e01c0a00874075c1407807028020381f70e8040780702802021c3a0101e01c0e13c0b707a6201c0a0080e07dc3a0101e0840a0080e70101e01c0a00a6107dc1e01e60028020381f7
  | 7, 6, 2 => 0x1b41e0700a0082707dc0407844028480381f70e80401c0a17002039c0401c0a3d00e07cf370101e01c0609c0b07dc04078072440207c0870e80401cd102802039c0407821244020381f70101e01c3504c0e07de660101e028160381f70001e0b40a0080e0b19280e80401c0a0180e73c807028020381f3c5c0401c0a008800040870e8040780702861039c040780a9940e0481f7
  | 7, 6, 3 => 0x1007028022281f021c04078072080e13c1f70101e01c0a1741f021d230101e01c0a0581f70101e028021947507de68078070080e99c1f70e804078020380b049c070700a0080e08c0170101e01c0a09c8c07dc0401c0a0580e0f81f7010070280201801021c07028020381107c0170102501c450080e07dc041f00a0080e0f81f70101e01c026240e0f1c0407807028a00a41f7
  | 7, 6, 4 => 0x101e01c0a0080e9a5c3a0101e028160382c70101e01c0a0187507dc1e01c2f0080e0441f70101e01cde0380b07dc040780a1200e1181f70102501c0a0082707dcbb0101e01c0a0080e70101e028020300e07dc0401c0a0096a0040870e80401c0a0384f0f9c34010070280207c01707807028d90381107dc0401d590084c07c0170101e01c0a05801021c04078070080e02c1d7
  | 7, 6, 5 => 0x10070280609c3e07dc0401c0a0080e9c00170101e9bc0203a6e07dc040780702802038f570e804078071a806039c3a0101e01c0a0080e70101e01e6d0080e07dc040784e0280207c0870100a0a0020381f005e6c07807028020381f70100711c020383e07dc0407807028ba07c0870101e9ac0a0080e07dc0401c0a008013cc0870101e01c0a00a6a07dd230e804078070284f7
  | 7, 6, 6 => 0x101e028380381207dc0407807028e313c1f70101e01c910080e07de7507807028020381f7010f0078070187407dc04078079d0020381f70e80402802038120f9c049cc07028020381f73e81e01c0a00823021c04078820080e0481f70101e00c020388907dc810780a2000e0481f70101e01c0a0080e9c9c04028060381207c0170101e9c40a0080e07dc1e01c0a009990381f7
  | 7, 6, 7 => 0x101e1f00a0580e07dc3a1b4040780a0580e70101e01c0a0384f101c0401c0a9dc0e0f81f70e804078071b002039c04078070280209c2670102201c0a0080e081c04078070080b07d577010c001c0a0080e005c04078075580e02c1f701007028020383e075d230e8040780a0081270114101d400380b07dc0401c022380e02c1f70101e01cfb16c0e0f1c04078079d8020381f7
  | 7, 6, 8 => 0x101e0900a3dc0e07dc040780a008e30481f70101e01c0a0180e081c3a0101e01c700080e70101e9e4070280207dc040780a2180e0481f7010070700a00801021c0401c0a0080e2281f70101e01c0a9e00e07dc040a807028020381f70101e01c0a09c9307dc0401c0a0082907c01701007028de0383e07dc04028300381207c017078070080b0441f021c040780702802038c17
  | 7, 6, 9 => 0x101e0280203812101c040784e028020381f701007548020383e07dc04078079f0020381f70101e01c0a2e80e07dc1e01c0a009aa0440870101e01c0a04c1f021c040780702a7b0381f701007029092481f005c04078070280203a7a707807028021d01107dc0401c0a0080e7bc0170780a0384f0481107dc040780a10c0207c08701007160060383e07dc170110801c0a0080e7
  | 7, 6, 10 => 0x1c0a0083e0441f021c040780a0080e9f81f70101e7c00a0080e0b1c0401c0a0083e07d5770101e0285b0381207dcfa07807028020382370101e01d2e0380b191c3308807028020381f7010070280203a31005c0409424028020381f7010072180e02c3e07dc040780711c160381f701007028020dc1f005c1e01c0a9f4800381f70101e01c8f0380b07dc04078070bc020a41f7
  | 7, 6, 11 => 0x102501c0a0b80e07dc07028020381107d027010070280203a7f005c0408821028020381f70101e028021941f021c3a0101e028160381270101e7e8020381207dc044200702802004087078070283d0082707dc04079000287e0382c70101e01c0a00820331d28010070280207c0870001e0900a0080e08d804078070086909c1f70e81e01c0a00827045c3a1dc1e01c580080e7
  | 7, 6, 12 => 0x1c2d028020381f005c043c0070180e0f81f7010c0078070180e07dc04078070080ea083c701007028025a81fa05c04078070289a07c0870e804078070180e131c00010070080b0040864402201c020380b07dc04078070287e07c087078070080e02c1107dc0407807028160381d70101e4000a0180e0b1c0407a80028020381f7010f001c9d0384f07dc040780a00c02038267
  | 7, 6, 13 => 0xe8040780702802225c04078071140209c1f70d004078070080b07dc0407a84028020381f70100702802039f807dc0401c0a23c0e0f81f70101e028026b80e07dc6d0781c0280e13c1f701007028c80080e005c0407807424690381f70104901c0a0180e07dc040780a0080ea0c1f70101e01c0a0181f021c0407821028060381f70e8044d00702802145c3a011321100a0080e7
  | 7, 6, 14 => 0x10073440a0180e07dc04078070280203a8770e8040787b02802039c0407807116860381f7010f0274020381207dc04078070284809c1f705c0401c0a0080e021c0407807028130381f70101e01c0a03a8507dc1e01c0a008e70441f7010073ec0a00801021c0401c0a4b80e0f8647010073440a1f80e07dc041100a0580e07c017079150700a0080e07dc040780a10c020381f7
  | 7, 6, 15 => 0x4a00401c0a0080e07dc04028160384607c01701c0a0080e0f81107dc77078070080e8701f7010070288e0580e07dc040780702802a241f70101e0180e02c1207dc040780a008160382670101e01c0a0c01f021c04094070280e13c1f70e8040787d02816039c040780702802a201f70101e0a0020380b07dc0401c0a170060381f70101e01c0a0d84f07dc0401c0a0083f0f81f7
  | 7, 7, 0 => 0x48c1e01c0a0081107dc1e01c0a2000ea381f70101ea340a0080e07de8c0101e01c0aa2c0e707807028160441f021c040780a008650381f7010071100a00801021c1e01dfc0080ea281f7010070180e07c010f1c0442007028020380170101e0280e2301207dc040780702a050381f70101e02a0c0381207dcf208807028020381f7010ab01c0a00801021c04078070281607d577
  | 7, 7, 1 => 0x10070280203a9207dc04078070280ea441f70101e0280203a9007dc04078070082902c1f701025028020381207dc04078300380b0481f70101e01e8f0180e07dc040780a574160382c7010070082702c1f005c04078431c0020381f70d00401c0a0083e07dc0401d590084c0f81f70101e028020d81207dc1e01c0a008110040870101e02828008e707dc040780a1b8020381f7
  | 7, 7, 2 => 0x101e01cc80180e07dc3a2041e01c0a2000e70501e01c9d0080e07dc3a01007028060380170101ea580a0580e07dc0407807028c707c0870101e01c0a0082606dc040780a0080ea541f70101e01c0a0384f099c0407807028c607c0870100a0a0020383e07dc1701007028020382370101e01c0203a9407dc0407807a4c020381f77a43a0101e02816039c0407807160480381f7
  | 7, 7, 3 => 0x101e01c702000e07dc040780700a9d0381f70101e01c0a00a9c07dc3a0101e01c0a0e00e700004078070187407d80407a9b028020381f70101e01c6c1f80e07dc04078074249202c1f70781c0280203a5207dc0407a9a028160381f701007a64020381f005c04a601e028160381f70e8040780720802039c0407a9700c020381f70101e1f00a32c0e07dc0402806038120f81f7
  | 7, 7, 4 => 0x100a0c00e0483e07dc040780a1200e07c2c70101e0280203812099c1e1f00a0080e0441f7010070280208c01021c0401c020380b0043c70101ea840a0080e07dd1001c0a0080ea801f701c0a0080e0453507dc0401c0a0080ea7c1f70101e090450080e07dc04078071b0060381f70101e01c020dc0b07dc0401c0a0087507c017010070280203a9e005c0407807028300381f7
  | 7, 7, 5 => 0x101e01c450b80e07dc3a0101e01c0a2180e705c0401c0a0081f021c040780a038930481f70101e01c5b0381f0f1c000781c028020382660000401c0a0580102180407807244380381f70101e01c700180e07dc040780711c8f0381f74402201c0a0580e07dc0401c0a008290f81f707807008421a40e07dc04079b2028160381f7078073ec3d0080e0f1c1e01c0a0580e0441f7
  | 7, 7, 6 => 0x1007029092483e07dc040780702802228087078070b4020380b07dc1e01c0a0f40e13c1f7010f0078070180e075dd507807160060381f70d004078070281607dc04078075d0020381f70101e01d590584c07dc04078071a40e13c1f70e81e01c0a0384f045c04079591f0021301f701007028021441f101c3a0101e01c0a008e37010f0078071200e07dc04078240280209c1f7
  | 7, 7, 7 => 0x101e110160380b07dc0401c0a00aa607c0170101e028280580e07dc0401ea5028020381f701007028020dc3e07dc1e01c470080e0441f70101e01c0a0b82707dea40101e01c0a0080e7010070280203aa307dc0412407028a00381f70101e52c030080e07dc340101e01c0a0080170101e01c0a2801f021c040780a0080ea881f73c01401c9d0080e07dc04078070080b1401f7
  | 7, 7, 8 => 0x780a0f4020381207dcf201c0a0080e08c0170101e008690381207dc0401c0a0080eaac1f70e81e0280203812045c040780a0080eaa81f70101e01c0a03aa907dea807807028020381f70101e028160393807dc04078070280203aa7701007028020397f07dc0401c0a0080e0800171b4040780a1200e07dc1e01c0a018270441f71dc1e01c580180e07dc3a0101e01c0a16c0e7
  | 7, 7, 9 => 0x10070289d00801021c0401c0a0080e006b070101e0580e1180b07dc044d007028061441f7078070280203811075c0407807abc020381f7011321100a0180e07dc0401c0a0080e08c01707807028021082707dc0407aae028020381f70101e01c0a1341f021c1e01c0a0081134c1f70101e01cfb008270f1e660780a0080eab41f70101eab00a0080e07dc04078071140e13c1f7
  | 7, 7, 10 => 0x101e01c0aac80e07dc0401c0a4b88e0386470100717c020381f179c000101e1f0021301f64a03a010070080e02dc04078070282713c1f70101e0280211ab107dc0407807028160a41f70101e01c0a0188907dc1e01c0a3780e0441f705c0401c0a0080e07dc0401c0a0582707c01701c2d028020383e07dc140780700c020381f7011ac078070280207dc040780a8880e0481f7
  | 7, 7, 11 => 0x101e2ac030082707dc040780702802038db7acc040780702802039c0407807854021301f70101e028480381207dc044000a0080e0042c70e8043c00727402039c1e01c580180e0441f707807029091080e07dc0407807028cf0381f70101e2ac031200e07dc040780764c0e02c1f70101e3380a0080e07dc04078450080e0481f701044028160383e07dc040787b028060381f7
  | 7, 7, 12 => 0x7807029d60080e08dc1e01c0a0081107d5770111a078070284f07dc1e02816038115541f70780702802038a407dc040780a008270481f70100a0580e07c01181d4101c0a5000e0441f70e86d0781c02802039c07028022380e0441f7078072180e02c1107dc0407807028160dc1f7010070280207c01021c0401c0e13c0b07c0170e804078070180e02dc040840a0080e07c017
  | 7, 7, 13 => 0x101e01c822000e07dc3a0101e01c0a0083670101e01eb70080e07dc040780702ab60381f70101e01c0a3641f021c04078070087502c1f701007028f400801021c04078240282e0381f7010070180e0f81f0f1c046e407028020381f70100702816038010f1c1e01c0aad40e0441f70101e02802ad16807dc3a0101e01c0a0388c701007028610381f005c0402816038460f81f7
  | 7, 7, 14 => 0x10070280200460021cf0078070180e0441f707aba028020395507dd2848c3a01007028027010020380b0481f005c044c807028020040870101e01c0a6580e07dc0401c0209c0b0f81f70e8040940702802039c04124070bc020381f7011340780a0584607dc04ae41e01c0a0080e70102501c0a0086b07dcf201007028020040870101e01c2f0081f021c04078070beb80381f7
  | 7, 7, 15 => 0x100a0580e07c010b1c1e01c0a4b80e0446470101eafc0a0080e07dc1e01c0a0080eaf81f7010f01389d0080e07dc0407807af4020381f70101e01c0a0080e189c1e01c0a23c0e0441f70e80401c0a0180e0f9c040780702802af01f70101e01c820180e07dc04a6044028020381f70101e01c02039ef8a9c044681e028020481f7078070b40a0580e07dc04078070280eaec1f7
  | 7, 8, 0 => 0x101e01c020380b081c0401c0a0099f0f8087b16160780702802039c2201c0a0080eb101f7010070292e00801021c0401c6a0180e07c01701007028021d43e07dc0401c0a00c0200408701007028020381f005c0407807b0c020381f70101e01c0a00ac207dc0407807b04020381f70101e01ec00080e07dc04078240280e13c1f748c3a0101e01c0a019c04078440280e1741f7
  | 7, 8, 1 => 0x101e01c2f0080e07dc040780a0080eb1c1f701007028020042c021c040780a0080eb181f754004078070180e07dc0407807008061d01f70101e01c0a00857021c04078070280638c1f70101e0280e1185d07dc040780702802038df70e804078070280e24dc0401c0a274020381d700007028020440102180401c0a0080e67d0270101e01c0603a6707dc04078070287e38c1f7
  | 7, 8, 2 => 0x1b404028160381f005c3407807028020441f7078070f4020381f0f1d230101e01c0a00808707807564021301107dc0407ac8028020381f70101e01c0a0180e101c0401c6c0080e07c0170101e01c06038010f1d280e80401c0a0580e70101e0284f0481f021c04079f601c0a008087
  | 8, 0, 0 => 0x101e01c0a0080e07e7f80101eb2c07028020381f80101e01c0a0080e66c1f801108078070280207c0880116301c0a0080e07c01820404078070280209c1f80101e01c0a990020381f8010070280290c0e0f81f801007028020381f0043c80101e01eca028020381f80101e01c0a0080e8c41f807807028020580e0441f80101e01c020382702c1f8012c907807028020381f80101e088070280209c1f80101e028020380b0481f8
  | 8, 0, 1 => 0x407807028026a80870101e01c0a5c4020381f80000407807028021d01f7000040780a0384f0481f70101e01cfb0280207c0880100702802038270f81f80101e02802038920481f80101e01c0a320020381f80101e01c1c028020381f80101e01d590080e02c1f800004078070080b07c087010f007807028160381f80111a0782201c0a0081f80101e01c6a028060381f80101e01c0aa3c020381f81b41e01c0a0080e0441f8
  | 8, 0, 2 => 0x10075640a0080e0f81f80110807807028020381f80003a0101e01c0a0082770000401c0a0083e07c0870101e01c0a0082713c1f80101e01c0ab38020381f80101e2ac070280207c0880780702802038120441f80101e01ecd028020381f80101e01c0a1c0020381f8010073ec0a170020381f80101e01c0ab30020381f80101e01c0a0080eab41f80101e01c2d028020381f801134078070280209c1f80101e01c0a1b0020381f8
  | 8, 0, 3 => 0x101e01c0a009730381f80101e01c0a009f90381f80101e01c0ab40020381f81b40407807028020a41f80e80407807028020385180101eb3c07028020381f800004078070080e02c1f707807028020381107c648010f007807028020381d84a03a01007028020381f80000401c0a0080e07d02701007028020383e6501f80101e01c440280207c0884441e01c0a0080e0441f80114107807029400381f80101e01c0a0088e0381f8
  | 8, 0, 4 => 0x101e01ed3028020381f8a300407807028020381f81b41e01c1c028020381f80101e01c0a0080ea781f8012d207807028060381f80101e01c0a0180e1301f80787d01c0a0080e0441f8b440407807028020381f80101e01c0a009aa09c1f80101e01c0a0580e09c1f800004078070280239c1f701007028020383e9081f80101e01cfb028020381f80e80407807028060381f81dc1e01c0a160020381f80101e01c0a4240e13c1f8
  | 8, 0, 5 => 0x101e01ed5028020381f80e80407807028025000e8001230101e01c0a0081f70101e01d59028160381f80101e58c070080e02c1f800004078070281607c0870101e5647c028020381f80101e088070280e13c1f80101e01c44028020381f80101e400070280209c1f80101e01c0a0081f08c0880000401c0a0080e0f81f70101e01c020380b07c3c8012d407807028020381f80101e2ac07028020381f80101e029090080e0481f8
  | 8, 0, 6 => 0x1007028020383e07c3c80101e01c0a0080e07c2080101e0880a0080e0481f80101e01c0ab58020381f80e80407807028020380b80101e01c0a0080e07d8a820404078070280e13c1f80101e01c0a0080e8501f807807028580080e0441f80000407807028020040874400401c0a0080e07c0180e8fa0101e01c0a0080e84401e08807028020381f80101e01c0a0080e6441f801007028020395307c0183e80407807028021ac1f8
  | 8, 0, 7 => 0x101e01c0a208020381f801141078070280209c1f80000407807028160381f70101eb5c07028020381f80101e01c0a2740207c0880101e01c0a0080e07eb083c01e01c0a0080e0441f8000040787c028020381f70101e01c0a0080e07c238010075180a0080e0f81f80101e01c0a0080e8f81f80101e01d27028020381f80101e01c0a0080e67c1f8204040780a0080e0481f80101e01c0a4b8021d41f80116301c0a0080e0f81f8
  | 8, 0, 8 => 0x11340780a0080e0481f80101e01e48028020381f80101e01c0a0080e99c1f8000040780711c020381f7010071a80a0080e07c0189a004078070080e02c1f80101e4000a0080e07c2c80101e01c0a0080e9501f80003a0101e01c0a0384f70101e01c0a0082707d5780101e01e15028020381f80e80407807028020389280101e01ed8028020381f80101e01c0a0082707c01801134078070280e13c1f80101e9bc07028020381f8
  | 8, 0, 9 => 0x101e01c0a274020381f80101e01c0a6a80e13c1f80000407807028020381d70101e58c07028160381f80101e01c0a0180e1441f80101e01c0a0080e0043c80cc0407807028020381f80101e01c0a0080eb641f85400407807028020381f80003a0101e028020381270101e028020384f0481f80101e01c0a0580e07c3c80101e01c0a9f4020381f80101e2ac07028022241f800004078070280609c1f70101e01c0a00a210381f8
  | 8, 0, 10 => 0x11d907807028020381f80101e028026a80e0481f80101e01c0a009890381f80e8048581e01c0a0080e80101e58c0711c020381f80000407807160060381f70780702802038270441f80101e400070280e13c1f80101e01c0a0080e08c2c844004078070080e02c1f80101e01c020395302c1f80113207807028610381f80101e01c0a0080e9041f80000407807028de0381f701132078070280207c0880101e01c0ab68020381f8
  | 8, 0, 11 => 0x11b101c0a0080e0f81f8010f001c0a274020381f8078075640a0080e0441f80001e01c0a0081107c0870101e4000a0080e0481f83e80407807028060381f80101e01c0a3d0020381f80101e01edb028020381f80e80401c0a0080e07c01800004078070280207d5770000450407029400381f70000401c0a0088e0381f700004078072180e02c1f70e80407807029090080e80101e01c0a4b80207c0880101e01c0a00c0207c088
  | 8, 0, 12 => 0x12df07807028020381f80101e01c0a0080e07c6084a03a0101e01c0a0080e80101e01c0a0080ea381f80101e01c0a0180e02c1f8012de07807028020381f80113207807028020381f80780702802038118801f80101e01c0ab74020381f801007028020384c07c0183c80407807028020381f84400401c0a0080e0f81f80101e01c0a0081f0b0088012dc07807028020381f80100702802039530f81f80101e01c0a3e4020381f8
  | 8, 0, 13 => 0x1dc04078070280209c1f80e8810101e01c0a0080e80101e01c0a00c020381f80101e01c0a0384f07c0180101e01c6a0080e02c1f80101e01c0a00827b801f80101e07044028020381f8b140407807028020381f800004078070292e0386470101e01cfb0285b0381f801141078070280e13c1f800004078070288f0381f70101e01c0a0081607c0880e8040782201c0a0080e80101e6d807028020381f8000043c01e01c060381f7
  | 8, 0, 14 => 0x101e01c0a0580e54c1f80101e028020381207c0180101e01ee4028160381f80101e01c0a008270f81f80101eb8c07028020381f80101e01c0a0080e07c2c80101e01c0ab88020381f8011410780a0080e0481f80101e01c24028020381f80000001007028020040860011008807028020381f7b840407807028020381f80001e01c0a0080e0441f71b40412407028020381f81b404078070280207c0880101e01c0a4b8020381f8
  | 8, 0, 15 => 0x40780a0180e0481f70101e01ee5028020381f80101e0290910c020381f80101e01c0a0081207c0880e8044d01e01c0a0080e80101e01c0a008270441f8000040780a0a0020381f71dc0407807160020381f8010071a80a0080e0f81f848c3a0101e01c0a0080e80110807807028020d81f80101e58c070288f0381f80e804079f601c0a0080e8000340101e01c0a0081f70000407807564021301f74400407807028160381f8
  | 8, 1, 0 => 0x780702802038116181f80101eb9807028020381f80000401c0a0082707c0170101e01c0a0080609c1f80e804078070080e02c1f80101e01c0a0080e4a41f80796301c0a0080e0441f80101e01c0a0081f1900880101e01c0a0080ea081f81b40407807028020381f80101e01c0a0088009c1f807807028020381107c3c80e80407807028020384f807807028580080e07c23844404078070280207c0880e804078070294f0080e8
  | 8, 1, 1 => 0x101e01c0a424060381f80000407807029092481f70101e01c0a0080e9b81f80e80407807028026a80e80101e01c0a0080e8c01f8011f507807028020381f80101e1f4070280207c08801007028020385107c0180101eb9c07028020381f80101e01c0a0080e07ddf80101e01c020384c02c1f80101e01c0a008690381f80101e01c0a424800381f80000407807028020a41f7000040780a0c00e0481f70101e01c0a0080e73c1f8
  | 8, 1, 2 => 0x101e01c0a1600207c0880101ea5c07028020381f80101e12407028020381f8ba40407807028160381f80101e01c58008060381f80e8040790001c0a0080e80000401c0a0080e0043c70101e01c0a114020381f80101e01c0a0080e07dde80e80401c0a0080e0f81f84440407807028020381f80000407807028020dc1f70101e01c0aba0020381f80101e01c0a0080e0481f80101e01c6a028160381f80101e2ac0700c020381f8
  | 8, 1, 3 => 0x1007028025000e07c01878c0407807028020381f80001e01c2d028020381f70101e01c0a170020381f82040407807028800381f81dc04078070280e13c1f80101e08807028060381f80101e01cd1028020381f80101e01c0a0080e7681f801007028026a80e2281f80101e01c860080e02c1f8bb00407807028020381f801007028020384c0f81f80101e01c0a0384fbac1f80101e01c0aba8020381f848c3a0101e01c0a0081f8
  | 8, 1, 4 => 0x10f007807008060381f80101e01e51028020381f80101e01c0a0080e51c1f80101e01c0a0384f0f81f801007028020380b07c0180101e01c0a0080e07c4082040407807028060381f80000407844028160381f70101e1f407028020381f80101e4c007028020381f80101e01c0a0080e07eee801007028020381f004f183e80401c0a0080e07c0180101e01c1c0280209c1f80101e01c0abb4020381f80101e01c0a3e0160381f8
  | 8, 1, 5 => 0x101e01c0a0384f0441f80101e01c0a160020381f80101e01c0a0080eb101f80e80407807028160381f80e8045041e01c0a0080e80101e01c020380b4dc1f8000040780a0580e1181f7012f207807028020381f879c0407807028020381f80101e01c0a00af10381f80101e52c07028020381f80101e01ef0028020381f8010f0078070280207c088078073ec0a0f4020381f80101e01c0abbc020381f81dc040780a0080e0481f8
  | 8, 1, 6 => 0x3a0101e01c0a0180e70101e01c020385102c1f80101e02802038120441f801007028020389207c0180101ebcc07028020381f80113407807028060381f800004078070082702c1f70101e01c0a0580e1301f84401e01c0a0080e0441f8001280e80401c0a0080e70101e02802038120f81f80780702802039530441f87a40407807028020381f80e804078070280203801800004078070180e07c3c701108078070280209c1f8
  | 8, 1, 7 => 0x101e01c440280209c1f800004028020381207c0170101e028020180e0481f80000401c0a008270f81f70101e2ac070280209c1f8bd80407807028020381f80101e01c0a0080e5341f80000407807028021d41f7010f007807028020381f80101e01ef5028020381f80101e0700a0080e07c2c80101e028022000e0481f801007028020383e5141f80101e01ef4028020381f80101e01cfb0280209c1f80000401c0a0384f07c017
  | 8, 1, 8 => 0x101e01c0a00a430381f80101e40007028060381f80113407807028021441f80113207844028020381f83e804078070080e02c1f80101e028300080e0481f8078071a80a0080e0441f80101e01c025000e02c1f80101e400070287e0381f81b4040781c028020381f8010070292c0080e0f81f80101e01df0028020381f80101e01cfb028020383c80100702802038510f81f80101e01c0a019aa0381f8bdc0407807028020381f8
  | 8, 1, 9 => 0x101e0700a0080e0481f83e80401c0a0080e0f81f801007028025000e0f81f800004078070281609c1f70101e1100a00c020381f80101e01c0a0082707c2380101e2ac0a00c020381f80101ebe007028020381f80101e01c0a0080e07c26801007029090080e07c0184400407807028020dc1f80101e01d5c028020381f80101e01c1c0280e13c1f80000407807028020382070101e01d590280207c0880101e02802038125a01f8
  | 8, 1, 10 => 0x101e01c0a574160381f80000412407028020381f70101e01d59028020381f80114107807028060381f800004078070280207c08700004078070384f02c1f70000407821028020381f70101e01c020389202c1f80e8770101e01c0a0080e80102201c0a0080e07c0180101e028030080e1181f801007028020380b0f81f80101e01c4e028020381f80000407900028020382c701108078070280e13c1f80101e01c0a0580e1441f8
  | 8, 1, 11 => 0xbe40407807028020381f80000401cd1028020381f70101e01cfb0280e13c1f80e80407807028020383e8011080780a0080e0481f83b00407807028020381f80101e01c0a0080e5dc1f82040401c0a0080e07c0180101e01c0a0180e07c0180000407807028610381f70e81e01c0a0080e0441f80101e1100a008160381f80101e01c0a0080e6d01f80101e01c0a0080e6501f80101e0280203812ab41f80111a07807028020381f8
  | 8, 1, 12 => 0x101e2ac070280e13c1f80101e01c0a0f4020381f83e80407807028160381f80101e01c0a10c020381f80e80407807028020381180101e01c020180e07c3c80100702802038920f81f8be80407807028020381f80101e028020580e1181f81680407807028020381f800004078020380b0481f70101e01c0a2740209c1f80101e01d7b028020381f807807028020384c0441f80000401c0a170020381f70101e3ac07028020381f8
  | 8, 1, 13 => 0x1007028020384f07c0180e80407807028020180e8010ee07807028020381f800004078071a8060381f70101ebec07028020381f80000407807028020381f70113401c0a0080e07c0180101e01c0a0580e02c1f80101e01c0a0384f07c088000040780a0580e07c2c70e80407807028022000e80101e58c070280207c0880101e3ec0a0080e0481f80101e01c440280e13c1f80101e01c0a0081f0f00880000401c0a0384f0f81f7
  | 8, 1, 14 => 0x4078071b0020381f70101e028020381207c0880101e01c0a0080e8e41f81b40407807028020382680101e01d090080e02c1f807807028020381107e3880101e1100a0080e0481f80101e01c58274020381f80101e01c0a008650381f80000402802038120f81f70101e01c0a0384613c1f80101e2ac0a0080e0481f8010fe07807028020381f80003a01007028020380170101e58c07028021181f80101e01d2e008690381f8
  | 8, 1, 15 => 0x101e58c07028020381f801007028026a80e07c0180101e01c0a00c480381f801007028020383e7381f800004078071c0020381f70101e01c0a0080e07c3c80101e01c0a0384f07c2380101e01c020380b07e2a80101e02802038460481f80125d07807028020381f80101e01c0a0080e3f41f801228078070080e02c1f85e804078070280207c0880101e01c0a620020381f80006d0101e028160381f701132078070280209c1f8
  | 8, 2, 0 => 0x101e028020381207c2380110001c0a0080e07c0180101e49c0a0080e0481f80101e01c0a0080e89c1f84400407807028020382080101e01c0a0080e6181f80101e01efd028020381f801007029090080e0f81f80101e01c0a4b80209c1f80101ebf007028020381f8010f007807274020381f80101e01c0a00c0209c1f80101e01d46028020381f80101e088070080e02c1f805c0401c0a0080e07c0180119007807028020381f8
  | 8, 2, 1 => 0x1dc0407807028060381f80101ebfc07028020381f80780702802038510441f85e80407807028020381f80101e01c0a244020381f80101e01c0a4252e0381f80101e01c0a0082707c2c80101e01efe028020381f80e804078070700a0080e8000040780a0580e0481f70001e01c0a008270441f77540407807028060381f820404078070080e02c1f835c0407807028020381f80007707807160020381f70101e01c0a0080e07ce08
  | 8, 2, 2 => 0x101e01c020380b8c81f82040401c0a0080e0f81f8000040787b028020381f70101e01c0a0180e0f81f80101e01c0a0098c0381f80101e01c0a2740e13c1f80000407807028022241f70101e01c5800c020381f801007028020381f0068180101e01c0a0081609c1f80101e09407028020381f80102201c0a0080e0f81f8000044d007028021441f70101e01c0a0384fb641f8000044c844028020381f700004078070180e1301f7
  | 8, 2, 3 => 0x114101c0a0080e07c0180003a0101e01c020380b70101ec0407028020381f89a00407807028020381f80101e01c020384f02c1f80101e01c0a0080e07f0080101e01e34028020381f80101e01c0a424160381f80110307807028160381f8000040787d028160381f701134078070080e02c1f80101e01cfb0080e07c3c844004078070280207c0881b404078070280209c1f84400407821028020381f80e8044201e01c0a0080e8
  | 8, 2, 4 => 0xc0c0407807028020381f80101e08807028160381f807807028020380b0441f80101e01c0a008420381f80e8040780702802a2c0e80101e01c0a0080ea801f80e804078073ec0a0080e8010f00780700c020381f83e81e01c0a0080e0441f80101e0280203a410481f8c080407807028020381f807807028025000e0441f80101e028030080e07c2c80101e01c0a0080e07e3680101e01c0a0180e0441f80101e0289d0080e0481f8
  | 8, 2, 5 => 0x101e01f05028020381f80101e6c407028020381f80003a01007028020383e70101e01ee4028020381f80e804078ab01c0a0080e801007028020384f0f81f844404078070280209c1f80101e01c026a80e02c1f80000407807208020381f7a303a0101e01c0a0080e80008107807028800381f70101e01c0ac10020381f80101e01c0a008270481f80000401c0a0180e07c01701132078070280e13c1f80113401c0a0080e0f81f8
  | 8, 2, 6 => 0x11320780a0080e0481f80101e01c0a68c020381f80101e01c6a0280207c0880101e400070080e02c1f80e8040780702802038088001230e80407807028027078070292e008420381f80101e028020580e07c2c82040407807028160381f80101e01c0a0082707c6480000407807028380381f70101ec1807028020381f84400407807028020381f80e804078071100a0080e80101e01c0a0080eac41f81b4040780a00c020381f8
  | 8, 2, 7 => 0x1b4040780a008160381f801007028020383e4ac1f801007028026a80e0f81f80001e01c0a0384f0441f70130907807028020381f80101e1f4070280209c1f800004078070280238c1f70780702802038920441f80100717c0a0080e07c01807aba01c0a0080e0441f80e80407807028020384680000407807028860381f7c200407807028020381f80101e01c0a4b80e13c1f80101e01c0a00c0e13c1f80101e01f07028020381f8
  | 8, 2, 8 => 0x101e01c0a0080e4981f80101ec2807028020381f80101e01c0a1600209c1f80101e01dc0028020381f80001e02802038120441f70003a0101e01c0a0580e70101e01c1c028060381f80110001c0a0080e0f81f80e804078070280203823800004078070285b0381f70113407807028160381f80101e0292e0080e0481f80101e028030080e0481f80101e01e3d028020381f80101e01c0a0384f07c2c8000040780702802038407
  | 8, 2, 9 => 0x130d07807028020381f8000043c007274020381f70110807807028060381f801007028020381f0045e80e804078079200a0080e80e804078070280207c088ba40407807028020381f80101e028020580e0481f8c300407807028020381f80101e01c020380b07c0180101e45407028020381f80130b07807028020381f81b404078070280e13c1f801141078070080e02c1f80101e01c6a028020381f80101e028020381207c2c8
  | 8, 2, 10 => 0x101e10407028020381f80114101c0a0080e0f81f81dc0407807028d90381f800004078070280e2301f70e804078070289d0080e80101e01c0a3e0020381f80006d0781c028020381f707807029090080e0441f8010f0078070280209c1f800004078070180e02c1f70101ec3807028020381f81b4040780a0080e0481f85403a0101e01c0a0080e81dc0401c0a0080e07c0180101e01c020180e1301f80101e01c0a059aa0381f8
  | 8, 2, 11 => 0xe80407807028020381f80101e01c0a0080e9481f801007028020381107c0180782201c0a0080e0441f80101e01c0a0080e5b41f80102201c44028020381f80000409407028020381f744404078070280e13c1f80130f07807028020381f80101e01dd4028020381f80000407807028020d81f70101e01cfb028060381f80101e01c0a0384f0481f801007028020383e07c0180101407807028020381f80101e40007028160381f8
  | 8, 2, 12 => 0x101e01c0a97c020381f80101e1f4070280e13c1f80101e028020381207c648012d207807028020381f82041e01c0a0080e0441f80101e01c0a0080e07dc680101e028020381207dde80101e01c0a0180e07c08801007028022000e07c018444040780a0080e0481f80131107807028020381f80101e01c44028060381f80101e01c0a0384fc401f84580407807028020381f80000401c0a0180e0f81f70101e2ac07028060381f8
  | 8, 2, 13 => 0x101e1f40a0080e0481f80101e748070280207c08801007028025a80e07c0189980407807028020381f80101e01c0a0080ec481f80101e01c0a0580e07c0180101e01c0a00ab40381f8011cc078070280207c0880114107807028160381f800004078070280e24c1f74400407807028380381f80101e01c0a0180e1181f80101e01c030080e07c3c80e8044c81e01c0a0080e801007028020180e07c018000040780702802038267
  | 8, 2, 14 => 0x3a07807028020381170101ec5407028020381f807807028020384f0441f80101e01c0a0080ec501f80101e01d590280209c1f80101e01c0a0080e07e3883e81e01c0a0080e07c2384d01e01c0a0080e0441f80101e01c0a218020381f80e804078070292e0080e80101e01c0a0180e07c2380e80407807028030080e801007028020381f004f38b143a0101e01c0a0080e8c4c0407807028020381f80101e01c0a1600e13c1f8
  | 8, 2, 15 => 0x101e01c0a7b8020381f80e80407807028020580e8078070280203811a281f83e80407807028020382380101e01c020380b0f81f8010070700a0080e07c018010f0078070280e13c1f8011cc07807028020381f801007028020383e07d0280e80407807028020382c80101e028580080e0481f84b40407807028020381f80001e01c0a0f4020381f70101e01f16028020381f81dc04078070080e02c1f80000407807008690381f7
  | 8, 3, 0 => 0x4078070280209c1f70101e01c0a274060381f80101ec5c07028020381f80101e01c020380b0441f80101e01c7c028020381f80e86d0101e01c0a0080e81dc0401c0a0080e0f81f80101e01d59160020381f807807028026a80e0441f80000407807028480381f70101e01c0a0bc020381f80101e01c0a0080e07c5580101e01c0a0080e5141f80000407807114020381f70101e74807028020381f844404078070280254c1f8
  | 8, 3, 1 => 0x101e01c0a0080ec641f80101e01c0a0095d0381f80101e01c0a0080e2301f8000044681e01c0a0081f70101e01c0a0080b07c0880101e01c0a624060381f80000401c020380b07c0170101e01c020180e02c1f80101e01c0a4b0020381f80131807807028020381f83e804078070280207c0880110801c0a0080e07c0180101e01c0a0094007c0880790001c0a0080e0441f80101e01c022000e02c1f8010f00780a0080e0481f8
  | 8, 3, 2 => 0x1dc0407807028160381f80e80407807028020386480e80407807028020392580120007807028020381f80101e01c0a0382713c1f80101e01c0a3e4060381f80101e58c070280209c1f801007028022000e0f81f80101e01c02039ef02c1f8078077f00a0080e0441f80e9110101e01c0a0080e8010073ec0a0080e07c0180101e01c0a0082707c3c80e80407807028020381280101e01c0a00b1a0381f801007028020383e0441f8
  | 8, 3, 3 => 0x101e01c0a0080e59c1f807807028020381107c0180000407824028020381f70101e01f1d028020381f801007028020381f0040880101e01c0a0080ec701f80131b07807028020381f80101e0292e008650381f85041e01c0a0080e0441f8010071100a0080e07c0180101e01c0a0080e07cf183e80407807028020381f8010ab01c0a0080e07c01801007028020180e0f81f86540401c0a0080e0f81f80113207807028060381f8
  | 8, 3, 4 => 0x4078070282e0381f70101e01c0a0080e24c1f80101e01da2028020381f801007028020384607c0180101e01c1c0080e02c1f80101e01c0a4b8060381f80101e01c0a0080ec7c1f80101e01c0a00c060381f80101e01c580080e07c3c80101e01c0a0080e02c1f80e8040787d01c0a0080e80101e01d590280e13c1f80131e07807028020381f80101e02802038270481f80101e01c0a0580e0f81f800004078070284f07c087
  | 8, 3, 5 => 0x101ea5807028020381f80101eae807028020381f801007028020381f08c0187a43a0101e01c0a0080e80001e01c0a008420381f70101e80807028020381f800004078073ec020383c70e80407807028580080e80101e01c0a0180e07c2c80101e5640a0080e0481f8000040780a0081207c0870101e01c0a0080e5841f83c01407807028020381f80001e01c0a0180e0441f70101e01c0ac80020381f80101e01c0a0580e0441f8
  | 8, 3, 6 => 0x4078ab00c020381f70101e6c807028020381f80101e01c0a4240207c0880101e01c027e40e02c1f80101e01c0a0080e2281f80101e01c0a0080ec841f81b40407807028060381f84440407807028021301f861c1e01c0a0080e0441f800004078070280e13c1f7010070700a0080e0f81f80101e01e9a028020381f80790001c2d028020381f80129807807028020381f801108078070080e02c1f80000401c0a0580e07c017
  | 8, 3, 7 => 0x10070289d0080e07c0180000401c020380b0f81f70101e2ac070080e02c1f80101e58c070280e13c1f80101e01cfb0280239c1f80101e01c0a0384f07c3c844004078070280209c1f8010fe0780a0080e0481f80110801c0a0080e0f81f80101e01e0f0280207c0880101e01c0a0080e8701f80132307807028020381f8000040780a0080e0481f70101e01cfb0080e02c1f80e8043c01e01c0a0080e80101e01c0a0080ec881f8
  | 8, 3, 8 => 0x20404078070280207c0880101e028020381207c3c8010073ec0a0080e0f81f80101e01c030080e1301f80121607807028020381f80101e02802038123f41f80101e01c0a0080e07c9b84440407807028060381f80101e01c1c028160381f80101e01c0a0080e4e01f80101e01c020380b07c0880101e01c0a0180e0481f80101e01c0a0080e7381f80101e088070280207c0880101e01c440080e02c1f80101e01c0a0a0020381f8
  | 8, 3, 9 => 0x110807807028160381f80101e01c0a0080e07e2a801007028f40080e07c018010071100a0080e0f81f80101e01e0f028020381f8010ab01c0a0080e0f81f80122807807028020381f80101e01c0a0c00e0481f80101e01c0a11c020381f8010f00784e028020381f81dc1e01c0a0080e0441f80101e01c020384602c1f80101e58c0a0080e0481f80101e01c0a88c020381f80101e01c0a424020381f80110307807028020381f8
  | 8, 3, 10 => 0x101e9bc070080e02c1f80780702802038115541f801007028020381f0046080132407807028020381f800004078070580e02c1f70101e01c6a0280209c1f80101e08807028020381f80113201c0a0080e07c0180110807807028020380180101e01c020380b07c2383c80401c0a0080e07c0184a00407807028020381f80e804078070280203827807807028020383e0441f801007028020383e07c0880101e1f407028060381f8
  | 8, 3, 11 => 0x7807028022000e0441f80113407807028021181f82880407807028020381f80101e01c0a160060381f80101e01cfb028160381f80e804078075640a0080e81b40407807028a00381f80001407807028020381f70003a0101e01c0a0080872040407807028020381f80101e01c0a0084f07c0880101e01c0a0384f07f008c940407807028020381f80100702802038460f81f801134078070280207c0880101e01d091c0020381f8
  | 8, 3, 12 => 0x1007028020381f0042c80101e01c44028160381f80101e01c0a758020381f80101e01c0a0080e07c5780000401c0a0580e0f81f70101e2ac07028160381f800007028020381107c0170101ebcc07028060381f807807028020180e0441f801007028020383e07c2380101e01c0a2180e02c1f80101e01c020380b99c1f80111707807028020381f801007028020399f0f81f8010070292e0080e07c01801007028030080e07c018
  | 8, 3, 13 => 0x101e01c0a0580e1181f80101e01c0a53c020381f801007028020580e07c018010f007807028060381f80113407807028020381f844004078070280e13c1f80101e01c0a0080e8c81f80101e01c0a0080e0040880101e01c0a0395313c1f80101e01c0a00b270381f80101e01c9d0080e02c1f80101e01c0a009aa07c08848c0407807028020381f80101ec9807028020381f80101e01c0a0580e07c0880101e7d807028020381f8
  | 8, 3, 14 => 0x101e01c0a0580e07c238010070289d0080e0f81f80101e01c0a0080ea281f80110001cd1028020381f80000407807244020381f7440040780a0080e0481f80101e02802039530481f80780702a640080e0441f81b40401c0a0080e07c0180101e01c0a0080e3081f800004078070283507c087078070280203a310441f80101e400070280207c0880e804078070280209c1f80003a0101e01c0a0080e70000407807028021ac1f7
  | 8, 3, 15 => 0x101e01d59028021301f80101e01c0a00b280381f801132078070080e02c1f80101e01c0a00827c481f80e80407807028020383c805c0407807028020381f80101e01c0a009aa0381f80000401c0a0080e2281f700004078070280e1741f7078070700a0080e0441f81b404078070bc020381f80101e01c0a0080e08c0180101e2ac07028de0381f80101e67007028020381f80123507807028020381f80101e01de5028020381f8
  | 8, 4, 0 => 0x101e01c0a0180e09c1f8000fa078070280203823701141078070280207c0880000407807028350381f74440401c0a0080e07c0180101e01c6a0280e13c1f80101e01c0a0080e3341f807807028020381198c1f801007028020381207c0180101e40007028020381f8010f007807028c70381f83e80409407028020381f8000040784e028020381f70101e01c0a0080e07cad80101e01f29028020381f80e8040796301c0a0080e8
  | 8, 4, 1 => 0x101e01c020380b07c2c80101e01d590289a0381f80101e1a80a0080e0481f80101e01c0a274160381f80001e01c020380b0441f70101e400071b0020381f80113201c0a0080e0f81f80101e02802038124981f80101e01d2e0080e02c1f84201e01c0a0080e0441f8ca80407807028020381f801007028020381f0046480101e01c030080e02c1f800111078070280254c1f70101e01c0a0081f0040880101e01c0a00827c501f8
  | 8, 4, 2 => 0x114107807028020381f80101e01c0a6fc020381f8010070292e0080e0f81f801007028030080e0f81f80101e01c020580e02c1f82040407807208020381f8078073ec0a0080e0441f8000040780a10c020381f70107d01c0a0080e07c0180101e02802038127dc1f80101ecb007028020381f8cac0407807028020381f80101e01d59028060381f800004078070280607c0870101e01dfc028020381f80101e01c020380b4701f8
  | 8, 4, 3 => 0x40780a008650381f70101e01c0a0080e07f2f80101e3ec0a0a0020381f80101e01c0a0080e07d5780000442007028020380170000407963028021181f701007028580080e07c018078071100a0080e0441f80782201c0a160020381f81b404078070080e02c1f80101ecb807028020381f80012801007028020381f700007028020383e0441f7078ab01c0a0080e0441f80101e01c0a0080e07c0180101e01c0a0080ecb41f8
  | 8, 4, 4 => 0x101e01c0a0080e07c9980e8040780a0080e0481f80101e01f31028020381f80780702802038460441f801007028020580e0f81f80000407807028060381f70101e01c0a0384c13c1f80101e01c21028020381f80113207807028160381f800004078070289a0381f70101e01c0a0080ecc01f800004078070287e0381f707807028020381107c0880101e40007028020382c80e804078070280e13c1f801007028020383e07c2c8
  | 8, 4, 5 => 0x118707807028020381f807807028020381107c23844404078070080e02c1f8011bd07807028020381f80101e01c0a4b8160381f80000407807028300381f70101e028020384c0481f80101e01c020380b0481f80101e01c0a00c160381f8010f001c0a0080e07c0180101e01c0a0080e07c1d80e9100101e01c0a0080e83e80407807114020381f80e80407807028020395381b40401c0a0080e0f81f80101e01c020380b9b81f8
  | 8, 4, 6 => 0x101eccc07028020381f80113407807028020384080101e02802ad00e0481f80101e58c07028060381f80101e01c0a0580e07c2c80000401c0a0080e00408707807028022000e07c238cc80407807028020381f80101e01c0a0180e07c3c83e804078070280209c1f84400407807244020381f80001e01c0a0580e0441f70101e01c5f028020381f80101e01c0a0d40207c0880101e01c020380b07c6480101e01c0a0094009c1f8
  | 8, 4, 7 => 0x444044d01e01c0a0081f80101e01c0a0080e07d0281b40407807028160381f8011410787b028020381f801007028020383e07c6480101e01c0a0083e07c08807807028028840e0441f84440401c0a0080e0f81f80101e1f4070080e02c1f80100702802038120f81f80000407807028c70381f71dc04078070280207c0880101e01c0a0082702c1f80101e4e807028020381f8998040780a0080e0481f80101e84807028020381f8
  | 8, 4, 8 => 0x101e01f35028020381f8010f007807028021d01f80101e01c0a0080e07c5e80101e01c0a4b80e07c64800004078070282713c1f70101e01c0a0080ebac1f801007028020382707c0180101e01c0a0081107c0880001701007028020381f70101e01c580080e02c1f87540407807028020381f80101e01c0a0d4020381f8078070289d0080e0441f80e804078071a80a0080e80000401c0a0080e08c0170101ecd007028020381f8
  | 8, 4, 9 => 0x101e01c0a0580e0481f80000401c0a0081f004087078070700a0080e07c2380101e01c0a00827c881f80101e01c0a0080607c088cdc0407807028020381f80101e01c0a0385113c1f8010070292e0088e0381f80000407807028a00381f70101e01c0a00827c841f83e80407824028020381f80101e01c0a0088007c0881dc0407807028020381f80101e400070280238c1f80101ecd807028020381f80107d01c0a0080e0f81f8
  | 8, 4, 10 => 0x4c81e01c0a0080e0441f8010eb01c0a0080e07c0180101e01c0a0080e5541f80101e02802038510481f800004078070280e1341f70113201c44028020381f8010f0078070080e02c1f80133807807028020381f801007028580080e0f81f80101e01c0a0384f2301f80101e01c0a0080e0f81f83e804078070282e0381f84440407807028160381f8000040780a008270481f7010075640a0080e07c0187880407807028020381f8
  | 8, 4, 11 => 0x401c0a0080e07c017078070292e0080e0441f8010f001c0a0080e0f81f8010c007807028020381f807807028030080e0441f80e80407807028020384c80101e01c0a4240209c1f86540407807028020381f84400407807028060381f83e804078070280e13c1f80101e1f407028160381f80101e01c0a0180e54c1f80101e01c7b028020381f80101e01c0a0080e9c01f84400408807028020381f80101e01c0a0080e0441f8
  | 8, 4, 12 => 0x101e01c0a0c0020381f800004078070bc020381f70101e01c0a0080e7bc1f807807028020381107c2c80101e01c0a160160381f80000407807028d90381f73e8040780a0080e0481f80101e01c0a0096a0381f80101e01c0a0384f24c1f80101e028025000e0481f80101e01c1c0280207c088ce80407807028020381f8ce40407807028020381f80101e01c0a0384f02c1f8
  | 9, 0, 0 => 0x1e01c0a0080e0441f70101e01c0a4b8020381f80101e01c0a00c020381f80113207807028020381f80101e01c0a274020381f80000407807028160381f70101e01c0a0080e07c2380101e01c0a0080e1181f80101e01c0a0080e07c0880101e01c44028020381f80000401c0a0080e0f81f70101e2ac07028020381f80101e01cfb028020381f800004078070080e02c1f70110807807028020381f80101e01c1c028020381f8
  | 9, 0, 1 => 0x101e01c0a0080e54c1f80101e58c07028020381f80101e01c0a0080e07c3c80000407807028020381f70101e01d59028020381f800004078070280207c0870101e01c0a0080e09c1f8010f007807028020381f80101e01c0a160020381f80101e1f407028020381f80101e01c0a0080e07c6484440407807028020381f80101e01c0a0080e0481f81b40407807028020381f80101e01c0a008160381f80101e01c0a0080e07c2c8
  | 9, 0, 2 => 0x113407807028020381f82040407807028020381f80101e08807028020381f80101e01c0a424020381f8000040780a0080e0481f700004078070280e13c1f70101e01c0a0080e2481f80101e01c0a0080e02c1f83e80407807028020381f80101e01c0a009400381f80101e01c0a0080e1441f800004078070280209c1f70101e01c0a0080e1301f80e80407807028020381f80101e01c6a028020381f84400407807028020381f8
  | 9, 0, 3 => 0x401c0a0080e07c0170101e01c0a008060381f80101e01c0a008800381f80101e01c0a0080e0441f80101e01c0a0080e0f81f81dc0407807028020381f80000407807028060381f70101e01c0a0080e07c0180114107807028020381f80101e40007028020381f80101e01c0a009aa0381f80003a0101e01c0a0080e70101e01c0a0080e13c1f8
  | 10, 0, 0 => 0x407807028020381f7
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc007f8003fcffc00f87fc00e0001e00f0800f001de3000000066db33ccb2a00673ffffe00000003ffffffe00e0000700003f0f0000e07cc78e7039e38f283cf307deb000007ffffc0000000000006600001980cfc000000000
  | 0, 1 => 0x66db3300000000006606c019b6cff32cab5b9e00000006603f3000000078c7e00038000ff03c00061eb1fc1f8f80fc0c0fc0f1803380f81c1fc0fcfc0fc39ff319800000003fc000000078c6606c019b6cfc000000000
  | 0, 2 => 0xfffff800003fffffffffffc7800038000f203c00061eb000007f800000000000000380f8000000003fffff9e0000380007e03f3003c00778c00ffe01fff00c00ffc1e00000007fffffff00000007ff80f8000000003c0fc39e00
  | 0, 3 => 0xfffffffffffff000000000000001fffff003ffffc01fce03e07ffffff30000000003ff00000000003ff003e0001981b0000033c00000000006606c019b6ffc0000001e3ffc7fff81fc0cffc3ff887381fffc7fff00fc3fff9e14
  | 0, 4 => 0xe67e4ff9924c0334d529187ffffffe000ff0000000000000007ffffc00fffff00003ff001fe000ff3ff003e000fffff8000000000000000000000000000003ffffc0000ffc007f800000ffc00f87f3ffffffffff000000000000
  | 0, 5 => 0xe03e0700003f0f03f0e7fcc78e7039e38f283cf307c00fffff80000000ffc00f8003ff001fe000ff00000000001e0638e071fc90f03318fac00001ffe38003ffffc01fc1981b0000033cccb2ad6e7bff001fe000ff3c000381f3
  | 0, 6 => 0x1981b0066d800ccb2ad6e706606c019b6cff32ca8019c1fb9f0e7efbff0f3cc1f7af99f93fe649303ffffffffffffffff800000fffffffff380f81c1fc0fcc0000001e3e0460f1810400f0c33e085078ffe39ffff2c3cffc7feb
  | 0, 7 => 0x1981b0000033fcc800d6e7bffffe00000ffc00003fe03fffff80000000f03f0e780380f81c1fc0fcc0000000001981b0000033cccb2ad68000000000000003fffffffff000000066db33c0320c6e4878e7039e380003cf307de8
  | 0, 8 => 0xe0000706603f3f0320e6fcc6600000000cf332003419ee03e0707f03f3f03f0e780000001fe000003ff00001fc1f8000e0003fccf800d87ffffffe000000003cf307c00000000066d800fffff006706606dfffffcfc000000000
  | 0, 9 => 0xe1c63f1871c35f0c33e085380001fe000fc3ff00381ffffc7fff87fc3dffc3ff88700000001980ccf00c831b92067ff8ffffc03037ff0f8007ff803ffc003c3ffc07e0c000007f800000fffff007f00000000000f000000001e3
  | 0, 10 => 0xffffff07f03f3000000000000e0039e38f0800f001de3fffe07fff03ff00000000000000001980ccf32c831b9effc00007ffc03ffc00f800399f9200000303fffffffff000000066d800ccb2a006706606c019b6cfc32028400c
  | 0, 11 => 0xe03e07ffffff3f03f0e7fcc00001c1fc0000000000000e1ffff1fffc37f0fffe785000001fffff003c0fc001f01e39c0e78e3ca003c00778c00001ffffffffffffffffffe3fc00000000fffffff80380f8000000003c0fc39e00
  | 0, 12 => 0x66db3fc0320c6e7800001fffff00000f0001e0ffc007f8003fc0f000187ac78e7039e38f28000000000064048fe62733c3725cee4bffffffe0000000000000001e0000e78e3c80f3cc187ac00001fe000000000000000
  | 0, 13 => 0x198000000033cccb20d6e786600000000ff33200341fffffffff8003fcffffffffff80f81c1fc0fcfc000381f31981b0066db3fccb2ad6803f8ff1f9ff8feffcff3fffbe03e0707f03f3003c00778c66f9200649cf332357459e
  | 0, 14 => 0xffffff07f03f3ffffffffcc7e06c399b6ffc3c00061eb1981b0066db3f0c3081662800000019b6ccf32cab1b9e1fc1ff07f03f30fc0f187cf80001c1980fcfc000381f3000007ffffc0000000ff80c00e0001f80fcf00f831ff3
  | 0, 15 => 0x1981b0066db3ffffff0000078e7039e38f283c00061ebfff9c7ff8e3fefffccff7ffe6001c0000ff3f2003c1ff1e0007f8003c8ffc00187fc6606c019b6cff32ca80000fffff800000000f0001800380f81c1fc0fcfc0fc39ff3
  | 1, 0 => 0xfffff807fffff00000ff80c7fe7e3fe3ff383ff3c7defe00007f8003f0f0000e07cc00ffe01fff00fff003e1ffe03e00f80fc0cf03f0e783380f8001e00f0bc0fc39fe3fffff8e78e3caffffffffac78e70000000003cf307c00
  | 1, 1 => 0x1e0180e60c3ca0f3081e7ac00001fffff0003cf3001e8000007ffffffffffffff80387001c60000d3c30038014e001ff000fff0f000fe07cc00001fffff00332ca8019c198000066033fccb20d6e786606c01830cfb32cab5b9e
  | 1, 2 => 0xffc007f800000ffc00f800399f93fffff30ccd354a461000000066d800ccb2ac6e7399f93fe649300cd357fe63e006070070031f0030e08406006001830c2830c20598ae03e0707f0000f03f0e7fc06606dfe64930332cab5a61
  | 1, 3 => 0x180180066db3bccb2ad6e786606c019b6cfc30000418a00000707f0000f03f0007c3ffffffffff00000003fffce03e000000000000000000060e6001e30f2830f205debfffff8e78e3ca000000000078e7039e380003cf307c00
  | 1, 4 => 0x1e0000e78e3c80f000187afffffffe649330cd354e461ffc007f8003fcf0000e000000001fffffffc00ffc1ffff9c7bf1e7df3ff0c33e08507f07e3e03f033fffffffffe1c638e78e0350f3cce0fa078e7038000f203cf307deb
  | 1, 5 => 0x3fffffff0000c6606c019b6cfccd354a461fe3fc7e7fe3fb000000000399ffffe67f300cd37ca461fffe07fff03ffffff0fffff80f81c1fc0003c0fc39e00198000066033fc0320c6e480000001fff00ffffffffff
  | 1, 6 => 0x1ffff8f99fc0c0fcdf190307f07ffffffffc0000061ff1981b0066d800ccb2a006707806039830f283c00061eb1e0000e0003c80f000187ac0000001980fcf00c831bf3198000066033fcc800d06787f07fc1fc0033c0fc061f0
  | 1, 7 => 0x1f8381f81fc600fc30779c0000001800f0800c0019e3fffff800003ff334d5ff98c6606c019b6cff32000019c1fc1f8000000cfffffffffc66e6c01fb6ffc00f001de31e0000e0003fc0f000187fc00ffe01fff00c00ffc1fff
  | 1, 8 => 0x3800e78e3c20f3cc077ac60e6001e30f2800f001de31fc1f8f80fc0cf03f0e7fcfff001fe000ff03c00060001e39c0e78e3caf0c33e085000ffffffffffc00ffc1fffe03e07ffffc00000000000380f81ffffffcfffffc01fc
  | 1, 9 => 0x1e39c0e78e3ca0f3cc1f7afff001fe000ff3ff003e1ff1ffff8ffffc0f0ffff1f8306606c019b600000000000018000000003c80c000107ac00001fe000003ffffc0000ffc007f8003fc003ff0780380f81c1fc0fcfc0fc001f0
  | 1, 10 => 0xfffffff8003fcfffffff803ff00001fffff000fffe003fffff80000000f0000e000078e71c61c70d43cf307c141981b0066db3f000000067800001fe000003ff00001fc000007ffffc00ffc00007f3e11e3c7871c28f1c64d98a
  | 1, 11 => 0xfe3fc7ffffffb000000000078e0039e00f283cf007deb1981b0066db3fc03200064078001fe000f203c00061eb000007fffff33000000000380f81c1fc0fcc3f03c600c1e39c007803c20f3cc1f78c6606c0000000332cab5b9c
  | 1, 12 => 0x1981b0066db3fc0320c6e4800ffffe000ff000ffc1fff003ffff800003ffc0007ff380f803e03ffcc3f03f9e0f1981b0066db3fcc800d06786606c019b6cfc30c200188fffff8000000000000007fc7ee7c39fbeffc000000000
  | 1, 13 => 0x1981b0066db3f000000000380f81fffff003fffff9ffcfffff800003fffffff007f000ffe01fff00ffffffffffffc007ffffffcffc00f87ffe6001c0000ff3c000381f31981b0000033ccc800d06780000001980ccc000000000
  | 1, 14 => 0x1e0000e0003c80f0001800399f92019b630332ca8a59dffffffff8e3fe000000000078e71ffffff283cf307deb000000e78e0000000000003ffffffffff003ffffffe000000000000000000000000380f81ffffffcffffff9fff
  | 1, 15 => 0xe07fff1fffc03307ff2780000ffffffff00fffffc1ffc00000007ffc00003ff0000000001fffff003ffffca5fdffffffffffffff03f0e7fcffffffffffffffffffffe0019b9b007edbffccbead7ffc7e06c399b6fff3ecab7bff
  | 2, 0 => 0x3ffffffffffffff06dfffffffc0000000001fc1f8f80ffff0fc0f1803c00001fffff003fffff9fff1e0007fffffc8fffff187ffffffe00000ffc0000000001ff9f8e78e3ca0ffcf1f7affffffffffffffff003e1ff
  | 2, 1 => 0x7ffffc00ccb2a0000000001fffff00030c2001880000000000000cc800006738718fc61c7003c30cf8214000007ffffc00c03200064380f81c1fc0fc3c0fc39ff31fb9f0e7efbffcfbeedfffffffffffffffffffffc01fc
  | 2, 2 => 0xffc0000000000ffffff8003fffffc0000fc3ffffffff3fffffff8003fcffc00f87fc7807038038f203c03061ebe67e07f9900c0334d02918478e7039e38f283cf307dfffffff8066db3ffffffffe7bffffffffff003ffffffffc
  | 2, 3 => 0xfffffffffffff000000000f80f8000000f03c0fc39fe3ffc1fff8003fcffc0ff87fc6606c0003603032028400c1fc1fff87fc3d0fc0f180706606c019b6cfffffff5b9ee03e0007803f3003c0e7f8c78e7039fbeffc3cf307dff
  | 2, 4 => 0xe03fff07ffff3f03ffe7fcc00f8001fc000c00fc01e000000000000000ccb2ad6e7860060019b0cef30ca35b9a1981b0066db3ffffffffffc00001fe000f03ff00001ff000007ffffc00fffffffff078001fe000ff03c00061ff
  | 2, 5 => 0xffc1fff8003fcffc00f87ffffffffffffffc3cf307debffffff07f0000ffffffffc3ffffe39e38ffc3cf33ffeb1e39c000003ca000001f00c7f07e3e03f0303f03c60001fc1f8000000c000001800000001fffff003fffffffff
  | 2, 6 => 0x1e01c0e00e0080f00c180207f07e3e03f033ff0ffe21c000007ffffc0000000007f06606dfffffcfffffff5bfee03e0707f03f3f03f0e7fc3ff001fffffff3fffffe1ff00380007803c2000000078ffffffffffffffffffc0000
  | 2, 7 => 0x1e3fc0e7fe3cb0f3fc1ffac00001c1ff6003ffffc01fc000007ffffc03fffff007f07f07e3e03ff303f03c61ef1ffff807ffc0f003ff1f80000001ffe38003fff3001fcffffffffffff30000000003ffffe01fffffc00ffffe03
  | 2, 8 => 0xe03e0707f03f3c0320c6e4bfffffc1fc0fffc0fc3fff3e03e0000003f300000e780c0000038000f003c00001ebffc007f8003fcffc00187ffffffe00000003fffffe0001e39c7fffffcafffff1f7fc0000039e380003cf3001e8
  | 2, 9 => 0xf03f0e7fcc6606c019b6cfff2febdfff064048f80240003405080006606c019b6cfffffffff9ee03e07fff03f3ffff0e7ffc00001fffffffc0000001ebe03e0707f03c2f03f0e7fcc00e0001e00f083cf307deb
  | 2, 10 => 0xe67e4ff9924c000000000007fe7e3fe3ff383cf307deb000007f8003fc00000007ffffffe00000ff000003fe031981b00000000ccb2ad680380f81c0000fcfc00039ff3000007ffffc00ffc000000380f81c1fc0fcffffffffff
  | 2, 11 => 0xff8007e0003fcff800f87fc00001fffff003fffc001fcfffffffffffff0f000187affffffffffffffff00001fce006071871c31f0c33e08506606dfffff000000000000f9bfb707fdbfffcbfaf7fff80f8001f80fcfc0fc39ff3
  | 2, 12 => 0x3ff07803fffffc1ff6ffc000000000e1c63f1871c35f0030e084380001fe000ff3c000381ffffc1b7fe6dbfffff2afefff80f81c1fc0fcfc00038000e0460f1810400304112000000ffe01fffffc00ffc1e03
  | 2, 13 => 0xe67e4ff8000c0334d52918780f8001e00f0bc0fc39e00e67e4800000c0000002900780001c1fc0fcfc0fc39bf31981b007fff3fccbffd6e786606dfffffcff32cab5b9effc7fff81fc0c3fc1f380300006c019b600c00ca81a00
  | 2, 14 => 0x1c0381801c0400c0300013e6001fe000ff3ff003c1ff000007ffffc00fffffd6ffb80f81c7fc7fcfc3fcf9ff7fffffffffffff0f3cc1f0006606c019b6cfc000035a021fb9c0e78e3fecfbccdf7ff99f93fe649300cd000a061
  | 2, 15 => 0x7ffffc00003ff00003ff001fe000fffff003e1fff9bfb00000000ffffff78007f07e3e03f0003f03c600cfe3fc0e78e3caff3fcfffafffffe019b6cffffffffe00003e0007ffc03003ff0780000ffe01ffff0c00ffc1fe3
  | 3, 0 => 0x7ffffffffffff007fc00001fffff0000000001fce03e0700003f0f03f0e780000ffe01fff00c3fffc7e0c1981b0066db3fccbffd7e7b80f81c0000003c0fc39ff0e07e0f1ff07f3f07f1e7fcc00001ff9b6003ffffc01fc
  | 3, 1 => 0xfffffffe6dbff000000000000001fffff003ffffc019c000007fff0000fffff007f3ffffffffffffc3cf3001e81ff9f8e78e3ce0f3cc1f7afffe71ffe38ff8000000000fffffffffffff003c00778c00001c1fc0ccfc0fc31bf2
  | 3, 2 => 0x7ffffc00ff3fc007e078ffe39ffff2c3cf307debfffff800003fffffffff80fffffe0000000000003fe001fc000f8003cc0fc00187bc78e7039ffff2c3cf307deb0000000000000334d529187f8ff1ffffffeffffffffff
  | 3, 3 => 0xfffffffffffff00000ff80c00001fffff003ffffc01f0ffc007f8003f0ffc00f87fc00001c1fc0003ffffc01f0e1c638000003500000e0803fff8000000003ffffffe00fffff80000000003c0070006606c019b6cffffcabfbff
  | 3, 4 => 0x1e3ff8e78e3ca0f3ff1ffac7f07e019b6cff32cab7b9ee1c0071871c34f0c33e00506606c019b6cff3efbb7fffffffffffffffff03f0007c3fff81fffc0fffc0fc39ff3fffff800003fff0c33ff85c00e0001e0000000f001de0
  | 3, 5 => 0x1981b0066db3f003000660bff001fe000ff00000001e3000007ffffc000f3cc000006606c019b6cfffffff5bfe1e39c0ff8ffca0ffcf1f7bffffffffffffff32cab5b9efffff800003ff00000d680800001fffff003ffffc01e8
  | 3, 6 => 0x1981b0066db3fccb2ad6e7878e71ffe38f2bfff307dffffc007f8003fccf800d87fc0000000000003c30cf82140000000000000fffffd6ffbfff81fe000ff3fffc3fffffffffff8003ffffc00ffffc00001fffff003c0fc00000
  | 3, 7 => 0xffffffffffffff0000e07cc00001fffff003ffffc7dffe03e0707f03f3fffffe7fcc78e7038000f283c0007deb1fb9f7fffffff0000000003ffffe39fbeffc000000000000007ffffc00ffffff87fc79e723fe39f283df347deb
  | 3, 8 => 0xe03e0707f03f3f03f0e07cfe6fedc1ff6ffc000000000e67e4ff9924c0030c4091847f07e019b6cff3fcbf7b9ee0380707e03f3f03e0e7fcfffffe00000003fff33fc001e0000e0000000f000187a380f81c1ff6fcff2feb9fff
  | 3, 9 => 0xffc007f8003fccc800d067bff00000000ff000003e0031e0000e78e3ca0f000187ac6606dfffffcffffffc01fce03e071ff1ff7f03f0e7fdfff183fe041ff3ff047e1ff1fc1b0f80d80c0fc0a180300000039fbe003ffffc01fc
  | 3, 10 => 0xe03e0706603f3f03f0e7fcffffffffffffffc0fc39e00fffff807803c2ffffffff8ff8ff000000003fcff3fe00000007ffffc00fffff007f3ff06dff9b6fffff003e1ffffc63ff8003fcffc33f8ffc78e7039e38f283cffc7feb
  | 3, 11 => 0x1e39c7fffffca000000000000ffe01fff00c000000000fffff800003ff00000f800c6606c019b6cff32cabff9f1e3ff8e78e3cb0f3cc1ffac00000000000000000001ffe00007ffffff0fffffe07fc6606c019b6cfc00ca81a00
  | 3, 12 => 0xfffff8000033cfffffffe7800001fffff0003c00001e8f9be0707f03fffcbf0f7fff99f93fe649000cd354a460ffffffff8e3fefffffffffffffffc1fc0fcfffffffe001fc1f8f80fc0c0fc001803000fec01ff600c00fe81e00
  | 3, 13 => 0xfffffffffffff0fc0f18033f8ff1f9ff8fec3cf307deb1f8007f8003fcffc00d87ff8718fc61c70d7c30038014ffc007f8003fcff000f87ef80f81c1ffffcfc0fc39ff3ffc007f8003fcffffffffffffffffffffffc000000000
  | 3, 14 => 0x39c0078e002003cc070000000000000003ffffc01fcffc007ffffc00ffffff87f000001fffff003c000001f0e03e0707f03f3f03f0e7fcfff001fe000ff3ff0cfe3ff1e39c0e7efbca0f3cc1f7affffffffffffffff003e000
  | 3, 15 => 0x1fb9f0e78fbce0fbce1f7bc00001fffffffc3f03c61fffffffffffff3f000000000380f81ffffffffc0fc39fffe1c0371861835f0c22e085380f81c1ffffcfc0fff9ff31fc1f8fe6ff3fcff2fdee7800001fffff0003f03c000c
  | 4, 0 => 0x1981f8066ff3fccb2fd6e7b80f81c1fc0fcfc0fff9ff31ff9c0ff8e3ce0ffcc1f7bc7800038000f233e00061ffe0000700003f0fc800e07ffffffe00000003ffffc00001fc1f8e00e0080fc0f1802000001fffffccffffff1bfe
  | 4, 1 => 0xf9bfb707fdbfff03f0e7fcc00001fffff003ffca801fc1fc1f8f80000c0fc0f1803078e7039ffff283cffc7deb000007ffffc00fffff187f380f81c1fc0fcfc3fcf9ff7000007ffffc00fffff07ff3ff00038000ff3ff003e1ff
  | 4, 2 => 0x7ffffc00fffff007fc0000000000003ffffffe00f981b7066dbfffcb2af6ffc000003e03f03000000000c000007ffffc00fffffe0ff3ff001ff980fffffc83fbfffe0007f8003f8ffc00f87fc00e01c1fc0fcfc0fc31ff3
  | 4, 3 => 0xe1c63f1800034f0c33e0853ffffffffc0ffc0000000001fc1f8f80fc0c0ffff1f8307f07ffffffffc3f03c61fffffff800003ff00000ffffc00001fffff0033efb801fc1fc1f8f80fc0c0fc0f187ff80f81c1fc0fffc0fc39ff3
  | 4, 4 => 0x6380071c010003300803ff001fe000ff3ff003e1eb1fb9f00000000fffffdf80000001fffffffc0000001ff1e39c0e7ee3fbcf3ecdffec00f8001fc0f0c00fc01fe31981b7fffffffccb2ad6ffc00000019b6cfc00000019e
  | 4, 5 => 0x1fc1f8f80fc0c0f00c18023ffffe00000003fffff9e00e186370071835f0832e085380001c00000c3c000380101e0000e0003c8000000078c7f07e3e03f030000000000000007fffffff00000007cc7f07ffffff033ffffc61fc
  | 4, 6 => 0xfffff800003ff00000e780fff001fffffff0000000000ffffffffffc00fffff007f3ff00000000cf3ff003e19e1e39c0ff8ffce0f3cc1f7bc000003e03f0003f03c000cfffffffffffff00000007ffffffe3e03fffc3f03ffe0f
  | 4, 7 => 0xe03e0007803c2003c00778c00001fe649300000000061198007f80033cffc00d07fbffffe000000033efbb7e00e67e4ff9924c0300d021187ff001fe0000f3ff003e01c003ff80000003000000780000001fffffffc000000000
  | 4, 8 => 0xfffff80000000fffffff803ff001fe000ff3ff00381fffffe07fffffff000000000078e7039e38f283ff3c7deffffff8066dbffccb2affe7c6606c00000cfc000035a02fffffffffffff003ff078006606001830cfb32c23599e
  | 4, 9 => 0x1e0000e0003c80f3cc1f7afffffe00000003f2febde00fffff80000000fff2afe80000001fffff00332000019ce0000700003f0f0320e6fcfffffe00000003ffffc7c00e03e0707fdbfff03f0e7ffc0000000000003ff003e1ff
  | 4, 10 => 0xffc1b00000000ffffffe80380f81c0000fc3c000381f30039c0078e3c2003cc0778c0007e0003f0000003c0000e03e0707f03f3c03e0c7fcc0000001fff00c000000000ffffff07f03f3f03f0e7fcfff001fe000ff3ff003e1ff
  | 4, 11 => 0xfff9c7ff8e3fe0f3cc1f7af99f93fe64930000000a4611981b00000000fffffd6803ff18ffe000ff7ff003e3ff1981b0066db3ffcf3bf6e7800001ffffffffc30cf83ff1f81f0e00f80c0f80e180306606c019b6cfff2feb5b9e
  | 4, 12 => 0x1fc1f800000000fc0f18003ffffe01fff00fffffffe001e39f0e7efbcb0f3ee1ffac78e71fffffffc3cf307dff000000e78e3ca00000007afffffe00000003fffc3fe001981b0066dbffccb2ad6e7fffffe00000003fcff3fe00
  | 4, 13 => 0xffc1fff80fffcffc0ff87fc7f0003e0000303f000600ce03e0707f03f3f03f0e7fffffffe00000033ffffffe00ffc007f8003fcffc0ff87ff99f93fe649300cd354a400fffffffffffff0000018003ffffe3e03f033ffffffe0c
  | 4, 14 => 0x1e39c007803ca003c01f78f80f8001e00003c0fc39fe0fffff80000000fffffff83380f81c1fc0fcfc0fc01df3000007ffffc00fffcc007f3ffffffffffffc00000a401ffc007f80033cffc00f87fbfffffffffffff32ca8019c
  | 4, 15 => 0xfffff8066db3f000000000000ffe01fff00c00f301c00fffff8e78e3ca0f3cc1f7ac00e0001e00f0b00f831fe31e3fc8e79e7ca0f3dd1f7afffffffffffff00000000001981b0066db3ffff2ad6e7878e7039e38ffc3cf307deb
  | 5, 0 => 0xf9bfb7fffffff000000000000e0001e00f0800f001c00e1c63f1871c35f0c33e0803ff001fe000ff3ff003e1fc003ff807ffc00003ff0780000000000000003f03c600c000000066d8000000000003ff001fe000ff3ff003e19e
  | 5, 1 => 0xe03e000660333f03f0e7e4800001c61c70d4000000014ffc007f8003c8ffc00f87fc78e7039e38f2bfffffffff00000000000000f3cc1f7ac00001c1fc0fcc0000001f31981b0066db3fccb2ad6fff80f81fe649300cd3548461
  | 5, 2 => 0xfffe07fff03ffffc00f87ffff06dfe000ff3ffcabfbff0039f007ef803003ee078007f07e3ffff03c3f03c600ce03e0707803f2f03f0e7fcfffffe00000ffc00ffffe03e03e0707f0033f03f0e784000e7001fff00800ffc1c00
  | 5, 3 => 0xfffff800003ff0fc0fff83c000000000000000003fe03e03e0707f03f3003c0070006606c019b6cff3fcbf7b9effc007f8003fcfc800f07ffff001fe000ff3ff00001fce03e0707fdbf3f03f0e7fcfff001fe000ff3fffffe1ff
  | 5, 4 => 0xfffffffffffca00000000006606c019b600332cab5a00000007ffffc00fcbfa007f00000000000003ffffffffffffff800003ff00000ff80000ffe01fff00c00ffc1e00ffc00700003fcffc00f87ffffffffffffffc00003ffff
  | 5, 5 => 0xe03e0707f03f3f03f0e7f8fff001fe000ff3ff003e1f3003ff80000000003ff0780380001fe000003ff00381fcfffff800003ff000001f00f87ffe01fff0dc00fff9e00e1c6071870035f0c30e0853ffffe00000003ffffffe14
  | 5, 6 => 0xe03e0707f03f3f03c0e77cc7fffe3fffff3c3fffc7fef003800e78e3ca003c0077ac66ffe01fffcff32fff5f9e0000000000000fffffffff078e7e39e3ff283cf3c7deb003e480192400000d501003ff06dff9b6ffc000000000
  | 5, 7 => 0x1e0007f800000ffc00187f000001ffffffcc0000001ffe03e0707f0333f03f0e7fc86606c01fffcff32cab5b9ee1c63f0070031f0c33e0843ff001ffffffffff003e1ff0000000000000fffffe7ffc00e0000000f0000f001de3
  | 5, 8 => 0x3ff807ffc03003f00780000ffe01fff00fc3fff9e14fffff80000000fffffffffc0000000000ffc000000003e03e0707f03f3f0320e6fcf99f93fe649300cd3540060e03e0707f03f3f03f0e7e4b80f93c1fc9fcfc0fd79ff3
  | 5, 9 => 0xffffc7fffe3ffffffcffffc7ee7c019b6cff3efbb7f9efe39c7e78e3faff3ccff7ec7ee7c000000033efbb7e001981b7fe6db3ffff2ad6ffbe6fec019b6cfff2febdf9e198007fffff3cfffffd07fbff013fe009ff3ff017e1ff
  | 5, 10 => 0xfff9c7f8003fcfffccff7fc0000000000003c0fc00000f9bfb707f03f3fcbfaf7fcfffe71fffffffbffffffdfffe3fc7e7fe3fbf03f0e7fcc00e01ffffff0bffffc1dfffffff8e7efbfffffffffffc78e7039fbef2b3efb87dff
  | 5, 11 => 0xffc1b7fffffffffffffefffffffffffffffffffff5bfefffffffffffffcfbeedfffc78e7039e38f2bffffc7deb000007e7fe000ff3fc007e000e01c1fc0f0bc0fc01df3e1c6380000000f0c33e0803e0fe1c1ff0feff0fe3dffb
  | 5, 12 => 0xfff9f7ffefbfffffeeffffffff81c1fc0fcffffc3fff3e03e07e7fe3f3ff3fce7feff8f81f9fc0feffcfc3fffb000007fe6d800fff2a007f06606c39fbecff3efbb5bfefffff8e78e3cafffffff80018e10386083000c3102461
  | 5, 13 => 0xe0000707f03f0f03f0e07cf80001c0000fc0000000000000000e7ef800cfbee007f3ffffffffc0ffffffffffff0000071871c00f0c33000538000000000003c00038000fffff8e0003c8ffffffffaf80e01c1e00fcbc0f039df3
  | 5, 14 => 0xfffffffffffffffffffffcfffffffffffffffffffffff0000000000000ffc0000003feffdf9ffeffffeffbfffffff807ff803fefffc0ff7fc78e71ffffff2bffffc01fc1fb9f0e7efbffccb2ad6e7bffffffffffffff2febdfff
  | 5, 15 => 0xfffe000000000ffff0ff803e6fec00000003f2febde001e39c7e7fe3caff3fc1f7efff06c019b6cffffcabfb9effc187fe0c3fefff08fe7fffffffffffff2bffffffffffffffffffff3ffffffffff80000039e38003ffffc01e8
  | 6, 0 => 0xfffffffffffffff3fcfffefffe7000000003fff33fc0000000707fd800fcbfa007f000001c0000003c000001f0fffffffe6dbfffffffffffffffffc1ff6ffffffffffffffffffffffffffff2afefff8718fc61c70d4000000000
  | 6, 1 => 0x1981b7ffffc00fffffd6ff000001fffc0003fffc001fcf9bfb7fffffffffffff7fffffffffffffffffffffff9effffffffffffffffff1f7ffffe71ffe38ffbff003e1ff1e39c00000000fffff1f003ffffe01830c2bfffffff8a
  | 6, 2 => 0xffc007ff8e3fcfffccf87ffff00038000f23ff003e1ebffffffffffffffffccff7ff80f81c0640300c03408461ffffffffffffcffffffffff99001fe000300cd000a061ffc007ffffffcfffff007f00600c001860d70208b0214
  | 6, 3 => 0xfffffffffffffcc800d067860061fffffc2bffffc59feffc00700003f0ffc00f87cfffffffffffffc30c20598a1e39c7ffffc00fffff1f7f3e6fedc1ff6fff32cab5b9efffffffffffffccb2ad6803fff81fffffffffffffffff
  | 6, 4 => 0xfffff8066db3fccb2ad6e7bffffffffffffffffc3ffffffffffffffffffffffffff07ee7dfffffffffffff7fffffffffffffffffffffe7fff99f9200000000cd354a400000007f992400334d5001807ee7c39e38f2b3efbb7feb
  | 6, 5 => 0xffc00000000000000000003ffe7039e38f2bfff33fdebfffff80000000ccb2ad6803ff001ff9b6ff3ffcabe1fffffff8e78e000ffffffffa3ffffff9ff8fefffffffffbfe3fc707f03f3ff3fcfffcfff06dff9b6fff32cab5b9e
  | 6, 6 => 0xffffffffffff3ffffffffffff06c00000003ffcabfa001981b707fdb3ffcbfad6ffbff001fffc0ff3fffc3e1ffffffb7fffdbffffffafffffffffe01980ccffffffff92fe0007e0003f8ff000f87effffffffffffff00c831b92
  | 6, 7 => 0x3ffffffffffffffffffffebfffff8066d800fffffffe73ffffffffffffffffffe1ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd007faa4bfcffd40fb7fd28e2091e00f0954f01fde3398bb12e6db3fccb2a84e73fffff2556da8fffffffea3ea900742a03f0f5140fb7cd78e70b9e38f297cf31fdeb95656fffffd5caaebf00570e62a44b992cfe22882131c
  | 0, 1 => 0x398bb12e6db3f88a2a84c70e62ec4b9b6cff32cab5b9e6a9a9346e03f3d5360fffcdfe400faa92ff37e503edff154168b80fc0c0ac0f00033aafa5d1fc0fcfd4fc3fff37b90036aa4bfcdd940fb7fce62ec4b9b6cfe228aa131c
  | 0, 2 => 0x6a9a9000002a355140ffa8d78400b8a10f217c501edeb95656fffffd5caaebf00573fffff2556da8fffffffea36aba9347e03f3d53e0fffcc00bfe0156d00c00afc12000000036aa495c0000000573fffff2556da8fffffffea3
  | 0, 3 => 0xfffffffffffffaaebf84d725595bfffff573ffffc01fcfffffffffffffaaebf84d73ff40124000a83ff503eca3398bb12e6db3f88a2a84c71ee6ecdbbb6fff76dabffff95456cb81fc0c2ac1f0003201bff0556d00c81afc1200
  | 0, 4 => 0xc6744ed1924c0334d529187ffffffffffffeabafe135c95656fffffd5cfffff007f3ff401fea92ff3ff503edfffffffc955b6a3aaebf848025595b2556d003ffffc00a0ffd007faa4bfcffd40fb7ffffffffffffffeabafe135c
  | 0, 5 => 0xeabe9747f03f3f53f0fffcd78e70b9e38f297cf31fdebfffffc955b6a3fffffffa8fff401fea92ff2ab002015c5e163ae2d57c95f1737bfae5595bfffff573ffffc01fc398bb12e6db3fccb2ad6e7bff401fea92ff3ff503edff
  | 0, 6 => 0x398bb12e6db3fccb2ad6e78e62ec4b9b6cff32caa139c7fbbf3efefbffdfbeefffff19d13b4649301dd755ece3fffffffffffffffffffffffaafa5d1fc0fcfd4fc3fff380440c1010400204110000178ffeb9f7df2d7cffdffeb
  | 0, 7 => 0x398a912a24b3fcc900d6e79aa6a400000a8c00003fe03fffffc955b6a3fffffffa8faafa5d1fc0fce80ac21350398bb12e6db3fccb2ad6e78000000000000154501eca3398bb12e6db3fccb2ad6e7978e70b9e38f297cf31fdeb
  | 0, 8 => 0xea9a9746e03f3f5360fffcce60004a892cf332403499eeabe9747f03f3f53f0fffce55001fea92573ff50001fc7f9003eaa4bfcdf940fb7fffffff2556da8fffffffea395656dbf7fd1cfffff006f2f7bfffffffdfeabafe135c
  | 0, 9 => 0xa1c63d1871c35a0c3380853ff401fea92ff3ff503edffb5c77db87fc3daac3f80870a22a441980ccf10c835b92046ff8955b403026bf0480055ba42f55203c2bac0120c95656fffffd5cfffff007f12840090a00f0154501ede3
  | 0, 10 => 0xffffffd7fb7f3aaebf84d4178e70b9e38f297cf31fdebfffe97fff4bffaaeb084d70e62a44b992cff32c835b9effd00490002a0ffd40fb28d084000000020154501eca31101212e6d91cccb2a00670e62ec4b9b6cfe228aa131c
  | 0, 11 => 0xffffffffffffffffffffffe00901d1fc054280ac00150a1effd1d7bc37a0ebf848525595bfffff573ffffc01fc5e39c2e78e3ca5f3cc7f7ac00000daa9257154501edfffffffc955b6a3fffffffa8faafa501540a8fd4fc3fea3
  | 0, 12 => 0x288a912e64b3fc4320d6e7a5595bfffff573ffffc01fcffd007faa4bfcffd40fb7fd78e70b9e38f2828a3011482ccad99662733c6725d6e4bffffffffffffeabafe135c5e3142e78e3c85f3cc7b7ae55001fea92572ab000015c
  | 0, 13 => 0x398a912e64b3fccb20d6e79ee400daa92ff376503edfffffffffffffffffffffffffaafa5d1fc0fcfd4fc3fff3398bb12e6db3fccb2ad6e7bfaff5f9ff8feffcff3fffbeabe9747f03f3f53f0fffcce69124acdbcf332657499e
  | 0, 14 => 0xffffffd7fb7f3ffffffffcdfe6ecfbbb6fff7edabffff398bb12e6db3fccb2ad6e78e62ec4b9b6cff32cab5b9e15416bd2ab5500ac0f00543aa6a5d1b80fcfd4d83fff395656fffffd5caaebf7b57daaea4d1f80fcf54f83fff3
  | 0, 15 => 0xbdeffdbf7ff3ffffff84ef178e70b9e38f297cf31fdebfff9c7ffaebfefffccff7ffee401daa92ff3f6503edffdf5007faa4bdcffd407b7fce62ec4b9b6cff32caa139cfffffc955b6a3fffffffa8fffffff5fedfcfffffffff3
  | 1, 0 => 0x6a9a9000002a300000ff80d7de7abfe3ff397ff3dfdefffd007faa4bfcffd40fb7fc00bfe0156d00d54ffdfea3eabe942d54aaff53f0ffabfaafa591f40f8fd4fc3ffe3fffffef7df7ebffffffffad78e7021428a097cf31fca3
  | 1, 1 => 0x5e1982e68c3ca5f3487f7ae5595bfffff573ffffc01fc0000036aa495c551407b7fe87001460820d2830020014ea916f42ab7f0f514ffb7ce5595bfffff573bbefc01dc398a912e64b3fccb20d6e78e62ec4b9b6cff32cab5b9e
  | 1, 2 => 0xffd007faa4bfcffd40fb7ff19d13b4649300cd354a461398bb12e6db3fccb2ad6e7b19d13b4649300cd355ec63a086150070031a0030808406026009830c2930c21598aeabe9747f03f3f53f0fffcce62ec9132498f32cab5ac2
  | 1, 3 => 0x398bb12e6db3fccb2ad6e78e62ec4b9b6cff32cab5b9e80240747f0150f53f0007c1aa6a4daa92ffc00003ff5feabe9405502a3a02b08480168e6099e30f2974f21fdebfffffef7df7ebaaebf84d2178e70b9e38f297cf31fdeb
  | 1, 4 => 0x5e3142e78e3c85f3cc7b7af19d13b4649300cd354a461ffd007faa4bfcffd40fb7fc00000daa9257000000015cb9cfbd3e7df3fa8e3b84c705505a2e03f0317f53decaf34a352e78e1695f3cc80fa178e70b9e38f297cf31fdeb
  | 1, 5 => 0x95656c955b400fffff00280e62ec4b9b6cfe669aab73dfebfd7e7fe3fbaa2bc84d6319d5bb466d300cd37ca461fffe97fff4bffffff0fffffaafa5d1fc0fcfd4fc3fff3398a912e64b3fccb20d6e78000000000000154501eca3
  | 1, 6 => 0x156568b91fc0c0ac9f0003000000daa9257000000015c398bb12e6db3fccb2a84e7178660b9a30f297cd21fdeb5f1003eaa4bdcdf9407b7fdaa6a4d1b80fcf54d83fff3398a912e64b3fccb20d6e7a00901d1fc0543d4fc001f0
  | 1, 7 => 0x4b78aa5f81fc655fc37f79d2862091a00f0954d01fde36a9a9000002a311040ff88ce62ec4b9b6cff32caa139c0000000000000551407b28deeeecdbfb6fff76fabffff5e1003eaa4bdc5f1407b7fc00bfe0156d00c00afc1200
  | 1, 8 => 0x5e39c2e78e3ca5f3cc7f7ad68e6099e30f2974f21fdeb154168b80fc0c5fd4f7b2bfff401fea92ff3ff503edff5e39c2e78e3ca0a28c0452000bfedbfff57c00afc135cfffffffffffffaaebf84d73fffffffffffffffffe13fc
  | 1, 9 => 0xdf7deef7df7cafffff7f7afffd5bfffffff3fffffedff156ff8bd5fc0f0aebf04830e62ec4b9b6cfe228aa131c5a100262843c85d1407b7ae5595bfffff573ffffc01fcffd007faa4bfcaac0080573aafa5d1fc0fcfd4fc213f0
  | 1, 10 => 0xffffffffffffffffffffffdaad5a0156da8000affec03fffffc955b6a3fffffffa8d78e70634aaa597cf31fcb7398bb12e6db3f88a2a84c725595bfffff573ffffc01fc95656fffffd5cfffff007f2613630d871c29b1c65598a
  | 1, 11 => 0xfffffffffffffaaebf84d7178e20b9e10f297cf01fdeb398bb12e6db3fccb2a84e737d401fea92f73ff501edffbdeffffffff7faaebf84d73aafa5d1fc0fce80ac213505e39c2c78a3c25f3cc7f78ce62ec4b9b6cff32cab5b9e
  | 1, 12 => 0x398bb12e6db3fccb2ad6e7800bfedbfff57c00afc135c954a97faa495fffd4004ff1ff6fe2e03fabc2b03ffe0f398bb12e6db3fccb2ad6e78e62ec4b9b6cff32caa139cfffffc955b6a3aaebf84801feefcfbfbeffe2aaba135c
  | 1, 13 => 0xbdeffdbf7ff3faaebf84c73ffffffffffffffffffffff6a9a9000002a35514084a8000bfe0156d00d54ffdfea3fff56fffffffcffffffb7ffee401daa92ff3f6503edff398bb12e6db3fccb2ad6e78a22a441980cce008821310
  | 1, 14 => 0x5e1002e2843c85f1407b7ad4c4484b9b667332ca8a59dfffffffffffffaaebf84d737df7bffffff7bffffdfdff142142e78e1480a28c00523ffffffffffffffffffffff95656c955b400aaebf00003ffffffffffffffffffffff
  | 1, 15 => 0x806ffc155b403206bf0480255bfffffff57fffffc13fc002568055b400002bf000025595bfffff573ffffca5fdfffffffffffffffffffffffffffffffffffffffffffff7bbbb36fedbffddbeaffffdfe6ecfbbb6fff7edabffff
  | 2, 0 => 0x551407b28fffffffffffffeabafe135c154168b80fc0c0ac0f000325595bfffff573ffffdedffdf756ffffffdcfffff7b7fdaa6a400000a8c0000212005f79eaf78f7ca5ffcf7f7afffffffffffffffffffffff
  | 2, 1 => 0x95656fffffd5ceefbf007725595bfffff573bbefc01dc1100012a2491ccc900006728718f461c70d6830ce021495656fffffd5ceefbf00773aafa5d1fc0fcfd4fc3fff37fbbf3efefbffdfbeeffffffffffffffffffffffe13fc
  | 2, 2 => 0xfff56c955b6a0ffffffb28fffffff5fedfcfffffffff3ffffffffffffffffffffffd78450b8a38f217c531edebc67406d1900c0334d02918578e70b9e38f297cf31fdebfffffdbf7ffbffffffffeffffffffffffffffffffffff
  | 2, 3 => 0xfffffffffffffaaebf84d73aafa591f40f8fd4fc3ffe3ffd16ffaafffcffd4ffb7fc440480a03603022028000c154169b82fc1c0ac0f00072f7bff6fdffcfffffff5bbe6aba9247803e3553c0fff8d78e70fbebaf797cf31fdff
  | 2, 4 => 0xeabfff47fb7f3f53fffffcc00ba40154000c00ac0120000000000000004410052208e22e4499b0cef30ca35b9a398bb12e6db3fddb6affeff7d401fea92f73ff501edff95656fffffd5cfffff7b7fd78400faa92f717c501edff
  | 2, 5 => 0xffd007faa4bfcffd40fb7ffffffffffffffffffffffffffffffd7fb7f3ffffffffcdfaef4b9e38fad7cf33ffeb4a18800000282000007f00c5505a2e03f0302b03c000c000000000000000000000025595bfffff573ffffdedff
  | 2, 6 => 0x140140a00e0080a00c000205505a2e03f0302b03c000c95656fffffd5caaebf00572f7bfffffffdfffffff5bfeeabe9747f03f3f53f0fffcfffd5bfffffff3fffffedff4a388247803c2553c07f78ffffffffffffffffffe13fc
  | 2, 7 => 0x5e3fd2e7de3cb5f3fc7ffae5595bfffff573ffffc01fc95656fffffd5cfffff007f17d45abea3ff317f53dedef002ff8055b403002bf0480255851ffeba573fff3001fcfffffffffffffaaebf84d71aaffe0156da8c00afffe03
  | 2, 8 => 0xeabe9747f03f3e43b0d6f4baafa5d1fc0fcfd4fc3fff36a9a9000002a300000ff80d78400b8a10f217c501edebffd007faa4bfcffd40fb7fffffff2556da8fffffffea3df7deffffffdefffff7f7fc50850b9e385217cf3001e8
  | 2, 9 => 0x551407b28ce62ec4b9b6cff76dabffbf04404890024000240500000e62ec4b9b6cff76dabffbffffe97fff4bffffff0ffffc00000daa9257000000015ceabe9747f03f3f53f0fffcd28e2091e00f0954f01fde3
  | 2, 10 => 0xc6744ed1924c022495001017de7abfe3ff397ff3dfdef0000036aa495c0000000571aa6a400000a8c00003fe03398bb00449223ccb2ad6a0baa6a5d0a80fcfd4503fff395656fffffd5cfffff007f3aafa5d1fc0fcfd4fc3fff3
  | 2, 11 => 0xff9007eaa4bfcff940fb7fe5595bfffff573ffffc01fcffffffffffffffffffffffffffffffffffffffffe13fca1c63d1871c35a0c3380852f7bfffffffdfeabafe135cfbbfb76ffdbfffdbfafffffaafa5d1fc0fcfd4fc3fff3
  | 2, 12 => 0x3ffffffffffffeabafe135ca1c63d1871c35a0c3380853aa401daa92ff3d4503edffffdbb7feedbfffff6afffffaafa5d1fc0fcfd4fc3fff380440c1010400204110000000bfe0156d00c00afc1200
  | 2, 13 => 0xc6744ed1924c0334d529187aafa591f40f8fd4fc3ffe342100000000800000029007aafa5d1fc0fcfd4fc3fff339aff92f7ff3fccbbfd6e7af7bfffffffdffbbeff5bde95456cb81fc0c2ac1f00030002ec0112400c008a81200
  | 2, 14 => 0x140281801c0400c0300013ff401fea92ff3ff503edff95656fffffd5cfffff527fbaffafd7fc7fdfd7fcffff7ffffffffffffffffffffffce62ec4b9b6cfe228ab5b1e7fb9c3efaebfedfbccff7ff19d13b4649300cd354a461
  | 2, 15 => 0x95656fffffd5caaebf00573ff401fea92ff3ff503edfffffffc955b6a3fffffffa8c5505a2e03f0302b03c000cfebfd6e7de3ebff3fcfffaffffff6fdffefffffffffbf002ff8055b403002bf0480128ffe91f6df0d54ffdffe3
  | 3, 0 => 0x95656fffffd5cfffff007f000000daa9257000000015ceabe9747f03f3f53f0fffcc00bfe0156d00c00afc1200398bb12e6db3fccb2ad6e7baafa5d1fc0fcfd4fc3fff3eafe9f57f07f3f57f1fffce5595bfffff573ffffc01fc
  | 3, 1 => 0xfffffffffffffaaebf84d725595bfffff573ffffc01fc95656fffffd5cfffff007f3fffffffffffffffffe13fc5e39c2e78e3ca5f3cc7f7afffe71ffebaffaaba32115cffffffffffffffffffffffea2ba5d1fc0dcfd4fc35bf2
  | 3, 2 => 0x95656fffffd5cfffff007f178ffeb9f7df2d7cffdffebfffffc955b6a3fffffffa8daa6a400000a8c00003fe035f5002fa84bcc5fd407b7bd78e70b9e38f297cf31fdeb00000000000001104029087ffffffffffffffffffffff
  | 3, 3 => 0xfffffffffffffaaebfffd7e5595bfffff573ffffc01fcffd007faa4bfcffd40fb7fe5595bf5fed543ffffc01f020821000000210000080803fffff2556da8fffffffea3fffffc955b6a3fffffffa8ce62ec4b9b6cff76dabffbf
  | 3, 4 => 0x5e3ffae7df7cb5f3ff7fface62ec4b9b6cff32cab5b9ea1c42d1871c34a0c3380050e62ec4b9b6cff76dabffbfffffffffffffffffff84ff3fffa5fffd2ffffffc3ffff6a9a9000002a300000ff80d28e2091e00f0954f01fde3
  | 3, 5 => 0x398bb12e6db3fccb2ad6e7bff401fea92ff3ff503edff95656fffffd5cfffff007f0e62ec4b9b6cff76dab5bbe5f79eaff8ffce5ffcf7f7bffffffffffffffbbeff5bde6a9a9000002a300000d680a5595bfffff573ffffc01fc
  | 3, 6 => 0xbdeffdbf7ff3feefbfd6e7b7de71ffebaf7bfff31fdffffd007faa4bfcffd40fb7fc00000000000000000000000000000000000551405228bfffa5fffd2ffffffc3ffffffda97faa4bffffd40ffffe5595bfffff573ffffc01fc
  | 3, 7 => 0xffffffffffffffffffffffe5595bfffff573ffffdedffffffffd7fb7f3ffffffffcd78620b8a10f297c501fdebfffffffffffffaaebf84d73ffffffffffffeabafe135c95656fffffd5cfffff7b7fd79e72bde39f297df35fdeb
  | 3, 8 => 0xeabe9747f03f3f53f0fffcfeefeddbff6ffea2aea135cc6744ed1924c0334d529184f72fe6f9bfcff3bcbf5b9eeaba9747e03f3f53e0fffcffffff2556da8fffffffea35e1002e2843c85f1407b7afeefeddbff6ffff6febffff
  | 3, 9 => 0xffd007faa4bfceed00d2779aa40000000a8000003ec035e1002e2843c85f1407b7aef7bfffffffdffffffe13fceabe974ff0bf7f53f0fffdfff503fead3ff3ff547edff154120b80d80c0ac0a000325595bfffff573ffffc01fc
  | 3, 10 => 0xeabe9747f03f3f53f0fffcffffffffffffffffffffffffffffed7db7e3ffffffff8ffaff521568a8ffcff3fea395656fffffd5cfffff007f3ff6edffbb6fffffdabffffffd63ffaf5ffdffd73fbffd78e70b9e38f297cf31fdeb
  | 3, 11 => 0xdf7deffffffdeaaebf0457000bfe0156d00c00afc12006a9a9000002a300000ff80ce62ec4b9b6cff32cabff9f5e3bd2e78e3cb5f3cc7ffac0000000000000000000000fff56fffffffcffffffb7fce62ec4b9b6cfe228aa131c
  | 3, 12 => 0xfffffdbf7ffbffffffffefe5595bfffff573ffffc01fcfbbe976ff4bfffdbf0fffff19d13b4649300cd354a461fffffffffffffffffffffffffffff5fedfcfffffffff3154168b80fc0c0ac0f0003000bec0156400c00ae81200
  | 3, 13 => 0xfffffffffffffaaebf84d73faff5f9ff8feffcff3fffbffd007faa4bfcffd40fb7fe8718f461c70d6830ce0214ffd007faa4bfcffd40fb7ffaafa5d1fc0fcfd4fc3fff3ffd007faa4bfcffd40fb7ffffffffffffffeabafe135c
  | 3, 14 => 0x29c0050a0020028c0400000000000000015450000a0fff56fffffffcffffffb7fe5595bfffff573ffffc01fceabe9747f03f3f53f0fffcfff401fea92ff3ff503edff5f39e3efefbdedfbee7f7ffffffffffffffffffffffff
  | 3, 15 => 0x5f39e2ef8fbce5fbce7f7bc00000daa9257000000015cfffffffffffffaaebf84d73aafa5dbfd2fffd4fc3ffffa1c2351861835a0c2280853aafffd1fedfcfd4ffffff33dcbf9be6ff3fcef2fd6e7a5595bfffff572abafc015c
  | 4, 0 => 0x398bf92e6ff3fccb2fd6e7baafa5d1fc0fcfd4fc3fff35f79c2ff8ebce5ffcc7f7bd7c400faa92f737e501edfffb90076aa4bfcfd940fb7fffffff2556da8fffffe12a0154168b00f4080ac0f00022f7bfffffffdfffffff5bfe
  | 4, 1 => 0xfbbfb76ffdbfffdbfaffffe5595bfffff573ffffc01fc154168b80fc0c0ac0f0003178f7ab9f7df297cffdfdeb95656fffffd5cfffff007f3aafa5d1fc0fcfd4fc3fff395656fffffd5cfffff007f3ff401fea92ff3ff503edff
  | 4, 2 => 0x95656fffffd5cfffff007f0000000000000154501eca3fb9bb76eedbfffdb6affffc000000a01203000000000c95656fffffd5cfffff007f3ff6a5ffb92fffffd83ffffffd007faa4bfcffd40fb7ffaafa5d1fc0fcfd4fc3fff3
  | 4, 3 => 0xa1c63d1871c35a0c3380853ffffffffffffeabafe135c154168b80fc0c0ac0f000305505afeabf5702b03c015c6a9a9000002a300000ff80e5595bfffff573ffffc01fc154168b80fc0c0ac0f00033aafa5d1fc0fcfd4fc3fff3
  | 4, 4 => 0x63800514010003300803ff401fea92ff3ff503edfffffffc955b6a3fffffffa8c00000daa9257000000015c7ebbd3e7ee3fbdf3ecfffed28fa491f40f0d54fc1ffe3398bb36eedb7fccb2ad6f78000004a89247000000011c
  | 4, 5 => 0x154168b80fc0c0ac0f00033fffff2556da8fffffffea3a186350871835a08328085282001400800c28000200105e1002e2843c85f1407b7ac5505a2e03f0302b03c000c0000036aa495c00000005725595bfffff573ffffc01fc
  | 4, 6 => 0x6a9a9000002a300000ff80fffd5bfffffff2abafe015cffffffffffffffffff84ff3ff4016e892ef3ff503edbf5e39c2ef8ebce5f3cc7f7bc5505a2e03f0302b03c000cfffffffffffffaaebf84d71ff6fe2e03fabc2b03ffe0f
  | 4, 7 => 0xeabe9647d03e3f53f0fff8c0000090200100000000040bdc007faa4b7cffd40d27fbfffff2556da8fffffffea3c6744ed1924c0334d529186d70016e0920f2ab002001c000a900000003000000480000000daa9257000000015c
  | 4, 8 => 0xfffffc955b6a3fffffffa8fff401fea92ff3ff503edfffffffffffffffaaebf84d7178e70b9e38f297cf31fdeb7b9bb12e6dbbfccb2affe7ca22a40000088c000035a02fffffffffffffaaebf84d70e62604b8b2cfb32c23599e
  | 4, 9 => 0x5e1002e2843c85f1407b7affffff2556da8fffffffea3fffffc955b6a3fffffffa8e5595bfffff573bbefc01dcea9a9746e03f3f5360fffcffffff2556da8fffffffea3eabe976ff4bfff53f0ffffc000000000000154501eca3
  | 4, 10 => 0xfffffc955b6a3fffffffa8faafa5d1fc0fcfd4fc3fff34a39c2478a3c2553cc7f78c0005a0002d0000003c0000eabe9747f03f3f53f0fffcc0000000000000000000000ffffffd7fb7f3ffffffffcfff401fea92ff3ff503edff
  | 4, 11 => 0xfff9c7ffaebfefffccff7fd084009020030000000a441bdeffc955b623fffffd6a8bff485fea92ff7ff503efff398bb12e6db3fccb2ad6e7800000daa9257000000015c150160a80f80c0a80e00032e6bed4bdf6cfff6feb5bbe
  | 4, 12 => 0x154168900b4000ac0f00003fffff2556da8fffffffea35e3bf2e7cf3cb5f3ee7ffad78e70fbebaf797cf31fdff00000262841480000000523fffff2556da8fffffffea3398bb12e6db3fccb2ad6e7bfffff2556da8fffffffea3
  | 4, 13 => 0xffd16ffaafffcffd4ffb7fc550002e0120302b000000ceabe9747f03f3f53f0fffcffffff2556da8fffffffea3ffd007faa4bfcffd40fb7ff19d13b4649300cd354a461fffffffffffffaaebf84d73fffff2f57fabfffffffeaf
  | 4, 14 => 0x4a388247803c2553c07f78faafa591f40f8fd4fc3ffe3fffffc955b6a3fffffffa8faafa5d1fc0fcfd4fc3fff395656fffffd5cfffff007f3ffffffffffffeabafeb75dffd007faa4bfcffd40fb7fffffffffffffffbbefe13dc
  | 4, 15 => 0xfffffdbf7ffbfaaebf84c7000bfe0156d00c00afc1200fffffef7df7ebffffffffadaaea491f00f8f54f83ffe35e3dcae79e7ca5f3dd7f7afffffffffffffeabafe135cbdcbb5be6db3ffff6ad6ef978e70b9e38f297cf31fdeb
  | 5, 0 => 0xfffffffffffffaaebf84d7128e2091e00f0954f01fde3a1c63d1871c35a0c3380853ff401fea92ff3ff503edff002ff8055b403002bf0480000000000000000000000001101212e6d91c88a2a00473ff401fea92ff3ff503edff
  | 5, 1 => 0xeabe9507703b3f53f0ffecc0000042082050000000014ffd007faa4bfcffd40fb7fd78e70b9e38f297cf31fdeb0000000000000551407b28c00000d0a80540000000150398bb12e6db3fccb2ad6e7b19d13b4649300cd354a461
  | 5, 2 => 0xfffe97fff4bffffff0fffffff6edffbb6fffffdabffff002bf0054b003002ae048005505a2e03f0302b03c000ceabe9747f03f3f53f0fffcdaa6a400000a8c00003fe03a0ae950570033a02b08484000b7a0156d00800afc1000
  | 5, 3 => 0x6a9a9000002a300000ff80c000000000000000001ec03eabe9747f03f3f53f0fffcce62ec4b9b6cff32cab5b9effd007faa4bfcffd40fb7ffff401fea92ff3ff50201fcfbbfb76ffdbfffdbfafffffffd5bfffffff3fffffedff
  | 5, 4 => 0xfffffffffffffaaebf84d70e62ec4b9b6cff32cab5b9e95656fffffd5cfffff007f0000000000000154501eca36a9a9000002a300000ff80c00bfe0156d00c00afc1200ffd007faa4bfcffd40fb7fdaa6a4daa92ffc00003ff5f
  | 5, 5 => 0xeabe9747f03f3f53f0fffcfff401fea92ff3ff503edff002ff8055b403002bf04803ff401fea92ff3ff503edff6a9a9000002a300000ff80c82bfe0156d08c00afe1200a1c6151870835a0c3080853fffff2556da8fffffffea3
  | 5, 6 => 0xeabe9747f03f3f53f0fffcd7dffebff7ff3d7fffdffef4a388267843ca553c07f7ace6bfe4bdffcff32eff5b9e0000000000000551407b28d78e7ab9e3df297cf3dfdeb00244801124000009500003ff6edffbb6ffeab8aa135c
  | 5, 7 => 0xdf5007faa4bdcffd407b7fc00000daa9257000000015ceabe9747f03f3f53f0fffcce62ec4b9b6cff32cab5b9ea1c63d1071431a0c3380843ff401fea92ff3ff503edff0000000000000551407b28d28e2091e00f0954f01fde3
  | 5, 8 => 0x2ff8055b403002bf0480000bfe0156d00c00afc1200fffffc955b6a3fffffffa8c0000000000000000000000eabe9747f03f3f53f0fffcf19d13b4649300cd3540060eabe9747f03f3f53f0fffcfaafb7d1fc9fcfd4fd7fff3
  | 5, 9 => 0xffffd7fffebffffffcffffdfeefc6bdbeeff7efbbffbffeb9c7e7ae3faff3ccff7edfeefc2152ca8f7efbbfea3bdcbb7feedb7ffff6ad6ffbeefed4bdf6efff6febffbfbde56ffffff7cfffffd27fbff413fea9bff3ff517edff
  | 5, 10 => 0xfff9c7ffaebfefffccff7fe0090101540003d4fc000a0fbbfb747f93f3fdbfafffcffff7bfffffffbffffffdfffebfd7e7fe3fbff3fcfffef7df7bffffff7bffffdfdffffffffffffffffffffffffd7ce78fbfbef7b7efb9fdff
  | 5, 11 => 0xfffffffffffffffffffffffffffffffffffffffff5bfefffffffffffffffffffffff7df7bbdf7df2bffffdfdeb942547e7fe158ff3fc007e328f21d1fc0f4bd4fc1fdf3a1c63c1051421a0c3380803eafe5d9ff0feff4fe3fffb
  | 5, 12 => 0xfffbf7ffefbfffffeeffffffffa5f5fc0fcffffc3fff3febfd7e7fe3fbff3fcfffeffafa5f9fd0feffcfc3fffb954127feed95cfff6a007f0f6afcfbfbedff7efbb5bfefffffef7df7ebffffffffad18c10b06083004c310a461
  | 5, 13 => 0xeab40747f03f0f53f0fb7cfaa401d0a80fc2800020150152163efef95cdfbee007f3ffffffffffffffffffffff81442d1871c14a0c3300053aa40100000a83d4503eca3fffffef7df7ebffffffffafaae21d1e80fcbd4f03fdf3
  | 5, 14 => 0xfffffffffffffffffffffffffffffffffffffffffffff9540049000000ffd4000283feffdfbffeffffeffbfffffff887ffa4bfefffc0ff7ff7df7bffffff7bffffc11fc7fbbf3efefbffcebaed6f7bffffffffffffffffffffff
  | 5, 15 => 0xfffe9495502a3ffff0ffa8feefed01564a8ff6febfea3de3dc7e7fe3daff3fc7f7efff6ed6f9b6effffdabffbfffd987feacbfefff48ff7ffffffffffffffffffffffffffffffffffffffffffffffe5595bbdf7d523ffffc01e8
  | 6, 0 => 0xfffffffffffffffffffffffffe7125428a8bfff33fca39125276ffd95cfdbfa007f200001d0a80543d450001f0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8718f461c70d6830ce0214
  | 6, 1 => 0xbdeffffffff7ffffffd6ffa55901fffd2573fffc001fcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe71ffebaffbfff33fdffdf7dec955b682fffff7f28ffffff2dd7deaffffffffab
  | 6, 2 => 0xfff147ffaebfcfffccfb7ffff401bca10fa3ff503edebfffffffffffffffffffffff08d0190640300c4340a461fffffffffffffffffffffff19401b4200300cd100a461fff56fffffffcfffff807f08608c421860d60208a0214
  | 6, 3 => 0xfffffffffffffeefbfd6f7a75b7bfffffd7bffffd59feffd007d2a03f0ffd40fb7cffffffffffffffbbeff5bdedf7deffffffdefffff7f7ffeefeddbff6fffb2eeb5bdefffffffffffffeefbfd6f7bffffffffffffffffffffff
  | 6, 4 => 0xfffffdbf7ffbfeefbfd6e7bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff19d1324449200cd354a42184644ed192440334d500181feefcb9f3cfaf7efbbffeb
  | 6, 5 => 0xffd00490002a0aac0080003ffe71bde38fabfff33fdebfffffc955b6a3eefbfd6a0bff449ffbb6ff3ffdabedfffffffef7df7ebffffffffafffffffdffdfefffffffffbfebfd7c7fa3f3ff3fcfffcfff6edffbb6fffbbcab5bde
  | 6, 6 => 0xfffffffffffffffffffffffff6ed25124a8fffdabfea3b9afb76ffdb7ffdbfad6ffbffd01fffd2ff3fffc3edffffffb7fffdbffffffaffffffffff65dedecffffffffb3fe9007e2a43f8ff140fb7effffffffffffffbbeff5bde
  | 6, 7 => 0x3fffffffffffffffffffffffffffdbf7ffbffffffffeffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 90 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 90 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 827 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 827 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 827 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 827 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 15
  | 6 => 52
  | 7 => 329
  | 8 => 178
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa7f74f97a6a1e459064fa3ae
  | 5, 0 => 0xe0383cbed2f2d461d19d6923cafa6c16b70c3c997f198f0476e223d57419bfa4560f716a314b28782ea12b5e24b34b5a16b9fbee14996ae409425a58
  | 6, 0 => 0xfac39b6bf4921782f10d2761ef0cb25ee207c163e1d374dddfe73059de998c3cd932fda8cf129b35cb02d202b2dd2751ab5d2721aa1513cea32dd63ca23c378a9f15446e9d8dc7e59bd84ffd98c0d3629394e275810af6347a23b8a279b3117879357db2755077ac73e32b3268e30b95626611495d78d8875d1250c05cb08e774faed02447bef45341b580b83f94efae3f6cfb603f188b823eafc8073d81cbda343ddf2231e810352b732c29265ef0f426011b511987dc6116f48f3c14356bdd10c158f0105960d60b33c18807a3a9d6
  | 7, 0 => 0x2eecde952dc2dfc42dc2b55f2db8c1c32d82a3da2d3c4e342d0125432bb7946e2ba14e5f287f38ec27b71d7427531fb926cf67d32616ccf425aa705424e08d7224d2d63e23981680237cdf7522e324e6228d49a221811b9d2170420620e552501dd37b561acd78dd18780cfb17c643f816a045db1677a17615cc623d15323cde14cb53df1495e0e613f7d32513a9910b1320f996130cb9c812344f2211ed677b1137c776101383e80f3ad1d20ccef9a70c7697f70bddc30e0b20270b098bc15f091783d607c4f17b079798d6074f5184060a6a3f05adbcb60508f76c04bc78390469870f03b2246a035deb4a02dd727602cd2a110285c8da00ddacaa002bd691
  | 7, 1 => 0x63e67dd563e0daa363a8c23d62ccf2c460fd27c85f607b675ec6fa7f5e542e935d8b50955d2738d75d2251fb5c19f3645bf87bce5b2b97465aa9b1995a8920a559b50b9859775ad4592b844c57b394f05756bf3654f0ea9853f4d42853877f1852fd198e51b27c0b508cb8124f794c924e003b964ddd2f934d51dbb64be2eb4c4af02cde48d2a5ec46f7d7e643c02be142c0e66d42281bed421dfd1941c9edef3fa462ac3f30f0a73e87bd2c3e06d4c33d8060213d79f0be3d459d153c5a87423b54e5a03ac8ab9f3a13611739b5888336fff84636e9b4de35b978e2341521d8330fd5ca32f7a626327e91ab32607e9c3181ca6130fdb59830cc821c30166e86
  | 7, 2 => 0x95c5ea9c953008fd95100f30950e478c93de905f901edd428eac1c1c8e9fe9448dc0fb368d6196138c5bedf68c3546d98befe1b18b4205528afb01f28a6c67b389e1cbbf89a81592882df26787fa661787df43fd85c57529846045eb84288f378422344c83b5fb2482bdd06b829bc4ac811979e68031dae58030abf1800163fe7f16c98d7f0181c57d8aee9c7d6d98b07c35fc257b6057077a7d515179f6d08479d4591d787d4dbb78273e62744b2fc672ba791d722f1a6070c409cc70584e37704437e36f6cd7e26e872d706da735336d9e99316cd6c8606bfb4b7e6b72a6146adda5f86a7398016889e073687d50a46770f19466dbb40164b2fce3640b0b21
  | 7, 3 => 0xc412c2bac1816788c11c134cc03691f8bfec9735bf6f9b69befef43fbe31eb63be1ecd1cbdde9a4abd0f724aba1b9cc9b7a8b42ab7599c14b73af671b6223002b5c738d6b5c72fceb44b4698b3e0c6e7b3a760c3b398956eb2ab3aa7b28eac9cb1e2c690b1bad7c1b01f7f16ae42d19aada54cd5ad74ef34ac013418abd70eb2a9430d46a890d603a86871caa84c7657a80442f3a7d3d57ba7776998a7732e94a750c4cfa70bae03a6a5973ba51f3d6ca49e2640a46037bda22fb625a11d15f3a11191f4a0d8e4b1a0b572eaa0517a1a9f9ed0dc9f697f699f3a78fd9ee8402f9edeaffc9e2165459d693aad9d2c109c9a3a2cdd98b8596997acbdb197033c9d
  | 7, 4 => 0xf65cc7a3f5fe56ccf5aa601df53ae9b1f487882ef29d48ebefc8a02fee232b98ec3446d8ebc13645eb693e5beb5b6847eb1bcae4eab87239ea43a18ae879b903e804970ae772088ce6d02b6de5fdd998e391f66be3132718e2989782e270f368e2409462e1693461e11b01c6e0943642df9f142bdf752a01df5e8ecfdebad3e1de4dcd44ddba3b5ddc944d12dc48edbadc3ecb7bdc2f9540dc1e7956db89aee9db640746db12c36ddb126aabdaeafa2fd9c403e7d7eff94dd7b78622d70629ebd66adc9dd5f04245d53a5323d4f9c91cd40fa247d2239776d1f036baceb9b6ddcead0bbdce428ef9ce295b06cdb5eb8acd6bcaf0ccf611f9c8b49109c8894caf
  | 7, 5 => 0xfffc5d93ffa51c9efe2600bafdb3b671fcef2995fb48ea22fa63eaaef822cd17f72cb833
  | 8, 0 => 0x56be7b5a55eec6f455ca6f1f53064a7250a5f51e4f8c4ec84b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740e84f8e40c7e7073f2081f13ef803273d4653de3cecc752378e462f375cae67373921053674907335758c3a353ad8eb343d60ba31cd2cc23152d1b92eada9342dbc729b298a64c928775138281f5435264ef7d724ebbc022337f35b1aea0a4d1a017ca41795e897166637bb15d5932113753dcd11f56dd81148f4dd113370610fccaf800f3fa5900ebc67fb0e0eabe20dd52f760c0d30c8089092cb0833f081074f616d060e4837053879fc04d926380373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xb2f317fab29d1a79b1c03c6db074c118aec60e88ad2b887fab2c30bbaa179779a390573ea31aba40a2801d8d9ea809f79d88b8ae9c2db8489b53d30196d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548e2c693f8dbb17a38cbc55858c564a1f8a5c0031878bfb7786ca8c498584a56f8552cf17847d64f584515c6283f51b8581c436db7df89e587d7af2fe7b9511f577e7dc9d769239d8767fbeac762e800a7583527674b531aa748f851c73f5bfea73ce2ab66ffad12e6fdeeb236fc605806dbc6b3769dfb634687be4eb6673a3f364fe0ced62c0d36d61ea5a3f610435b360e2837260b4fdac5d931383586cdc5d57071c38
  | 8, 2 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4d53b27f4062968f3b5d1abf3481209f11ca230f110d2ecf08bbb4af023cf4bee7ae469ed407379eb937f53ea6b2033ea52f08fe682d354e2a438f4e04b7191def13f23dd4e61d9d9ce1a0cd8a178c2d85ec19bd3803890d2cc32a8d20732cdd12c9509cf539ec1cd087d4bcbf8a2e1cad798a1c8200e9bc7b2b977c6961c3bc28895cfc2838668c23db30dbf932072bf203be4beaa9bedbd803bb0bb57e24fb8d96746b8c5c946b87c35b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x98350403005835080300d416080300
  | 5, 0 => 0x100d42000026040200001608020000200d4200003508020000200d420000100d4200003508420000200d420000160802000026040200003504020000200d420000210d42000035040200
  | 6, 0 => 0x84100000008010000000d410000000d41000000040100000008410000200d420000000d410000000d4100000008410000000d41000000084100000004010000000d41000000080100000008410000000d410000000d410000000d4100003504020000000401000000084100000004010000000d4100000004010000000d410000000841000035080200000008010000000d4100000004010000000d4100
  | 6, 1 => 0x8410000000d41000000084100000008010000000801000035040200000008410000000d410000000d410000000d410000000d410000000d41000000040100000008010000000d41000060084200000008410000000d4100000008010000000d4100
  | 7, 0 => 0x401000000000001000000000100000000000000000000000000000000000000010000080100000008010000000000000000040100000000000100000401000000000000000000000100000000000000000000000000000100000000000000000000000000000100000000010000000000000000000000000d4100000000000100000000010000000001000000000100000000000000000000
  | 7, 1 => 0x100000000000000000000000000000100000000010000000001000000000000000000010000000001000000000100000000000000000000000000000100000d410000000000010000000001000000000000000000010000000001000000000000000000000000000001000000000000000000000000000001000000000000000000010000000001000000000000000d41000000000001
  | 7, 2 => 0x8410000000d41000000080100000000000100000d4100000000000000000000000000000000000000000100000801000000000001000000000100000d410000000000000000000001000000000000000000000000000001000000000000000000000000000000000000000000000d4100000000000100000000000000000000000000000000000000010000084100000000000100000000010000000001
  | 7, 3 => 0x1000000000000000000010000000000000000000000000d410000000000010000000000000000000100000000000000000001000000000000000000010000000000000000000100000d41000000000000000000000100000801000000000001000000000100000000010000000000000000000100000d41000000000001000000000100000000010000040100000000000000000000000000000001
  | 7, 4 => 0x10000000001000000000100000000000000000001000000000100000000010000000001000000000000000000000000000001000000000100000000000000000000000000000000000d41000000040100000004010000000000010000000000000000000100000000000000000001000000000100000401000000000001000000000000000401000000000001000000000100000000000000000001
  | 7, 5 => 0x1000000000100000000010000000000000000000100000000000000000000000000000100000000000000000001000000000100000000010000000000000000000000000000000000000001000000000000000000000000000001000000000100000000010000000000000008010000000000000000000001000000000100000000010000000001000000000100000d41000000000000
  | 7, 6 => 0x10000000000000008410000000000010000000001000000000100000000000000000000000008010000000d41000000080100000000000000000000010000000001000000000100000801000000000000000000000100000000000000000001000000000100000000010000040100000000000000000801000000000000000000000000000000010000000000000000000100000000000000000000
  | 7, 7 => 0x10000000000000000000000000d410000000d41000000000000000000000100000801000000000000000000000100000d41000000000000000000000000000000010000000001000000000100000000010000000001000000000000000000010000000001000000000100000000010000000000000000000100000000010000000001000004010000000000010000000001
  | 7, 8 => 0x8010000000d4100000000000100000000010000000000000000000100000000000000000000000000000000000d41000000000000000000000000000000010000000001000000000100000000000000000001000000000000000000010000000000000000000000000000010000000001000000000000000401000000000001000000000000000000010000000001000000000000000000010000000000
  | 7, 9 => 0x10000000000000000000100000000010000040100000000000100000000010000000001000000000000000000000000000001000000000000000000010000000001000000000000000d41000000000000000000000100000000000000000001000000000100000d41000000000000000000000000000000010000000001000000000100000000000000000000000000000000000000010000000000
  | 7, 10 => 0x100000000000000000001000000000100000000000000000000000000000100000401000000000001
  | 8, 0 => 0x1000000000000000000010000000000000000000100000000000000000000000000000100000000000000000000000000000000000000010000000001000000000100000000010000000001000000000100000000000000000000000000000100000000010000000001000000000100000000000000000000000000000100000000000000000001000000000100000000000000000000
  | 8, 1 => 0x10000000000000000000100000000000000000000000000000100000000010000000000000000000100000000010000000001000000000000000000000000000001000000000000000000010000000000000000000100000000000000000001000000000100000000010000000000000000000100000000000000000000000000000000000000010000000000000000000100000000000000000000
  | 8, 2 => 0x100000000010000000000000000000100000000000000000001000000000100000000010000000000000000000000000000010000000000000000000100000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000001000000000100000000000000000000000000000000000000000000000001
  | 8, 3 => 0x1000000000000000000010000000000000000000000000000000000000001000000000100000000000000000001000000000100000000010000000001000000000000000000000000000000000000000100000000010000000000000000000000000000010000000000000000000100000000010000000000000000000000000000000000000001000000000000000000000000000000
  | 8, 4 => 0x100000000000000000000000000000000000000010000000000000000000000000000010000000001000000000100000000000000000001000000000000000000010000000001000000000000000000010000000001000000000000000000010000000000000000000100000000010000000000000000000000000000010000000001000000000100000000000000000001
  | 8, 5 => 0x100000000010000000001000000000100000000010000000001000000000100000000000000000000000000000000000000010000000001000000000000000000000000000000000000000100000000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_512 : ∀ i, 512 ≤ i → i < 515 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 512 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 515 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))))))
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
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2092 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 2080 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2092 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 (range_split z7_1536 z7_1552)))))) (range_split (range_split (range_split (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680))) (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808)))) (range_split (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936))) (range_split (range_split (range_split z7_1952 z7_1968) (range_split z7_1984 z7_2000)) (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 (range_split z7_2064 z7_2080))))))))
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
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1230 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 1216 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1230 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592)))))) (range_split (range_split (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 (range_split z8_720 z8_736)))) (range_split (range_split (range_split z8_752 z8_768) (range_split z8_784 (range_split z8_800 z8_816))) (range_split (range_split z8_832 z8_848) (range_split z8_864 (range_split z8_880 z8_896))))) (range_split (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 (range_split z8_960 z8_976))) (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056)))) (range_split (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136))) (range_split (range_split z8_1152 z8_1168) (range_split z8_1184 (range_split z8_1200 z8_1216)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 61 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 61 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281730632756641204245071329872576512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102197__k11_aux

theorem PEqualNP.Outside.V_meta_102197__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281730632756641204245071329872576512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281730632756641204245071329872576512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102197__k11_aux.upper, PEqualNP.Outside.V_meta_102197__k11_aux.lower⟩
