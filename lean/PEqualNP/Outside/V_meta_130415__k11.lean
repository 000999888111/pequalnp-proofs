import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130415__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x303fcfc0303fcfc0303fcfc0303fcfc0303fcfc0303fcfc0303fcfc0303fcfc
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xff33ccccff33ccccff33ccccff33ccccff33ccccff33ccccff33ccccff33cccc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0ff0ff0f0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xff03fcfcff03fcfcff03fcfcff03fcfcff03fcfcff03fcfcff03fcfcff03fcfc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x66ee66eecccccccc66ee66eecccccccc66ee66eecccccccc66ee66eecccccccc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x3333eeee3333cccc3333eeee3333cccc3333eeee3333cccc3333eeee3333cccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5afa5afaf0f0f0f05afa5afaf0f0f0f05afa5afaf0f0f0f05afa5afaf0f0f0f0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0ffafa0f0ff0f00f0ffafa0f0ff0f00f0ffafa0f0ff0f00f0ffafa0f0ff0f0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x56fe56fefcfcfcfc56fe56fefcfcfcfc56fe56fefcfcfcfc56fe56fefcfcfcfc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x303fefe0303fcfc0303fefe0303fcfc0303fefe0303fcfc0303fefe0303fcfc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x773366eeff33cccc773366eeff33cccc773366eeff33cccc773366eeff33cccc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5f0f5afaff0ff0f05f0f5afaff0ff0f05f0f5afaff0ff0f05f0f5afaff0ff0f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x570356feff03fcfc570356feff03fcfc570356feff03fcfc570356feff03fcfc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 16), (18, 2), (20, 4), (22, 6), (18, 16), (20, 16)]
def r1sG : List Nat := [0, 0, 0, 18, 20, 22, 18, 20]
def r2sG : List Nat := [2, 4, 16, 2, 4, 6, 16, 16]
def mpG : Nat := 0xff
def pool6G : List Nat := [24284114321922]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc8411cc5ab0034267a8740e3
  | 3, 0 => 0xee46287eab003426279ea7341ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x140014220022050005020003540002a002a000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13244882
  | 3, 0, 0 => 0x1a83089238d6a6ac3
  | 4, 0, 0 => 0xb53
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb0684f07f8f807
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3229cdc4c43b3b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (18, 2), (8, 10), (8, 24), (18, 16), (18, 26)]
def r1sG : List Nat := [0, 0, 18, 8, 8, 18, 18]
def r2sG : List Nat := [2, 16, 2, 10, 24, 16, 26]
def mpG : Nat := 0x7f
def pool6G : List Nat := [19868820832770]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdb5482f2889112a078668e3262ba2992
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x280029010101a000a0141400028000004040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x429a70d306883
  | 4, 0, 0 => 0x983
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
  | 0, 0 => 0x339b3190064
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x13b2b1ca84d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

def isoMv_28 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_28

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (8, 10), (9, 11), (9, 41), (43, 11), (32, 33), (32, 34), (43, 35), (40, 41), (40, 42), (43, 41), (43, 42)]
def r1sG : List Nat := [0, 1, 1, 8, 9, 9, 43, 32, 32, 43, 40, 40, 43, 43]
def r2sG : List Nat := [2, 3, 33, 10, 11, 41, 11, 33, 34, 35, 41, 42, 41, 42]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [47464405139970]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9556708cba969e084da171382f3e1637b28675f40fbd5b10a10be9e
  | 4, 0 => 0xbda03d2a9ce4e59484da17134d45e48743cfa2973869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000f0f00f0000000ff0000000000c0c00000c0ca0000000000f0000000f00a0a0000000030300000303
  | 0, 1 => 0x50500000505f0f00000000a0a00000a0ac0000000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4813247324134163541341332103
  | 4, 0, 0 => 0xa2904a489402413a24b4a2414a2494a4964a5494
  | 5, 0, 0 => 0xa2494
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x36fc187f903240c903e78c900dbf
  | 0, 1 => 0x3627fc0c9db240
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa56c387f082b5b5083c785a914a4
  | 0, 1 => 0xa427fa45bda858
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 3), (1, 17), (1, 33), (18, 2), (19, 3), (18, 16), (19, 17), (32, 33), (32, 34), (32, 48), (50, 34), (51, 35), (50, 48), (51, 49)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 18, 19, 18, 19, 32, 32, 32, 50, 51, 50, 51]
def r2sG : List Nat := [2, 16, 3, 17, 33, 2, 3, 16, 17, 33, 34, 48, 34, 35, 48, 49]
def mpG : Nat := 0xffff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd52d5e5475851b0f5d3717e03acf764a07fed838
  | 4, 0 => 0x9a4086d65d3717e04213af5929c5ac2a236823630dda68c0
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a50005000f000f0000f0000000fa000a00000000f000a000f0000f0000000f0000c000c000c000ca000a000a0000
  | 0, 1 => 0xf000f000000005000500050005f000f000f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21631453214332132103
  | 4, 0, 0 => 0xa214402143a1754a2174a219482174
  | 5, 0, 0 => 0xa2174
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa15c5fff0e1fa000f1e0f1e0f1e0a140
  | 0, 1 => 0xfe005ea3ffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa35c5def3675a210eb9ac98a3465a318
  | 0, 1 => 0xfe105ca3ff9a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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

def isoMv_45 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_iso isoMv_45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_53 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_45

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 32, 33), (0xff00ff00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_22

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (1, 3), (1, 17), (1, 33), (18, 2), (19, 3), (8, 10), (8, 24), (9, 11), (9, 25), (9, 41), (43, 11), (18, 16), (19, 17), (18, 26), (19, 27), (59, 27), (32, 33), (32, 34), (32, 48), (50, 34), (43, 35), (51, 35), (40, 41), (40, 42), (40, 56), (43, 41), (43, 42), (50, 48), (51, 49), (50, 58), (59, 57), (59, 58)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 18, 19, 8, 8, 9, 9, 9, 43, 18, 19, 18, 19, 59, 32, 32, 32, 50, 43, 51, 40, 40, 40, 43, 43, 50, 51, 50, 59, 59]
def r2sG : List Nat := [2, 16, 3, 17, 33, 2, 3, 10, 24, 11, 25, 41, 11, 16, 17, 26, 27, 27, 33, 34, 48, 34, 35, 35, 41, 42, 56, 41, 42, 48, 49, 58, 57, 58]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 43
  | 5 => 132
  | 6 => 84
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfae3274af81f5635f33306a1f2fd206cefe7712ae7af1c68e4b4b68ee3c25fd7cc2d1877c17c7fd6bc0ec0e4afd2a594a606a37da5793989a33a25589774e137912a8d31856b34017f7fcca57c8566cb6d1053936d0d75666a15edb96a130f8c65213cea5e6406d9535f194f5324d052527dc82c421b226d411245f437a93caf2fd81af92f51b90c28e4056523a4a5151a75a2c011c3412c112431820e29cba80c3328a20972e0e805d07c5a
  | 5, 0 => 0x5b69c416595957ab57d04e9257afc60d55d9ab8c53f2748b531963d2521572785060f62a500770e64f76ff444b58f34248b2881f4716126645d9bee64586913d447d415f4357512542429cd941e7ee2641773b2f3f750b8a3da166973d8a7e9e3cd9898b3ca3a35639fa8337351491bd3175edd830e8f244307a4ab930720a492fd81af92e5b39782e16bf722c70107e2aed41f629a62c002870285c278b0a2527882bf825f5373e21805a241d68a1e71d65c3ba1c4e9ffc1a3d918f18debd6b15f4ba8b14dac1cf14bb15f8134e4f68120929a211b6bb071075862f0ebc552d0eae89f60b027a3b0a4992170a46b3ea07f5e530074528b906ada57b021abb52
  | 5, 1 => 0xeafbf0ddeaf2ea2ae8018b03e62962ede52fecd3e1d2b6a8e134e740e11b6421ca2631ebc9a800dac8812b9ec62be9b5c5fa9a44c4b47172c17c7fd6bf6e98c3bd00a975bbf1ed24b8f7874ab7cdf636b3bc70a3b3b99276b3751870af68e3cbaec7bfd4ae35db78ac6e7df1aadbe76ea82ad849a64fd49aa6022c49a4bdafdca07c214e9f3fd01a9e459e589d059c399c244b169bc893b39b06fcaf98e98d9698076abc97151405941aae2b91715b767e10dfb97d380b587c8566cb7bf09fc57a08f8dc797e9de378035b8a770e9302767fa43a75c12402728a884f6f74787c6b87bbeb6aec5049641c25aa61b0db4e5e2bdca25d44e8945c745daa5c6507fc
  | 5, 2 => 0xfa68c694f3af9f79f2af781bf062cb04
  | 6, 0 => 0x9d1f6fec9b543f31997c171b92590b098be91fc38b8e71108747e9817ebb14a7797e9de3734caeea72c14cf17216ab466c4a3b786b7ed9ce670c46a45fc1321f5e6198e25cf4d2525bafac8c5b7d8c775a1c09195862d81754a8fd2553adca9f519c681a518fca97476d625944c40fa443b7493841a37f503d5622633c55fb053a094dee385ec8e5372e3fdf34996d143483af6e33c71f2e31a80ded316393e72c72e1272b7939922adb6a2a2a6147301f67255c1f65d2121eda70191c2b91e015ba0beb15038f7c13ccb4d5134e83c41227ae88120929a20fd568ce0e5af45c0cfab20b0b2302c00a21e8d20931029206a72c5f029e0a3401ce54f001747920
  | 6, 1 => 0xf61500dbf3af9f79efa8af33ee6432c6e9763762e7ec2142e1adeda6ddc13115cb1cad39c9476eb9c62be9b5c55bddd0c20f095bc1a9de74c0b515ecbf67a6eca7d25f8ca61ae094a20afa29a15648f7
  | 7, 0 => 0xebb17d13e4fac21bc55bddd0b5f0be62a967b5099cc8eb909113e5437407ca1a6ecbae435bafac8c3d562263104786800f0260ba0d6ebd470bb58c45
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000cf000f030f000f03f0f00000f0f000000f000a000f000af030f030f030f03c0c0c0c0c0c0c0ca0a0a0a000000000000f0f00000f0f
  | 0, 1 => 0xf000f000f000f00e000e000c000c00f000f000f030f0300f000a000f0000e000e000e000e0000f000f000c000c50505050f0f0f0f303030303030303
  | 0, 2 => 0xf000c000f000c0000f000f000f000ff000f050f000f05c000c000c000c0000f000c000f000c00e000e000c000cf000f000f000c00a0e0a0e00000000
  | 0, 3 => 0xf000e000f000c00f0f0c0c0f0f0c0cc0c0c000c0c0c00f000a000f000a00f000f050f000f0ff010f010f030f03a0e0a0e000c000ca020a0200000000
  | 0, 4 => 0xc0c08080c0c0808f0f0f0f03030303000000000000f0ff0f0f0f00000000f0f0f0f00000505a0a0a0a0a0a0a0af0a0f0a0f0a0f0af000a000f000000
  | 0, 5 => 0xf030f0300000000f0f0a0a0f0f0000505050505050505e0e0e0e0c0c0c0ca0a0a0a0b0b0b0bf0f0a0a0f0f0a0af0f0f0f0f0f0000e0e0e0e0e0e0e0e
  | 0, 6 => 0xf0a0f0a0f000f00f0f0f0a0f0f0f000050005000f000ff0f0f0a0f0f0f0af0f0f0f0c0c0c0cf000f000c000c0000000000f0f0f0ff0f0e0e0f0f0e0e
  | 0, 7 => 0xf0f0f000f0f0f00a0e0a0e0a0e0a0eb0b0b0b03030303f0f0f0f00050005f0c0f0c0f0c0f0c000030300000303c080c080c000c00005000500050005
  | 0, 8 => 0xf0f03030f0f0303003000300030003c0c08080c0c0000a020a020a020a02000050500000f0ff0f0f0f0f000f00f0e0f0e0f0c0f0c101010101010101
  | 0, 9 => 0xf0f0f0f0f0f0c0c000000003030303101010103030303000000f0000000fc080c080c080c08f0e0f0e0f0e0f0ef0f0f0c0f0f0f0cf0f0e0e0f0f0c0c
  | 0, 10 => 0xc0c0c0c0c0c0000f0f0f0f0f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa080924060440040a4410140a0880741e2440040a0c10141c0808040a3410140a0808c4160808040a0808a40a0848740a0440740a1810140a08084406080804
  | 4, 0, 1 => 0xa6810140a3808840a08c8740a0c1184040438040a2c08840a3cc0840a0c10940a0c08840a5c10940424b0040a5c08840220b0040a5410140a5048840a080934
  | 4, 0, 2 => 0xa8008840a7c10143c3ce8140a7008840a0cc08404504804280440040a2441640a0c48840a0808740a6c1014
  | 5, 0, 0 => 0xa3d60110a9028f04ad550538080aa90a3c08850014781108002822825028f500442800a5008840a3c12702a9828f0405429704880a824404b0050a3c1014aa90283040551851e091285423c0885
  | 5, 0, 1 => 0x1418202890a221001570504500a851e080b55681478202acc7820201598564080aa40a5c12d5480969600a141a210c558051e080a800a5c10140008096008141af4421570540080aa40a516885
  | 5, 0, 2 => 0x145820281478212215d8f040402851e080ba5045110062a147827205428f0405c2854420b315487879d44a9029c4421520506096a851e08e8156e3c10100ad828f0405550504500aa40ac91085
  | 5, 0, 3 => 0x481412214a0028e0405120544203aa60a3c0885481430244a9028302215205048822bf0adc1015661411402a902827c1d5203048802855808096552141012ca147bd022142a80404b2bc0a3c1225
  | 5, 0, 4 => 0x7e1478212a902830489610f040402bf0a3c08850b0478202a14101105952051a0912a40450080548140882ca141220ec5520b048802800a3c48840a0c10110a1560e04054f0504500a851e080c05
  | 5, 0, 5 => 0xa3c14502a3d602020142831e080aa40a091135480d10800afd70f04055205060a22a40a0808750008a0100800282125900050220b20f442003155c1478110a9028f88214005060442051e080c35
  | 5, 0, 6 => 0x921478202a15d8f042542bb1e04429e0a5c10154814ba210a911082c0157050404b29e0a3c10954814a8244a002a004050f051e0442c80a3c10150adc78110a0029c040523851e080a851e080c65
  | 5, 0, 7 => 0x3c1090081418f0221400f022002240a5008850a3c1019aa782820259428f040662a4048838057e7878202a3c1011001428f052c0aa40a0d10850ab011402a1650f0405400504043a241e044005
  | 5, 0, 8 => 0xa3c13d02a14782022163851e04428504500885
  | 6, 0, 0 => 0xaec78244c580000a3c109448fcf0f0489920f048840064814782968980000a3c0884481478245399205943c12265290282288980240a091075481540228898f051e091316492428f04899205763d108648fc28f0405921e0a5c1226
  | 6, 0, 1 => 0x48141144421a1240a3d1086487828f04059205063d108648fc28f04b5802a0a3c101500907a21001402e0a3c1015a09028f0489921e0a09116648147824531803f0a3c10159e9028f048999a40a0911660090282025940240a3d6885
  | 6, 0, 2 => 0x48a829c048994a40a3d1086009028f442140056e3c101548147a8442180240a5110854c9028f048980330a3c10154814782449580240a09696500002820259000f048803154815d8f040592051e0a8a264814782442192470a3d1086
  | 6, 0, 3 => 0xa3c12210c580001e0808040090282280554a40a09116648ec782440192051e0913a6481478244e192051e08ea260090283048959a41e0910060090782020159a40ac812260015d8f040540050451131500901222c01401e0a3c1015
  | 6, 0, 4 => 0x9028f02215205063c12260090114440140240a8841654814782022180051eb010150090283442140000a3c10140000282280521241e09100648fc28f442192050488416648141824421921e0a08a226010828f040553240a3d1086
  | 6, 0, 5 => 0x487828f442180051e080885491c28f048992051e091466
  | 7, 0, 0 => 0x21240a3c12260090782440140000a3c10144815d8f0489921e0a3c1226009028f040540240a09116548fc28f048980051e091315009028f442152051e091086529028f048980240a3c122548147a8048980240a08a225
  | 8, 0, 0 => 0x240a3c1225
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3828781831f5e1f9ff828f8180e0a1e07cc7d787e7ff8e3f060d630840001f5c1f9f
  | 0, 1 => 0xc7d087e0318421000c7d087e7ce0a1e060c61087800e0bde06029cf7bffc071c0f9f
  | 0, 2 => 0xc61084000e0bde07fc7d787e0f18421000382878180e0a1e060c7d084003f8e21000
  | 0, 3 => 0xc61084003f8e3f060fe38fc18318421e00c7d787e7f1f5e1f9ffe38fc18318421000
  | 0, 4 => 0xfe38fc183fffe1f9f000003e7ffffe1000ffff8460f58c35e5cd7f0d7f7318421000
  | 0, 5 => 0xc7d784003f8e3f06029cf2868ff8e3f060d630d7f7ff8e3fe7cfffffc183f8e3fe7c
  | 0, 6 => 0xd7f087e03ffe3ffe0280f781ffffe3fffcfffffc1831f42100000007bffff8e3fe7c
  | 0, 7 => 0xfff8fff83f8e3fe7cd7f787e7ffffeb023fff8fff80071c0f9fd63084000a03ca023
  | 0, 8 => 0xf9effbffc001c001ffe38fc18318421e1c01c703e7ffffe1f80fff8fff80071c0183
  | 0, 9 => 0xfffffc18000000f9f01c703e7c001c001fd630d4103ffe3fffcfff8fff83f8e3f060
  | 0, 10 => 0xfe38fc183ffffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a001979f079f90f904f942860d4605effc5ffe6a92eb92e55271020401bec1af5
  | 0, 1 => 0xe7c0e7e039b039a80e7c0ffe2860d4601ae6c0e7a0060fc0075ad8efdfbd6d146d1a
  | 0, 2 => 0xe580e5e0060fc607fe7cae7e8692039280183e181bc40ec0075e7c0e7e0149ec0810
  | 0, 3 => 0xe7c0e7e03f6fbf7efa480e4a038d039f00e7cae7f97bf13ff8a527b021d549040810
  | 0, 4 => 0xa030e4913fffc6d1a000004b97fffc0810ffff022c549c75e5cf7f1f7f738d038d00
  | 0, 5 => 0xffc502043edd7ed1aad8e2868fdbef9af55271dfd7bedd7ff5efffffb46bdbefdefd
  | 0, 6 => 0xf7f1e7e43ffd7ff9a080e181bfffd7ffdeffffe6bd79f039a800000fdfbfffffffff
  | 0, 7 => 0xffc4ffe2949ef5e7d5b751b46bfffc2833e7fae7f9409040810a4b0e4a0020382023
  | 0, 8 => 0xfb45fb4686014601aa030e000149075e18048a04b97ffff9f90f7fbe7fd424102102
  | 0, 9 => 0xffffffffc0000650a09041942800ec0075a4b0e4b13dfefdffdfffefffbfffffffff
  | 0, 10 => 0xa4bae0003ffffff9a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 82 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 82 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 82 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 82 then wireAt i else 0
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
  | 4 => 71
  | 5 => 246
  | 6 => 195
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdecce239de21dfa2da2b4d98d9643b34d6fea2d8c6521fb5c55bddd0c4b030c9c20f095bbfca6590b952540cb2a9710ab1bd9495b17f3772ada30447ad8a2e71a9010957a1fd67099b543f31982580cd9424f30b941aae2b87cda1b387b8d423842e3cd97f53c1b87cc1e9977c4835fb790bb15476f8d03c76114b7a70ae89846a381727666d3e06653239cd61b0db4e603145285f89a6965ec294325eabd1235d4f528d584a45ce57d12fed56d4c96a54d6ca134da124cb476d6259425071f7406a007d38bde82f36d9a6502e9ee0082c5f3b972b27bf702a256ddf282d599628052deb19b90183189adb4415038f7c120929a211d2cc130ebc552d08297e41
  | 4, 1 => 0xfddd8d24f8998dc3f5f78646f3610348e8018b03e0ed0198e0379fb8
  | 5, 0 => 0x2963ffa82892b2962873652327c8628c271472bb2673aaae253c66e6241c7eb22404693c22648e991f8d2e931e03d84a1ca35ed71c2b91e018ef206518062d4e16982a7f1648b54215b0bf97159d9ed015038f7c14bd57f91429459f13c68a39136fec091367bf11136022b0124be67f11bc8f0b117f3d1a115285e30f4fb97b0f4b4d190f350b180f0260ba0ee730cc0ec24c770db4d2390d8c48d30d5704520c7ece950bb58c450b2302c00b19ae590b0bd0fe0a3568b709bf808f0970e87a088bbeec08297e41075bf54807191dcc0674ee1b0658de2f05829764053ff4f80515212c03cba63e02f8d6f602ad39250288318a0285a36400d10d680059a891
  | 5, 1 => 0x6c3a7a6568fd670368c9d51967ab089666924ac665a36be363508bcf60cfb0565fc1321f5ec3feec5d81df495bfd054d5bafac8c5b7d8c775b794efd5a49cab558a6c8c55862d8175830b802581f9d1357b28bd857588aaf52aa374d52755a5c51d0012b4af8689a493f84eb48b5eb4448b114b5476d625946d2c5db46c5bcb4465d9ffe4658f58a45107b9544d37b103ae40fc939ce784a391de90e37cc195f368b4e9335b99380357d16a135136f9d346f9c6333e05156338667e633659c6231c69b2831a80ded316393e730c6c19f308abf86307c8cba2fac100c2f91c9742dec53182d6c833b2bfdd2bb2bfabf222a6147302a4c79a02a3a5d1529de22a2
  | 5, 2 => 0xb2ed1b84b1fb87beb199f876b1591820b0c9d09dae877c75ac72cbb9ab3d958cab253e23a6f5d577a4af5f78a121b673a07b4c549f22a62e9ebe25b49e7d4cfd9cc8eb909bf6837d9b543f3197d1830796b6d93995f4a8c5943fb5c692a9a7fc92a7d4509113e5438fab0a828d16bbcd8c5e360d8bd625468bd347198b8b5cb38ade30108756f12c870b504f84efde3784e5d0f28476d14f8469bcaa81c0bb6f810b459380243e667ea3bda27d29d88c7d1434e77bf7f3027bf4df697a7f939b7a19cf0d79650177784562f27605be81734a2d2b71d3dc80718d9b2870771b676f6bdedf6eecf4856ecbae436e8221c56e5a87dc6e40c6b36e3796fb6c4a3b78
  | 5, 3 => 0xfb64177ff904fa61f7498731f5c4748bf39f1fb1f1001aeeee5bc001e9763762e923c8c7e778ff23e7330584e6b85090e59c5a71e4fac21be4ab8088e36b7c1be2f4e7abe2a1f497e1cc03b7df968c01ddc13115dd8f1100dd78220ddcb10fa9dc585654db800dc4dadc53c4d9271e06d8934095d8188ba1d6207758d45dfa3ed3c0077ed34f5867d174249dd15f570dd01ddb6ac95f21bec9476eb9c7c6db0ac55bddd0c268fe9dc20f095bc1354cd4bfb7ce64be578580be3ae6fabd2b66e5b9cdf561b9137e51b724f426b5dae5b8b4585468b4220e3c
  | 6, 0 => 0x3dffed743dee5dfb3de9876c3d45a29b3aa69dd83a9ef4f83983e33f396d0f6e38c9eb16380242eb37bc70d8378eeb7935136f9d34c5507732ea9a37307c8cba2f4aa7302f4793972d6c833b2d2ec19c2c4877812b1ad85f2b11d46e29dfe9032767a1b4252690ae249d61082397bb57230c595e20a80f5e1fc6fa421c69f4651c311d641c2d5a561bc5544f1afd6b9b1a7060ed19e4fef419c45e5415862d3b104786801036f8d60fb6f6d10f0260ba0e6d31dd0e310d2b0d6ebd470c807d5d0bbb60490bb58c450b342cee0a625f7c0911589f090c821008d0a1a707e99a7a07e169e406b7b4f006b4a1570620e99a04d990fb0387678202ba013b01e47fac
  | 6, 1 => 0x797807e9795292f678f12a1a7713062575a455a57407ca1a73f2fc8a730a829272b8b354718d9b2870baf5a56ecbae436dc3019c6daaec266d61b685696d0a1367181842670f24d1641c84cb638b81de61acb038603ead695fa23d215f9e7a135f99a3845f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5e63dae35dd032dd5d0e41fb5bf39d3a5af908cd58f63c6558f1d00353de039153660379523241d651d0012b50fd74fb501b71054faa48a44c2eb4744c2c264e4bbcd9454b7aca9c4a002b7b495a244b48faa8e848d48d6a46fc9e734638bc0343cbfcf34370c8e142ebe78e42ab7d4b408ebacf3f6af7753f6479383e7591563e70bac73e30e43e
  | 6, 2 => 0xeff65784ebb17d13eac8395de8c92918e864a89ee7330584e7066a39e6b85090e4fac21be17805f1e021f484df9b2bafdc502ae6dc4e573ad6572792d57ca830d579ca03d0fd7416d0c36bd4d0b1d339cdeaa29bc6d05b76c5700b44c3c051f7bea01344be255e50bcf0b015bb341e12b7e7499db7de19e5b71e5a6cb5f0be62b5dae5b8b2a3e9eda967b509a5a38837a3ff4a9ca30732c0a1590ec2a0b47c799cc8eb909c1bdd46968af44e961dd61195f4a8c5949eeb8493cd76c59374a8b292cc13e39113e543907948c59027d43d8fab0a828e23c4498d47f3788cda7d4089a9dbc08902944a865d074b81729c498114018c7f60166a7cb1d5ec7a230fa4
  | 6, 3 => 0xff8168a2fba20aa8f6194ea3
  | 7, 0 => 0xff8168a2df9b2bafbb341e129374a8b289a9dbc07a230fa478f12a1a77130625638b81de4638bc0343cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x49804020000000800060808000e1020000c204003004080006081000c0101001082008430080800050800000410024180403083008041060100944c020200080200c50308098005100800061006001440491300804000108000000000429804048430080424601013240c20248980404123008058003100b0006202
  | 1 => 0x468810004d1020298040285300804000000080048101289804020c01880400070808008410100010202000084040003080a100c2010001420200028408126010100002102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2ce14928d3032c81410032ca2481c41850400840c2041000
  | 4, 1 => 0x58b18f1520032c00153472c33c82c05001d348241115000f
  | 4, 2 => 0x172574c100b
  | 5, 0 => 0x68879a5553da3de79854c61b39a61d2dc1552096da008658
  | 5, 1 => 0x68c7a26886d96882080c920d3c860d22154821822031f600
  | 5, 2 => 0x20a9c23e62496983c83c08013e561c21a61e25a90f6988e2
  | 5, 3 => 0x25a34825532861968095a95d3db69868854179a25555a017
  | 5, 4 => 0x25a61c25924920530016a24800f7a869b6103e6a4c30665a
  | 5, 5 => 0x65a68c96268822215a94165b74c61a21869819e2153c72eb
  | 5, 6 => 0x60825a2080d86882187ac2c92106156826c804b30b31a25a
  | 5, 7 => 0x8ef89a36e6893c96980ad6866016d96da
  | 6, 0 => 0x54822920888cb4879e22620831e21e24921995d20865e888
  | 6, 1 => 0x208223b6056621e22020821a7486a094822579e2306487ad
  | 6, 2 => 0xb48b5e788b5e7ad8886c8208b6d7487887883ed21ea4c308
  | 6, 3 => 0x22db5ea1eb5e21878879e75521eb488cf54822d72322d788
  | 6, 4 => 0x69eb5b20878822dc4861e20821e6cf21e6482083c972d21e
  | 6, 5 => 0x79e7a579a698b5e26db6825e89e22d21b79b65d7ada1e21e
  | 6, 6 => 0x1e79e
  | 7, 0 => 0x1eb6d2087ad78821e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 132 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 132 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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

def isoMv_61 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 9 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 16), (1, 3), (1, 5), (1, 17), (1, 33), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (23, 7), (8, 10), (8, 12), (8, 24), (9, 11), (9, 13), (9, 25), (9, 41), (43, 11), (45, 13), (47, 15), (18, 16), (20, 16), (19, 17), (21, 17), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31), (59, 27), (61, 29), (63, 31), (32, 33), (32, 34), (32, 36), (32, 48), (50, 34), (43, 35), (51, 35), (52, 36), (45, 37), (53, 37), (54, 38), (47, 39), (55, 39), (40, 41), (40, 42), (40, 44), (40, 56), (43, 41), (45, 41), (43, 42), (45, 44), (47, 46), (50, 48), (52, 48), (51, 49), (53, 49), (50, 58), (52, 60), (54, 62), (59, 57), (61, 57), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 0, 0, 1, 1, 1, 1, 18, 19, 20, 21, 22, 23, 8, 8, 8, 9, 9, 9, 9, 43, 45, 47, 18, 20, 19, 21, 18, 19, 20, 21, 22, 23, 59, 61, 63, 32, 32, 32, 32, 50, 43, 51, 52, 45, 53, 54, 47, 55, 40, 40, 40, 40, 43, 45, 43, 45, 47, 50, 52, 51, 53, 50, 52, 54, 59, 61, 59, 61, 63]
def r2sG : List Nat := [2, 4, 16, 3, 5, 17, 33, 2, 3, 4, 5, 6, 7, 10, 12, 24, 11, 13, 25, 41, 11, 13, 15, 16, 16, 17, 17, 26, 27, 28, 29, 30, 31, 27, 29, 31, 33, 34, 36, 48, 34, 35, 35, 36, 37, 37, 38, 39, 39, 41, 42, 44, 56, 41, 41, 42, 44, 46, 48, 48, 49, 49, 58, 60, 62, 57, 57, 58, 60, 62]
def mpG : Nat := 0x3fffffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 13
  | 4 => 367
  | 5 => 1363
  | 6 => 1232
  | 7 => 425
  | 8 => 105
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeb0c4100e054144ba3765cdfa2e29868975a3e24856d338883f2d5066c66d81b6207b7115e0a14385b0c2ecd431f8d3006230488
  | 4, 0 => 0x2fa9eb042f91199e2ee6486a2e83552e2e3de5182e0100872d6f8dd22bf9b58a2b65f1132acf3c4529428380293271862857899d2748bfd325d2a6512546bf4a25443d6c254398172503b3fc246edd202440e1221fcf07a11fc86abf1f1714801ec6afc21d42507d1cff13611c48ce9d1b79c4671b1227221adfa17b19d2436a18baa79117c5bd0517041bbc16b55306165c9d50164da82e15b0f661150074fe13a65f3112a461d80dd94e8a0d56e5f50d3f533a0ce14e630c8726a90b6294170a19752f08f0bf18083f070f07e8d21a0790018107200c9906fba90805cd77ee04353a9603ffe1e103e6e96803a89540031c2f6a02fe524501849dd90142b157
  | 4, 1 => 0x536510705355114b530819a951ff02c651bb5b8e5195479c50c442c550af708e4fdacc6f4ef689274eebb0164ee6a9ec4ddd59a24d16f57f4c5602274aa513d64a91b6fe4a343d624a23e09849e2b17049c6fd0049124ee548fa4d1a4869c6ab47c9b47646ee4b984524bbb0451cbe7b44f0816743b3bbf142d939ce42851681426bbdfe41e8b67a410394a54068f1f93e047ed73d9ad6423d7aa6433cebed1a3bad15e13b65fd913b25fe933b03b0c53afaabcc3a5b52153a494653381dfb6c37399e0635cf098635aa688634db011b3463ae68345e0013345c5dd23402bc1f33ef66ab3322c59532505ff4323c265131ad3176308cc3843011429a30106202
  | 4, 2 => 0x7c5be8497b85ceb17af23628797690c0790f7e2c7874bab977ce504a76d4c5e676b9977b764a3625757161ed74dd9d7674cb0fc874b1be38726dc31e712d837b70b26cc66ffcb8176f83ba596f232f746ec21a0f6e3121956bf18ce06bae81926aebaeb86ab264a769e95e99692b4e9a68d76cf668456a2f671739156549a30864fddf7364ce3aef648dc6a263ed1e1363d5fafc637222d562ce2d5161cff2fc606ea9db5f4b0c855f1eea745c2e36485b1ca94859900f1c5972e58958eb404a58394a9757ccb0c957150ca456fb0ad956ca3f3656b079b05633f53555edaf90556009db553fa8525539c70e549bd8d95474eb545473b00c54083d485398d500
  | 4, 3 => 0xac0d24ceab7dfe89aaf62646aa5c100caa141f1fa8cfb408a828322ea7e18adea5fa2020a52266c2a449b81fa29d2841a25ed419a1e68234a1d26e439ec4676a9e7cbf5a9e35ae419d750ccc9a7323c6985dbd0297ea158d973334be96b0cbf59680ccfa960a7ea795c167ec95a7c13a9576ba3094ff56e094c50227946c86bc946681a192e8ada69256e16e918f779790f3ac2b9090bfde903009918fa7b3f08f4ac1ae8e984a728c81dd9e8c12426a8bcf89468ab920dd8a7c32ad89dc4420892afb4988b3c55a87cf9b2086e8f98e868dfe93863a5d15858aa2498428842682dbc53282cd0c348112819781122be67fe8e4c37e48d4887cc3858e7cc2583e
  | 4, 4 => 0xd9dcb4f4d97e1262d8d677fad81e0996d6d43a45d6905a06d68915cad630d3e6d614d0efd5d4f78fd485485fd431b3add319ed41d2e83613d2b835dad280fee2d2367e0ad146793ed14462e9d0cd7b80d09568e3d063704fcec6a0dbcd78c242cd399407cc4786efcc356fdfca750fc1ca1d6971c6d06141c69e2b89c647a09ac51fbc23c4f3a21ec3fcfe23c3f9d6f0c3bf991ec3b9f2d5c319b423c1f7b42ec1cfa084bfba4bc2be4adeadbd7cee9bbd77f76fbc5d8687bbf88f56babca6b0bab5e66dba350171b8bce224b6f09a2db533e1f7b531c1d2b503e707b40b154bb33a3bbeb3144ec8b3051cb5b2b74f1bb24f1959b21d738bb144bc64af271ac9
  | 4, 5 => 0xff24e8b4fc74bf9afc357a1dfc30989bfb49a008faf04bf0f9b461fdf99a4ae9f746e228f66ed363f62acedef5cb4b7df5b149b2f30d9410f21f9dbbf1da8105f04b8675ed9ce8c5ec4ad946ebd1079debcd3458eb260547ea339c63e9d792b0e947f5d7e898f049e7fd8ebce7929511e6b6f4afe6974377e67ff34fe57b9c66e4e07bd7e4258659e299229de269facae09ef553e04cf35edfdb0c63df9b3d32dec511c1ddde0254dd88ace4dd26c307db61b5d7daa2c026da30b50e
  | 5, 0 => 0x85958ad083f070f07f9e77707f2a3c307c9b72d07aec70e07ab429807a79bfd0790018107894483077b2e1c0776cfad0714bac306fc47ac066c27e90668af8f062d9f8005ebeb7b0587083b0552a3dc053dd19b0528372704fa7686049b692f048f03c20465d6eb044537b203e6e96803e6a6650376386f034a55e60333818903314aec03276def031c2f6a02f7a4bb02b5e5fd0277411102595fd60251541b024d363e02422208023fccac0231f86402312ce7022b1b0e0216b29f01f4546e01ac0835018c1eac01255e0c00d92a2c00d900e700a54aa5008c7cdb00850e9f0083fb05005f21a9005de7ce00571a61004fef96001adc8000191f590014dd16
  | 5, 1 => 0x1134b98111299058111cd6d911068c4f109440a310939941105ebabf105c2fb31035ff330fc50e4c0fc3167b0f9947a50f89279f0f7d36a60f5553390f4eadf70f04746b0ee9722f0eb6032d0e907b450e8ef9780e8ed01a0e5bdac30e56bdbe0e2742610e1ca58d0e1890930e145d2d0e0fd2800dea08140dc8164c0d784bc30d42d3bf0d0b0c070ce4874c0ccc3a900cb4fcc20c9211fb0c8f25540c5d4c130c5657230bb181580b9a8bda0b8f18760b84ca160b7807f30b72f8c30b24ce0d0ae02d430ac96b7a0ab268510a7286c10a61dd960a19752f0a04ae3709f2ebc009e7749f0989e60a097d4e9309537bf908f0bf1808e508ff086548de085a9ef5
  | 5, 2 => 0x1ac74d6d1a994f921a957a8e1a9270551a6e9c921a563e361a13494a19ff764119f9c60719f9ab3c19a276b5198e6545197f5c92194899af192a476e191fd7d4191c549f18dc86de18dc3a5218b2dd2617e412ff17d6120317b95615178b0771177337c81770997616e5efd316b8740416b6e2aa1664f8f51650b38116445f79163e8993160d669415fba46415c9b0a615c1d92215aec70215aaed1d158368b21554d6721528b4f51494f07e1430a7711420fee0141d2bf31418094a13dc4bf6138d3a69138a0df9138444d31368ffda1354f3cb12f6f82812f4d71712f2a20412504b67121e7b53120ca26411f637c511e3c5cf11d35cad1163206b113fae38
  | 5, 3 => 0x237148fc23620d36235ec24d23476141233ba1e5231d3e3d230b4be622cef74622ce4547226d1698223b83e622253b6621be0435219e1853215c6aed213f8b312114944220fa236220e7f09e20e5eab320d6715620c94b0a20becc5620679834205d4157204ff0d02033e6ff201a4a23200e9de320030d761fe8a8ce1fcbc3e61fc6ef7f1f8f2ac51f4e55221f2389201f14cb0d1edeb2691ecae4751e914c1f1e77d0381e76d99f1e03a62e1df00c951ddc66b71dc2bc581da747ae1d8c0eaa1d763e201d7472461d6597b21d42507d1cd1cfd71ca8471b1c8cbc331c712d631c2467691c024c391bfd453e1bc243231b7275321b2933441b0c55121afc086a
  | 5, 4 => 0x2cbd4f322c7a65282bf3f6732be6a0b12bc646c12ba9f75d2b8a9c3f2b3e244e2afe1f762abee8ad2a89bb0d2a6adcae2a5805d42a04ab0a29e1c94729dfc57929c59a1529bbc2e729b479df2936a9f12923322b2919ba4728ac88b828a85f42285af82d282e1e03281a226828137d4d27f9f4672772c5e7276d26b627662ff0275b0ee927145b2226dd023626c5343f26a601cf2693e321268055bb26759099266de0e52666cb062662e45225ec6a8325e5dcce25b488942585e6472546bf4a2503b3fc24f221d024e8f4f924e160b024995503242a21332422ee4d2422435823f8296323e1e94123c24db223bb972d23b102b423a672c9239f00ec238f29d6
  | 5, 5 => 0x36ac81f036787dcd3666062f365d55be35e56a2335db199a35cf098635bf6d973584b848357c845a354d81fe351efc4434f58a4234f0f3d134e18fc434db011b34bfe9923422c126341d812a33fc1a39338efcaf33803f3133779a653350da6a3317ffdc32e3d5ee32b7e27032ae7bd2328211d43276c3e5325792a3323d4f11323aab11320f8d0731fd4ab131eee34831ee404131df2a0a31a7001d31674ff0312382b431201c1230b214c230b0f9a4303315aa301062022fedb21f2fdbfaa62fd70ba32fa9d3d32f89f8b12f72a8892f5851ff2ef5cdbf2e8108f62e7d78cb2e0217142d9148162d1364472d094c7a2cf103142cef73dd2ccd653d2cc5b237
  | 5, 6 => 0x41b7e3fc416db8b84169408841643498415574a8412a38ce4124cd8a411e348240ff1f5040f2fb0840ec106a40cd0577407e2bc540101ed0400ffbe43f6036833f5cd6e23f243f1d3f1d84183efd508d3ed26e0b3ebe00b73ea99c033e16e4723d9be2f83d6a34473d4bf0893d45c8113d29dcc23d165f803cd9ee183cd9e9a53c7a6f5e3bfec4f83bbabd3d3b6b00813b67f6d93b46586f3b308cee3b0a39ab3aa9e3c13a67b4013a62350939ce709239b85dbf398f86bf398b37b63943c551391e53dc391498033904e84c38f79a4238ab3d763861e8db383fcdab382fea7937455ecc37226591371b51783718cacf3717b8f736fbbf1836cf9a6436b430e5
  | 5, 7 => 0x4a1d291349df007449b8c45949a5a5b54973d87d493ddfb048e2123c48e12e7048d5e8a448cf180448b2d1f2482b88c0481d3e5c480e6a0447ec4ed447dd4bcc47c6e74a4787680f47247d26472137924707937446c3a77c4669d71f465eaee945bf40704567d43145646b4b4560ed71455ddc3e4524bbb0451cbe7b44e6331744e0d34644c46caf44bd83624470b99744683c774442771e43fb043f43f246dc43ebc1da43e5b28a43b3bbf1439d1e664383b67f43742cdb4367eb0a4322ab79430959ef42ea404b42d9ed1242d90d3742d41af642cc5f7f42be57ab42b5a35e42b209a342990d1d42802ae1422c5d05421e452c41f5333841df2d2541db1b7c
  | 5, 8 => 0x5323d45c52e59a93529012c55227e9735208505f52066c615205ce4351e4525d51b20a5e51a15de65131bc4950feb64c50f5c0b650e1800950b98664507d74fd501660194ff71fde4ff700b94fcb4f5a4f280b864f0476884ebd5d4c4eadb6054e9a3a8a4e93507a4e6786294e5269934e371e1b4e2cc9454e1a34914e19f18e4e1961c54dcc03ef4da715424d9b44424d394c174d33ef524d16f57f4d03e8fe4cb89a1e4c5b289b4c5aee124c48440f4c18d72d4c07020f4bf72c874ba5441c4b9316634b6d9dee4b6bcfdd4b518d224b39d1584b39922f4ad7bf7f4a9bed2b4a8ca5b04a87fec54a7510ef4a56032f4a515fa24a39bffa4a3002a34a2d5143
  | 5, 9 => 0x5f3527ba5eb7480e5dfb65285ddf8b6f5dbecee25d930d375d884f8a5d5289b05d4bc6f85d3f2db85cff48c05cce8fbb5cb6a6ce5cad7b8c5ca313665c9dce335c99146b5c6d0b255c52630c5c3cbe775c2e36485c079c9e5baafc7e5b6dad655b3d40a05b3cbc2f5af396bc5a730bc25a415b735a34db8f59e77bc459b27b53596193fd595ffd0c59567a82594a1e2058fb18fd58f8ed5058cdcf86582dc46b57cba2635770fc03576b271f56fea9bb56d4c17e56ca3f3656887fec562efbe5561bc4c355fce2d355c1403455b78b28559e21455580e8af55399db05523c6b154c77323547bac1454552516544e88ed53e50f8253dbad78533ce734533b2c89
  | 5, 10 => 0x68d305aa68c090d46825d71668102e1967fb31d767dc1e6d67bd704667b1541d67af44ab67540a72670c4b6c66f5b22d66c1747066bee2c9669b30be667dab886679bd0266579ac7662b1e52660a203f6607c7d665c3d6506599a2a3657efbbd64d7abd364d1bf2f649f5de0647ea8b2643d7a5163fef08663af5d13637e6fae636c65df6340c5346318c29c62e00753626d10b96267a0c362639db3624b09fc61b7513c61a0db8861580d5a610599336100a5b960ca802760a1cacd608eba206071d4bc6071b4226064c9f0604d444b604cb24760467c51603db9826021240e5ffa62d75fe13f835fa808405f9001395f8d520a5f77445d5f6857835f4b0c85
  | 5, 11 => 0x72d2beb0729f71d272626fb47261af7972077d9a71fcb4fd711dae4c71137e017100789270e5e8bc70ceaa0970b26cc670986f1e7066907d705551d1702eda4e6fe83fc86fda3c6c6fa59bea6f996f006f8a93706f345ed66f2f8c816f11d7736ed1c9a16ec253ed6e8914616e82a6cd6e5419d36e49fad66e1444ab6deee2566dd3a13f6d5dc44f6d3426386d23da7d6d17b5d16d0f1d906cded51a6cd1e2d76ca061c16c7f55d06c7dfc5b6c6981326c6184126c3c18b46be844056b4603146b4095336b200e9f6b0b43fc6b00485a6afe13476a7b75336a0af1d369e1afa369ced0b7699a5c806988c83669581c94692b4e9a6911fd92690f48bd68f88835
  | 5, 12 => 0x7d3e05da7cba50627cac93257c96a6027bf7abcf7be923a07bce280f7baa722f7b9876307b6d7e797b4c6f3d7b1c04917b0205407ac8f3fb7ab2783f7aa2f66679f71e7f7971753d790f7e2c78e1e29978dc7c6478cea01678ba5a9d78b669b3785b6213781a0f267806f20d77ff142d77f5252e77f41a1177d5508077c899e7774d4abe773fec7576fab78876f3b5c176cd29d976a2f8db769b303b7685c526761afef17608e2a17600978e757c2d8c757108f5753bd607752c535675260d1d75256a1d75100922750faba474f7040674f0205874ca22047440b94f7432964773affd4273a656e3737de675737832d37372bd4c735e64d07355cc8c72f825d3
  | 5, 13 => 0x8bc6c0748b8bb0748b8b6d718b6f3a458b4dc9778b39280c8b2b8a6e8b06488c8b02f5bc8aa302e48a37b11f89f649df89c3e3078943b58e88bc870e8899852d881bd34587e5f0a387ca16e28766c99e873ddd96871fe34787073f5185ad3d87858aa24985454fd68509ffb884e76dd984dd25538418b86d8418066e840d029c83eae76c838f625d83649b26833fc172833f5feb82e7d97a82d5f98d82637717820a24ec8190ae6d81421b34812ea36e8115850d80960099807ad5d28052b4dc80398f46802593ab7fc1915f7f8fc10f7f4e47ed7f4d67557f0c7d7f7ef804577eea9b417ebe336d7e48d4887e4370627e29594e7e00e9f37dd6add27db450c5
  | 5, 14 => 0x99c3deef9984336f9974b1cb989e89a5988e41e8986fc045986c26b89865129f980ac52e97dc89df97ba018597621b449748c568972d8451971918c0966aabc7965401c09653f390963f4b69963446f19607f2e295e34e1f95d0439e9525011894ee267394df53c594c15b8c94ab0db09497ac8d9459c3ce94446c5e942d9715940a0b3c9385e77893470bd892954294926f054592163f2191c3cf0291c21bd49137734690711b13906926f3903f8ee690296caf901a43d28fb810488fa5f74c8f8606508f83a8158f44da9d8ef3c94f8eb94ef98eb116268ea883948e9080388e7fdd568dda1f388d7cb2fe8d489bd58d0f41918ce8ee878c751a478c28f26d
  | 5, 15 => 0xa3d8de2ca3b1f0a7a39c9a35a387fb26a3355233a315977ea3142da3a2f40271a2b779dfa29d2841a29ce53ea2551fe0a242131ba23cbc2fa13c0819a11f1d0ca0f860e1a0ed837fa0e8373da0e159e7a0b24117a062470ea05f068a9fec75e19fd525b99f82c0c99f7cb8ae9f6eafe09f6a0af69f26aa6f9f17d1c29f02bebb9edff5fb9ed6467f9e9b908f9e7a7adc9e6951089e35ae419e338e7a9e30829c9e2edd199e23af3f9e23aacc9de4a7729dac5df89d98efec9d192e419c9019969c53fad29c415c089c28c3f19c12a9449bfacee39ba88fa99b93077a9b2e1cbc9b14cb329ae034d89ac9c8ee9abd42db9a70c4a39a4ea97399f1d56d99d1f4ea
  | 5, 16 => 0xb43ae4c6b35a953db2dd812db249bcb6b21f3eb3b21906ebb20c14a8b1c73624b1bdec96b1a8e0ddb1602140b1248d96b1068a40b02c0882b02c086baff7772caff74414af800148af768a6caf63b2b5af207de7af15c516aeec3e0caee50569aebc1c29ae94c90fae5befc7ae010498ad7b96f8ad79e987ad50c336ad4c702ead25f29aacb59104ac9b4e49ac60eb31ac45a326ac2180a6ab6b3b9bab605e39aa87a0d7aa3b08efaa11dda4a9ae157da992c261a8f88de2a8810b98a86af8b9a7ed4721a7b39846a77d7b05a719ec4ba70fe7cba7090197a6aaae98a694d9d6a67ff606a65ddad6a5432391a52266c2a520eb82a47cada5a4699c78a41bbf9d
  | 5, 17 => 0xc55bd85dc519232bc4f91e3ac47a0077c41aa2c9c3f3b548c3979f89c2eda5c6c286e676c271d606c1bb7549c1943979c1235571c1195b2ac0c10584c06a88cec069ed2dc0314859bfef7219bf294c96bf17bcafbe95881fbe0493fbbdff1f62bd77f76fbd0b1506bc0a61c9bc04dff2bbd0dab3bb83ab02bb7f0d55bb313cebbb276c3cbaeb86e5bad9d043baca4509ba4788e9ba28b40bba230c09ba1d8ae2b976fe2cb92663ecb8bdeb20b8babd2ab8147249b8073d4ab7d29378b709fd9cb6d58276b64b4c7bb641bdffb608ebeab5c56d3bb5beac7bb5b961eeb5b83ee7b5a661edb54e0df1b4e29627b49ed272b486a85bb469be52b451dad0b4482fba
  | 5, 18 => 0xd6ed16d6d6c51168d643e951d625fee1d613e32bd57c4111d55be3bcd553512ad5060e63d4eecf4fd4c7a79cd4ba414bd4a41994d49f8db3d47249ecd40cc828d40b8d58d254a16ed218ca85d2186b30d1fc2dedd19f12f8d1025472d0e5108cd0e33027d0c5cbe0d00a8570cfee8324cfcc67f4cf840ea4cf5abeadcf25ea16ce560b65cdee338fcde9e8b6cdc7bd82cdbba7f9cd85d9dbcd808debcd5c05a2cd33b7a4cd0aa2a8ccfb919bcc47d46ecc229209cbff5d91cbc9a320cb1891deca750fc1ca5a6a6aca476691ca2f3b7bc9513be1c94c4660c8f8203cc8b39613c87201c0c70b559dc6603e71c62380a6c6216cfac61132cec60b0110c55c40a8
  | 5, 19 => 0xe68b4e99e653c0dfe5edd148e5bdd24de5691730e55ec304e54928dde4d80a9ee4bcf29ae4bb0ff2e4b3bf83e4ae8f76e3c0e200e3adf8d9e3a012abe35c8596e2e2fa18e2aee4afe269facae225b2f9e18b026ee1829e58e16be237e168487ce1405bf6e0f97709e0f1cd96e0892278e0807e19df368f15df1f8dd2df16f44edee4b943de8bc95bddd9f8e0ddcae0f7ddc873b9ddb7b761dd6c863fdd32e4c7dc954feedc5eb0b5dc5bbf2edc47c262dbbee2f1db3f8ac2db33c016dafeec23daef39f4dabb3664da70a09cda3d2308d9f62630d94cb464d93ddb38d93134d5d91ec9e5d89a7145d8864715d884b3abd84a9c20d827a467d7017234d6f60c84
  | 5, 20 => 0xf9d67979f9884ec3f95bd8c9f942b502f8f48a4cf8c8d16af817d2d6f7b157d6f79131eef7840e5ff756a6adf72d0f46f7096745f6fcd183f6b4bad1f681e13cf60ec34ef5ca6129f58fd2fff562f6fbf53f96a5f5372573f45f6c15f416127af19bd96cf19a3472f1732dd6f0bc0d1cefda415fefbb3899ef97bee2ef5a8187ef15c64feefc8521eee88f55eec67425ee7844aaee54cadeee30186aedb9c4aded364440ed08a86ceceac508ecdfbc64ecd52e98ec30a53febf05d37ebcbb918ebba27d7eb72807beaabde86ea7a7688ea74bc70e965946ce9522c04e94ea38be8b08ac5e8879ebde85a31b6e857a25ee7f3a87de79ac255e6a28dade69fa310
  | 5, 21 => 0xfff8b864ffc68081ffb3122fff7e20ebfef61f1ffe71f0e5fe3b6581fdffa84bfd92b002fd8b1d2ffd8a125cfc4317aafc2730e0fc070402fbe1cfe2fb9ba53cfb936c69fa58c70ffa2dcc47
  | 6, 0 => 0x76a8c3c0750b8200744429d07307fe5070124b906f3a75206ceab2606bb541506b2687f068e7e81068a9120066c27e906554cd2061b063f061697db060f079e05cf08de05c08d8805c0642a057ec352056f2e58056e099705679c03052943dd05250efe0502728e04fa768604f5443a04d54f6704d2eb6b048f03c2048b1344046949a50385350d03501334034a55e6031772ee0310401c03086fc302ff747102c938fa02c90ae702c12a6f02bb49e502979a90028ff8580259548502530f9a023f8fcf023744a6022b1b0e0186c209017d522501318add00faf1e900daea22009d2693008ce1140079af900062f36f00438f9300386e50002784950006cfdd
  | 6, 1 => 0x11c3829211bd638811aedb5911858c8c1175c9a91141053b10df9e0410d2c88110885694108129511056607d104353530ffe0ad70f4faf190f4f75da0f49f0fb0f16729e0ed61b190ed0b3a70eb1de0b0e8ef6df0e8ed01a0e5edc380e52f16c0e0bd8650df77cc10df6ce100ddc8a140dd28d720d2893920d26b58b0cb4fcc20caa1f600c7cbbab0c71fb900c3bf5aa0c08a36c0bf59d5c0be05b000b84ca160b7226ad0b5b9ecb0b41e5450b0de0060ac2ca500abece790a62ea4c0a4af3200a2ddfdf0a12f69209baa28c095a9035090cfdd508e59f46089065a80859a8f208491c4f0812cfdc07e48dc107de9afd07ab978d07aa7ea607a79bfd078c5085
  | 6, 2 => 0x19ba138819af0e96199eaff319976fbd19846be41931687a18ccf93c1896f49318894bb3186624e2184b4a0018361e9a1835258f17af0713179e0aed178b07711729ee1d1702000e16fe13aa16a4c221169d455d16943f6c16465f1d15c47f0015b37f79159c5b0c1591f0e1158368b2155e724d155ccf08154e382114d946f814cdf44514c6acfc14c64edb149945fb14968b971487274d1474db95145a0f321456287e143c44bc13f32c5913d3e90213d39cbb13d0d29f13cfe3ab13b705ca138a0df913485d5e1340248b131354c61307adbd12d4a4dc12d41dfd12d1d0761282a92312504b671243f11b12316473122aab191200f9e711f5e45611c3ebc9
  | 6, 3 => 0x2303775822ec384422e4284722e3f7df22ddfaa022ddb79d22bdeb7e22a57ba02270a5aa22283814220812262191a6c121908397217b098021645dbd2120dca920fece1f20dc184b20b5a0c8207504c2202215df2020357a2006c2a42002d1331ffbb10d1f5a941c1ee7ff1e1ec36e561e97c4001e61034f1e402fa51e2ec3201debec191da7cf0c1d5c2fa01d5422f01cfeceaa1cef123a1cc6fe951c7ed2341c744d221c70bcf71be6802f1bcceeb11bac49d91babcaab1b948b971b84d9c11b80058c1b787e001b674c091b5f975c1b46ab481b1290631ac0a9691a6e9c921a67d2551a5f52031a5acb9d1a5a889a1a55d8231a4b547c19f4012519c70726
  | 6, 4 => 0x2a6adcae2a5805d42a3bf17629f83bb729bbc2e7298c5e0429853cf6297a285b293fdfcc28ebcafa28e2288d28dfc5da28aace0228aa01312892fa182889b9b7287ae08b2861c62e285bcf382817098b27ff35a127e86e8e27dad3b0279988552787a173276cfbf32763341e274943da27490aab26f6707926eb4cb726e602cc26b2f6b9263311d7262a1c292629cfd3260216bb25d6396825c54a1a25c3c19e25b319d0257b7ae0255f1cbf254a1040253d766f25305b6b250e669224a3c74924a1709a249b79c92498e90f24952b962461a834245d73a9243766ed2423500e23f7469e23e11ee723dc930623af4f3f2382b609233e2cdc23389b67232de817
  | 6, 5 => 0x3351206a334b2a8e3323d77432eafe2c32dd17fe32998ae93292bfd0329012fd320f8d07320aa55d3205d38b32046d5c31c8e1ae31a7001d3154469730eff99630c807c130bfa3ab30b76fb930a8e78a30a8d42530367c5c302ed2e93018fb892fb71eab2f831c7d2f576bfc2efbce0e2edadf662ec17f152e53f9a12e46c0512e4552c22e3d23e22e39fdaa2e3283f72dc8ceae2dabea3c2d941d462d9160282d1cf6c72d16fe332ccd653d2cbe8a472c9cbc7b2c7f160e2c6fea1a2c5810502c48e4cd2c31e8a12bb520562ba650c22ba42b912b8f14f12b84c7b52b3e244e2af7df1a2aefa98d2aedcd482a9afd082a7db7a82a7aa6662a72e0b62a72b758
  | 6, 6 => 0x3e1a237c3dd5c3a13db549fd3d91d0313cec37833ce6f2423ce5f84a3cdaad3b3cbe12753cb9cd903cb47f963c532dcb3c45adbf3c27ca5b3c1233eb3bc10ac63b2d628a3b2239613b12969a3b08be6b3b00b4d33af8b24b3ae0b7563aac01b53a4870533a35e6f63a2f796239e78f8439d0083c39821d773980477338e0f8cd38e0e935387b42f1384dede4383fcdab381cf56c37ed901837d04d223794a7b13788c2be3744429736d4729c36bced6636933844364f002c3639fda5362ee49d35fb5da635df930035dca86335d2719e35c853ec3591aa57358e4b9d3570137e34be8b31349bc857343f4de1340355c633f8154533eb94c933c0b92d339e93c0
  | 6, 7 => 0x48e588f448d8da7f488a6e6c4885b4ce485911c848318f9f48304a5c47ec4ed447db322547d50fc047d3e26e478d06494785b7b84732392346f941d246ee5d2946dc6c6246d1101a46ce374146cb3a6746a0f02446153bcb4601e18b45bee68f45ade490455ddc3e450aa32744c46caf44aa2b08449ffc4e449ff0ba449f7ba4448bec644472a09c440c2c4343f25445438c8222431565c242f03f3542d527ac42d4c39542cced2842731cc0424ca2ab41de3478419a236b40c2223640a49c024083c5114080ea4e40537c25402e0b0b4010d78b400e1bba3ff9126f3ff4723e3fba400b3fa396263f7a954a3f6600ce3f1746b23ef83dec3e7ff9523e398a74
  | 6, 8 => 0x50cc1a0250a442ae509df7d2508ce339507bf9bd505e6128503d35a150162f7f5016063a4fc213f24fc100584fa925fa4fa2e0564f9c26fc4f8cf4e94f51e2694f3cd9134f35bdb74f0385d44ee4c3574ebdc4534ebb263e4eb6bb664ea04f7c4e89e5d04e65f9124e56ba994e4c7e254e34862f4e297d8b4decdef74ddb54c54dc83d8e4daef6384d8345654d7a66664d786ad44cdde49f4cc822824c9659ce4c3e0b594bf59fad4bcfdc944bc437af4b4409554af1fc0b4add96e74ad8aa8f4ad071bc4a8ca5b04a81ad774a55ea604a29b1404a2499d54a12f32c4a0d51e249eae6c249c64d7d49c2766349b4d5154974e5334961235a4951d6e34924e1ff
  | 6, 9 => 0x5cdd2d905ca724db5c6f6cee5c48115a5c250d725c218c9f5c10e80a5c093fe35b75b4b85b650fcb5af1ad325ac1cf695ab50d465a84f2285a61d3605a46d2555a3d69a759eaf2215929859358fc8936582dc46b58220e5257cec00f57a24eae57a24e3157965e00573883095706bc8056fab55756ebcc6156e847eb56e4a150569e4eda5651c016563c700456394cff56360d7555a92d3c5528f0ce54c40d8e548fa92f545b7659540ae57853d86e8253be431e5323abb852fa82d3527086dc5256ed1d5205ce4351e4525d51c9516151966529519629a9518a3b91516efdb7516e323a516820615153b7f25131bc495131794650e90d8850e8719e50e1d393
  | 6, 10 => 0x695c910369504e9d6936b08f69269c3968f503bf6881dfff67efe2796755623e6721185266f65b6866d0c96266ad9ec9666727806570b18464e7f27064d5258f64c06e05647d42b0645ade12644b5c3a63c7199b63895c7463261dea6319514962ca3fbc62c7134c626907456215723f61ef0bcc61d63e0261ceef8c61cecfc661a8e2d0618d50ba6149a7b76142798b6120cb226110620060f0aaea60a27aef60a025be607cb38b606e2e21606695ab60634eb05fea0c405f8526a85f752d635f7304865f3bf1285f32ba0d5f001bce5e92588c5e4de1e55e34319f5e2677825df308805dcbfecb5dcbd56d5dc0433a5d70f2075d051b9f5cf85b635ce56663
  | 6, 11 => 0x7425fa4c741e660373f0d4b073d65a56738b938673834f3c7372bd4c73352eb673202170731eee9472f89c8072e87a6872ae4e4f72846694722c33917220574271ae6ba97178893971066a0e70db1da670c6f7cd70b80ed370519995703333567024f5f16fc892326fb7e9796fa07ee56f8cf6236f730af56f5e1e546f574f766f25ae216f0d71516f03cad56e9fb0af6e49fad66e223abb6de46ae36db4d58b6da70d3a6d2d11e86d23da7d6d196c0a6cbcb9ea6ca1fcda6c9928036c6e8f346c2ba28f6c25b91d6be54c6e6bc1ac806bb08d056b616cbc6b4ed91c6b3a4a916b16dd8b6afe13476a0153b269ec083c69bfac1869bc0044699343896988c836
  | 6, 12 => 0x8220db4182202a1b82130c3181aaebc7817da8268175035a8163d028814c925a81421b3480d8ebec80a2987a806d377180608807805d2165805c6b32803814067fa291497f4d67557e9557527e6e55957e32d3127dfce7a37dbe0e497dba7e1e7d523e387cace1dd7c42d8307c20da1b7c0a6a907bf71f377ba449c17b2547807b23a6047b1f19a37b034c147a9dd1b37a77ce1d7a596f8e7a419ba47a3b24c97a25fb797a1d56ad79efc8e779cea50a79122a8578fd675c78f8c83a78e0675978b606557873af44775727bb76cd29d976a3354375f75d5c75e30722759fe9a5756ac00775260d1d7522e22174d6fb9074b83b297440b94f742f2723742dde2d
  | 6, 13 => 0x920964d291f2a8b19169625890de9cc690aabe0b909ba592903c24a39030005b90173260900a0aca9000763f8faca0448f4d24fd8f25eb868ea883948e6144708e5a896b8e3c79528e0f73b58d53e9c58d1c46ec8ca7399a8c8ccaf58c88f5dc8c66e2158c47e09d8c0ec7098bdf14db8b750d938af7c2908aa4fc2c8a835dc28a7b06ab8a36628b89e6e91489e1b2418943b58e88f5631288c83d0988aff1178841ed9f880ef56687ab3dcf879eee2e876cefcc87073f5186c738c486ba2973865f6ae486572f1685a30b8285226f76850c0ed984f033f084bb0a238418066e8404b67283fceee583391f8c82a66e4b827f4ee9826377178231b1c58221be67
  | 6, 14 => 0xa1805676a164eec6a163c0c9a0a4f7f8a093d9449f9b63779f60a5999f53656c9f2488f39f0854ad9eb3f56e9e8f89389e31851a9e2c52ea9e246e629dfa629f9d8f6ee69d56f6e19ce41a959cb1b8009c53fad29bf3a4e89b982dee9b97f3659b8549629b6575759ae034d89a7697829a6815039a4ea9739a14c4d299e3e4d799e0e8d199c5041899b7c35a995a2e669923fee398b0ddd0987ae503986c26b8981f178f9812edf79812ae6d980cedb497c5b14e9783e57c972f2b4a9729d3559703ec9d9661827995e7a6a99553724d94f7a8c694bff0d994a1709e9459c3ce9423386a941dd89993f0ed3793adbeea9322b7dd92e0418c92c0bbd292112049
  | 6, 15 => 0xaf1e44d6af030228aee50569aed0d4a3aeca575daeb449b0ae98c247ae94319dadf44d61ad386a7bacfd570facfbd435ac88cc4bac3c4e13ac02cdf5ab79c3caab6b3b9bab05f416aafcfe80aaef66dcaae801d1aaaae481aa6b88a8a9b01115a992c261a97512dca8ef80a6a8ed44d6a86e3e4da86af8b9a8637f00a8381e50a82e0f51a7c9e2bea7090197a6ae0156a6a82c72a6667fa2a6622bdca65ddad6a634eecea62ff43ea5f0c8cda56c0138a558ca16a540cff9a539e826a520eb82a4fe4587a4deff35a4ab2148a48547b7a460cc04a45d40f9a4497c9ca438c97fa40110f0a3b8b167a38660f8a32fd741a2f81f54a2eb268fa1cdf989a1cd1818
  | 6, 16 => 0xc630bb14c6216cfac60a2f2cc4b932dfc4631270c2afc29fc292d1dfc2352b26c229e372c1ae8b17c1943979c193f676c14482edc1007502c0de76edc05ab39fc00baf5cbfef7219bfa395d0bf925724bf2b439bbed67453bed210b1be716429be6c91d4be0ecef4bd2be7a9bca08889bc0ee82abba68685bb078c32ba65a719ba3b189aba20e382b9b87a86b9b45413b90bd60ab8babd2ab89521e7b71923c0b6ee5970b6e7e26cb6910fc5b6835ed7b66e386fb611344ab5fe79c3b5af2a77b5984a14b5472592b544cd29b500dba3b46d1d49b41e507fb414b126b2393f6bb220567bb1a0a306afd8a8f7afa1cf43af89b79aaf80df42af7abed5af63f5b8
  | 6, 17 => 0xddee1b79dde588e7ddcd858bddbce2a9dd6a9b42dcfba533dcf43356dc25f3dadac872c4da762d5fd963d04dd93ddb38d9251e58d75ca651d758d898d74bfab9d722f5f6d709d1bdd6c9a4b0d6a3cef1d63e4c2fd4c7a79cd3b719ebd367297ad34a07efd3225edfd2ff1e1fd2cc67b0d2314cf6d224decdd1fc2dedd1472a3fd1334b9cd0c5cbe0d0794da8d00c1514cfcc67f4cf6298fecf3bcc9acf38a37dce7de75fce27a094cdea22e8cd85d9dbcd64f709cd3def46cd1af63fcd00cdfccc575060cc4a0981cc47d46ecc167674cbd3ab55cb2628f3ca5909e4ca2bc885c8ae7a90c8292ba5c7f75ff0c7f6f96fc7ec828ec74d6610c7322a81c7311f64
  | 6, 18 => 0xfa9b9617fa0bbfb2f7a7fe0cf764246ef72a4c74f64606eaf5bcfb59f59ae029f45f6c15f45df0d5f2c50079f2725786f1f47f32f1d9ea91f17f186ef02a88d2f01e5f3aef9f4c61ef9c0bddef4400b5eec67425eeb9be01ee32afaeee1cfb4eee17d69bee134bd2edd895e2ed6d87efed21acc5ece9634becd5719becb4e57beb7e615beb65c944eb4fae97eb33d3aeea1d3a2be9fa482ee9adc9f6e965946ce88dfeebe7cb473be7a92c0be6f6af28e6e68ebfe685cabbe6561e13e5910713e5205372e4ae5c4de41c5918e36a9c68e28eb0c1e2786495e16f54d2e168e73ee13221cbe0e17171e01a66a9dfd58825dfb816bcdf574925de58e8fbddf6544c
  | 6, 19 => 0xff344967febd069bfeaaf421fea0b808fe71f0e5fe220abcfda3d7fffcf250d0fcb6eedafc8e2292fc77dde3fc5e8c59fb89c5edfb5e85f9fabe72f2fa9d638c
  | 7, 0 => 0x1bbe39af1b983d231b6aa4a91afe153a1a76b50e19d1e5f519af0e96187ffb9c185ef77b185ae16017dad0ec176630f817483aea172987e11672243c155e724d122d28a511b8b0ef1182c6e910eb906a10d6ef0210d0fbc9104cc34f103d7a550f91a26e0f8066f40f0a15100e6240c60e589b4c0cd3f4240c9e03cb0c516e970c4fb53d0ae63d7b0a3705fd097f4255094a188808f516a208f1596608b61e1608a714d3089a941c0893c4d70839f5c107f7c27d07abed03077eaff50779d67f06c0c02a06a21a960601216905eb8c3805933dc30567fa51054ad21704ec2fca03752fc1035b55d202ca179d01857cc60093494700862d9c006dbd6c00206cd1
  | 7, 1 => 0x356c306d35359acb35154fb8347a79ea34779434340feda733f3041d33905733337e3885337b2de33351206a33121ba331f3ad7631cbb61431c8e1ae30ac5a2530a5ec913007b0a72f729edd2ededa662ebc1f842e46c0512d95ee4e2d8310972d52a77d2cfd4cb22cc7671a2c2161932b7589ac2abf02a32a410c03294cfc67291dc49c28e2288d28b003fa287ae08b284a8d3127bee5a627872db9277a34f42699aba4268316fa25f2cf2e24ba3da7231e979d22e875f322ddfaa0224a3629223c2372216e5249213933402028aac42002d1331ff483da1fb652fb1ed603e91e75a8d01de93ccb1dc9d0e91d7affe91cde8ede1ca1fc5c1c7b50541c167c90
  | 7, 2 => 0x54f08823545b765953c7b1e2530cf5c45279314d52547841524d456f5206103a51fe2fc251ccfdab51aa04a4518fdc61517449f95168206150d917e6505e61284fb6b4e34f9ff8c24f23ef074de7f9744daef6384aefb9c54a2aa78f46de68bf464aa4484648eaee45b5059c459d1307458af459451e730744e9c20443d871e843611f1642b2a865424a957c41c885ae41b8953b416427d040537c253f96f1e83ec494633e51a5543e45665a3dec9d2e3d6fb5013d65748f3cc3dd1a3c7eeecc3c3ffa843b76f0d13b683e9b3ad2da903aa042af3a2e1e5639f7320a3917f1ca38fc2bae38f8f60438a299bf379c324a36c84dd0369255f03623941236014c75
  | 7, 3 => 0x6f508a4a6e4aff166e0073a96d7d34f86ce5ba546ce00edd6c3bd3fd6bab9a0f6aa4515c6a6758ca693d6ab268d611ac6858349267d83fa8677323ed663f056165e1c774656495ef64d9605f64cef63464c06e056499d45b645230ea6403b24f630dd7f262c7134c628562b1627d29de6244b31062072f1c61d151f761c370b761acb496618d50ba618341bb61736aa5613dff3a60c291df607e0a8e601ca3575fbbb20c5f0730085e8c7b2d5e5377f15e34319f5e13206c5deee35e5dcbfc325d8ff6bf5d48ddb85be724b35bdb091e5bb9c0fe5b78fafd5b1d60535a79a54a59ffcfa35997d10e5987f873583ad689571ba05056e4a15055cb83d455a92d3c
  | 7, 4 => 0x991a0e49988edc3697d77891971215139604d80e95d013a0958a6f3e9365297e9340ec70932f59989211c8e890a12d238f4ddcde8ee09b798bfb17c88bbf8e4a8ae45b378a5f3eb48a35b79e877cd2fe86ba297385f9f2b9853862f982fdbe808232e664814c925a8147aab08142d8de8121406980a2987a7f5d02fb7ef423fe7e38d3617ce8ef8f7c0a6a907bf332d37ba48cc47b10c84d7ae130e47a707c197a2ad29b79babcfb79afe60979950b2778f8c83a77e7068477540ede771a8ec076d68da876a836f77690630d7686492d7623081f75f5baf3755c77a17500c6f1745ecf47745d15ed73746c407220fd3271faf0d171e280f36fd891416fc2e213
  | 7, 5 => 0xd2b88bf0d20974cbd16eb718d0e7f11ad0a0d57bd084ae12d0573278d0534614cf810a70cdab5ae8cb7fdd83ca624cd3c999b18cc7f30ba8c60a2f2cc4631270c417fcbac32dda03c2c898d9c2afc29fc17b45e8c16938e4c14d20dac085b24fc0436f61bf159694be4a76a4bbab9487b8320912b60dceb5b5e354fcb4122ae2b1a60c98b10bd519b0e5e823b07f7edeafa05403af36a01eaf01ef1bad7136f2ac226bb6ac1a32e3ab6212c5ab42051ea97a6efaa927f774a924f34ca8c67552a87bfa4aa76d0905a60a17e5a416ae4fa1e33155a142d396a06e7e999fdafd259e038eb79d718b829d29e44a9d185a189b910e739a538d659a428dde994ff87f
  | 7, 6 => 0xfc29f5fff8b2182ff7f5b762f7ab43a0f5a384f5f59ae029f56cf991f5471d38f45df0d5f2361b9ff2282be2efe1fd4bee17d69bedf0fac1ed841224ecbecebaeb30aa3bea1d3a2be98baec6e7a92c0be74fb3c0e66c309de3f02f72e21d46dfe200006ce1b6f898e17474c8e16c3bf5df5437b3df3d7b92dd8c9957dd797ea5dd4c7908dc6f08a7d9b80bfed7ecf66ad7899138d5f72ec6d5335113d4bc7e73d2f50777
  | 8, 0 => 0x76b73a47752fd48174febb1271e7969571873b7c714ddd1f70db63956ce00edd6afb3f026a3b1a8d6983b6e864ca439b6285b169621ba7bc60fe170c60f5b6426013f4555ebd6c475e471a635a910ab555fdc57d54e640dd4b66fb5248a30f484514c0b443a4ce574279c741409f8ab43facb2003d7b1e3a3cc117773c153f903a9cdd1a38495668378e05cb352ef43834bd92e333c5ae8332ea3d9130b17a1b30a941482ffd69612ff1212a2f783a892eb1aa0b2db401b12cc99eaa2bac0dfa28a5bcb42595651923f983c622929d1c200848ee1f9437cb1eb9c85915303b881355020d108a262d1070d2ba0ed48efb0db3a33c0d4c5b2b02c7e1c600339b29
  | 8, 1 => 0xfb1f7172f8037aa5eace13c6e6527f1ce50d18f3e27df1c3d5f72ec6ca2c216cc9a1f5b9c867804dc741b6cac6579413c5f33635c2d474bfbff74d00bebd2cbbb9a45e1db100760ab0e9b9e9b0049811aef8b75fad7136f2a76d0905a6d9448ea304b7359b0132a195c43b1194dbd1b494da185a9315773b91efadb890dec3a28c0dbe5a89d9e07c83b77f3d824f20f681f06d127c3a52057ad078527a98c06579fc07f6
  | 9, 0 => 0xf61649e1e5014064b158ad0fb03b1c5fa42346308302b3d67319db9a4e31041e3e51fe3b3ba45360358f846f242a74e01a534976196926bf1957081117a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcfcfcfcfcfcfcaaaa55550000ffffff00ff00ff00ff00a9a9a9a9030303030000ffff0000ffffff00ff03ff00ff03fcfc0303fcfc0303aaaaaaaa00000000
  | 0, 1 => 0x303030303030303ff01ff01ff03ff03ffff0000ffff0000fcfcfc00fcfcfc00aafeaafe00fc00fcff00fc00ff00fc00ffaaff55ff00ffffff00ff55ff00ffff
  | 0, 2 => 0xff00fe00ff00fc00fcfcfcfc03030303aaaaaaaaababababff0000ffff0000fffc00fc00fc00fc0055555555ffffffff00ff00ff00ff00fffc03fc03fc03fc03
  | 0, 3 => 0xaa02aa0200000000fe00aa00fc000000ff03ab03ff03ab03ff03ff03ff03ff03ffffff03ffffff03ff030000ff03000000ff00aa00ff0000ff01ff03ff03ff03
  | 0, 4 => 0xff03ff02ff03ff0200ff00fc00ff00fcfffffcfcfffffcfc55555555fdfdffffffff0202ffff0000ff00ff01ff00ff03ffabff03ff03ff03ffabffabff03ff03
  | 0, 5 => 0x3ff00ff03ff00fffe00fe00fc00fc00aafeaaaa0000000000fc00fc00fc00fcffffaaaaffff0000abab030303030303abababab030303030303020203030000
  | 0, 6 => 0xfc00fffffc00ffff57575555ffffffff00fe00fe00fc00fca8a8a8a8000000000101010103030303ff00aa00ff000000ffffaa02ffff0000aaffaaaa00ff0000
  | 0, 7 => 0xaaaaa8a80000000055015501ff03ff030000030300000303ff03aa02ff030000aaaaaaaa02020000ff03ff02ff03ff00ffffffff00005555aaaa5555aaaa5555
  | 0, 8 => 0xaafeaafe00000000ff00ff57ff00ff5703ff03ff03ff03ff55fd55fdffffffffaaaaaaaa00a800a8ff00ff55ff00ff55fffffefefffffcfcfcfc0000fcfc0000
  | 0, 9 => 0xaaaa00000000000000fe00aa00fc0000ff03ff03ff00ff00ff000000ff000000000000ff000000ffffff0303ffff03030303000003030000fefefefefcfcfcfc
  | 0, 10 => 0xffffff00ffffff00ababaaaa03030000aa00aa0200000000ffffaa00ffff0000ff00ff00ff03ffff0003000300030003ffffffff00000000aaaaaaaaaaaaaaaa
  | 0, 11 => 0xfc00ff03fc00ff035555555555555555aafeaaaa00fc0000000003ff000003ff03ff00fc03ff00fc00ff00aa00ff00aaff03ab03ff03030300fc00fc00fc0000
  | 0, 12 => 0xff000000ff0000fcfca8a8fcfc0000fe00fe00fe00fe0000ff03ff00ff03ffff00ff03ff03ff0300ff00ff00ff0000fffffefcfffffcfcfcfca800fcfc0000
  | 0, 13 => 0xff00ff00fc00fcaaaaaaaa01010101ff03ff00ff03ff0000ff00ff00ff00fcff01ff01ff01ff0100fc00ff00fc00ff0202020200000000ffff00fcffff00fc
  | 0, 14 => 0x303030003030300aaaa020200000000ff03fc00ff03fc00ff00ff54ff00fffcff00fe00ff00fe0000fc00a800fc0000ff02ff02ff00ff00ff03aa02ff03aa02
  | 0, 15 => 0xff00aa00ff00aa0000fe00fe00fe00feababaaaa01010000ffaaffaaff00ff00aa00aa0000000000ff00ff00fc00fc00fffffc00fffffc0054545555fcfcffff
  | 1, 0 => 0xff03ff03ff0300000202ffff0000ffffabab000003030000ff00ff00ff00ff55ff01ff00ff01ff00ff00ff00ff03ff03ffaaff02ff00ff00030303ff030303ff
  | 1, 1 => 0xfc00fc00fc00fffffd01fd01fd01fd01ff00ff54ff00ff54ff00ab00ff00ab00aaffaafe00000000ff03ff57ff03ff57aaaaaa0200000000fc00fd55fc00ffff
  | 1, 2 => 0x55005555ff00ffffff00ffffff00ffffa9a9a9a9a9a9a9a90300030003000300ff00ff00ff00fc00aaffaafe00ff00fc000055550000ffff00fe00aa00fe00aa
  | 1, 3 => 0xfc00fc00fc00fcfcff00ab00ff000300fffcfffcfffcfffcff03ff57ff03fffffffcff00fffcff00ff00ff00ff00ff03ffabff00ff03ff00aaaaaaaa00005555
  | 1, 4 => 0x55ff0000ffff00fc000000fc0000ff00ff57ff00fffffc00fc54fc00fcfcfcfffcfcfcfffcfcff03ff03ff03ff00fc00fc00fc00ff00fcfcfc00fcfc0000
  | 1, 5 => 0xfdfd0000ffffaaabaaaa00030000ff01ff55ff03ffffff00ff00ff01ff01aa00ffff0000ffffff01ff00ff03ff00fffffffcfffffffcfffc0000fffc0000
  | 1, 6 => 0xfd01fd01ff03ff0300ff00fe00ff00fcfefe0000fcfc0000aaaaaafe000000fcf0f0f0f0f0f0f0f0ccccccccccccccccff00ff00fc000000fc00fd00fc00ff00
  | 1, 7 => 0xffff0003ffff0003030303030303ffffaaaaaaaafefefefefcfcfcfcfcfc0000ababaaaaababaaaa00000000ffffffffffffffffffff0000ff00ff00ff000000
  | 1, 8 => 0xfffffffffcfc0000ffffaa00ffffaa00aaaaaaaa0000fffffffeffaafffcff0054545555545455550202020202020202fffffffffcfcfcfcff00ff00ff00ffff
  | 1, 9 => 0xfffffcfcffff0000ffffffffffffff000000555500005555fffcfcfcfffcfcfcfffffffffffffcfcffff0000fcfc0000fcfcfcfc00000000fefefefefefefefe
  | 1, 10 => 0xffff0000000000000000fcfc00000000fffcffa8fffcffa8aaaaaaaafffffefeaa02aa02aa02aa02ffffff0300000000fcfcfffcfcfcfffcff00fffcff00fffc
  | 1, 11 => 0xfcfc0000fcfc000000000303ffffffff00000000fffffc00fc54fc00fc54fefe0000fefe0000ffffffff5555555500000000ff03ff03aaaaaaaaaa02aa02
  | 1, 12 => 0xff02ff02ff02ff02ffffffff030303030000fc000000fc00fffffefefffffefefcfca8a8fcfca8a8aaaa0000aaaa0000ffffffff00fc0000fefeaaaafcfc0000
  | 1, 13 => 0xffffaaaaffffaaaa55550000ffffaaaa5454545454545454ffabffabffabffabfffefffefffcfffcfc00fc00ff03ff030000aaaa0000000054545454fcfcfcfc
  | 1, 14 => 0x1010000030300fc00fcffffffff0000000003030303ab03ab03ab03ab0300000000aaaaaaaa00fc00a800fc00a8abababababababab5501550155015501
  | 1, 15 => 0xffffffff01010101ffffffff5454545455555555fcfcfcfcfcfca800fcfca80000000000fefeaaaaab03ab0303030303ffffff00ffff0000ffffffff00fc00fc
  | 2, 0 => 0xffffff00fcfcfc00ffffffff0000fcfcabababab00000000fffeff00fffeff0055555555545454545555555555550000fffffffefffffffc00000000ff00ffff
  | 2, 1 => 0x55555454fffffcfcffffffffff00ff00aaaaaaaaaa00aa0000000055000000fffefefcfcfefefcfcaafeaafeaafeaafefffe0000fffe0000fefcfefcfefcfefc
  | 2, 2 => 0xffffaaaafefeaaaa000000000000fffffffcaaa8fffcaaa8ff03ff0300000000ffaaffaaffaaffaaaa00aa00aa00aa00aaaaaaaa020202020000030000000300
  | 2, 3 => 0x3030000fffffcfcfdfdfcfcfdfdfefefeaafefefeaa00000000fefefefefefeaaaafefe0000fcfcfcfcfcfca8a8ffffffffabababab0000ffff00000000
  | 2, 4 => 0xfefefefe00000000aaaafefe0000fcfcaaaaaaaaaaaa0000aaaaaaaaffffffffaaaaaaaa0000a8a8ffffa8a8ffff000000000000fffffcfc00000000abababab
  | 2, 5 => 0x101000003030000000055ff000055ffaaaaaaaaaaaafffffffffefe00000000ff00ff0000000000ffffababffff0303fdfdfcfcfffffcfc0101010101010101
  | 2, 6 => 0xffffffff00ff0000aaaafefeaaaafefeffffffff03030000ffffffffffffaaaaaaaaaaaaa8a8a8a8fffffffffffcff00fc00fc00fc0000005555555500000000
  | 2, 7 => 0x5555555555555454ffff5454ffff5454030302020303020255550000ffff00000000000000030003fefefefefefeaaaafffefffefffefffefefefcfcfcfcfcfc
  | 2, 8 => 0xffffffff00ff00fcffffffff00000055ffabffab00000000ffffffffaaaaaaaaffff03030303030355fd55fd55fd55fdff00ff0300000000aaaaaaaaffffaaaa
  | 2, 9 => 0xff03ff03ff03ffff00000000000000ffaaaaaaaaaaaaabababab0000abab0000ff01ff55ff01ff550000ff000000ff00000000000000fcfc0000000001010101
  | 2, 10 => 0xfefefefefefe0000fefeaaaafefeaaaa5555000055550000aaabaaabaaabaaaba8a8a8a8a8a8a8a8aaaaaaaa03030303fffe0000fffc0000abab0303abab0303
  | 2, 11 => 0xfc00a800fc000000fcfcfca8fcfcfc00aaaaaaff000000ff54540000fcfc0000ffffa8a8ffffa8a8fffcff00fcfc0000fffffffffefefefeff000300ff000300
  | 2, 12 => 0xababaaaa00000000fffeff00fffcff00fefefefe54545454ffff0303ffff0000fffffcfc00000000ffff000003030000ffffffff545400000000fefe0000fefe
  | 2, 13 => 0xffff5454fffffcfcffff0300ffff0300fcfcfca8fcfcfca800000000ffffaaaafefcfefcfcfcfcfc0103010301030103fdfdfcfcfdfdfcfc5555555500005555
  | 2, 14 => 0xfcfc00005757555557575555ffffffffffff0303fcfcfefefcfcfefeffffffffff03ff035555555501010101ffaaff00ff00ff00ff030303ff030303
  | 2, 15 => 0xffffffaaffffff000000fffc0000fffcfffffffcfffffcfcfe00aa00fe00aa00aaaaaaaaababffff0101030301010303aaaaaaaaaaabaaab0000000000005555
  | 3, 0 => 0xffff0000fefe0000ffff0000ffff0303ffffffff555500000003030300030303aaaaababaaaaababfefefefefcfc00000000fefe0000fcfcffffffff000000fc
  | 3, 1 => 0x57570000ffffffffabab00000000abababab010101010000000000000303aaabaaab00030003fffffffffefeaaaa0103010303030303aaaaaaffaaaaaaff
  | 3, 2 => 0xaaaa0202aaaa0202fefeaaaa00000000fcfcfcfffcfcfcfffffeaaaafffeaaaafefefe00fcfcfc00fffffffefffffffeaaaaaaaaaaaafefeaaaaabab00000303
  | 3, 3 => 0xfffcaaa8fffc0000000300ff000300fffffcffa8fffcff00fefc0000fefc00000101000001010000fcfcfdfdfcfcffff0003000000030000030357570303ffff
  | 3, 4 => 0x300000003fcfcfefefcfcfcfcfefcaa00fcfc0000fefc0000fcfc0000ffff0101ffff0303fffeaaaafffc0000000000fc000000fc0101030303030303
  | 3, 5 => 0xaaaaaaaaaaaaa8a8ffffffff000300030101555501015555000054540000fcfc0001000100030003fffffffffffffefe010155550303fffffefefeaafcfcfc00
  | 3, 6 => 0x303030300000000fffffffffffffffc000057570000575700000000fcfcfcfcffffffff000003030000010100000101ffffaaaa000000000303030303030000
  | 3, 7 => 0xaaaaffff000055550000ffff0000fcfcfffcfffcfcfcfcfcfffffcfcfcfcfcfcffffffaaffffffaa0001000100010001ff03ff0303030303ffaaffaa00000000
  | 3, 8 => 0xfffffffffffcfffc00000000ffff0000fcfcfffffcfcfcfc0000005500000055fffffffffcfcfc00fffcfffcfffc000055555454555554540000030303030303
  | 3, 9 => 0xffff0101ffff01010003000303030303ffffffff000000fffcfcfcfcfffffcfcfc00a800fc00a800fffffefcfffffefcffff0202ffff0202fffeffaafffeffaa
  | 3, 10 => 0xaaaaa8a8aaaaa8a8aaffaaaaaaffaaaa55555555ffff000000000000aaaaffffffff0000fffffcfc5500555555005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x50000f30084c0060500848c020008984000033028181e60d07010c1a0c059828020030481c0c60803818c0a0401980802003
  | 4, 0, 0 => 0x68200e0041281418004028481e03406814480f411814000f4068880e00406884000f4068803e0f406878000f406874000f4068700e1240d8680e0040681c00194068600e0040b81c00034068142c154
  | 4, 0, 1 => 0x68146c0f4068001e3540683868334190001e0340001402003188700e004068c01e114068005e0f4170001e034068080e1240681c5a2c4158140e2a406828240f406814522840689c0e0040681c24264
  | 4, 0, 2 => 0x6870880f4068700e434069080e00420814803f406808000f40681c7c2c40687c1e2c402830003d4068f00e004068380e004068001e2640681408334068ec1e114068e8000f41c8140e3841b84c000f4
  | 4, 0, 3 => 0x188703e0f42880426504068707c0f4158700e4f40681c004e4268001e034260001e4b42501424494250009211406870903441290026124068683e0f40391c58034069180e00412900004540681c162c4
  | 4, 0, 4 => 0x68140e5d40281c005c40681c005b40681c005a4069640e00406870160f40681c0058405100003d42b8340e0b40684cac0f4068080e554068481e2c42a0700e0040694c0e0040684000524038008a034
  | 4, 0, 5 => 0x69ac0e1240681c006a4028a4d20343401c0067420814cc4f4328001e0342b814ac0f4068001e6440681c7c1140698c0e004068001e62430814c00040681cbe00428814025e428850a00f40e01c3e034
  | 4, 0, 6 => 0xe01c2403406870ac0f4069cc000f4118700e004038003203406838240f40681c0072420900260043881c00034069c00e0040681c006f4098001e034068140e6e4069b40e00412900002c40681c006c4
  | 4, 0, 7 => 0x68140e7d406814160f43e1ec1e034129e8800043c870000f4068140e7840401c000340003420003028dc000f4068700077415814ec0f4069d40e004068147c0f40380058034000500e003069d00e004
  | 4, 0, 8 => 0x6a0c0e0040681c601940281c3e0340681cac11406a080e00406a04000f402858a0034129f018004288080250412814008043f8001e03412828180042b828000f4068001e7e4069ac000f40690c1e2c4
  | 4, 0, 9 => 0x6a30000f40681d1626406a280e0040701c0003406871120f40681d1000406a1c000f4028001e864158140e854128148012406a100e0040e0001e0340681c602c40685c000f411814520f40684c760f4
  | 4, 0, 10 => 0x3c814000f406870760f4069b4240f428814020040681d1e00406a380e0040382c580342101c00034010001e034128b88000406a340e00406814ac0f42504c00494068840e004068800e1f4068740e004
  | 4, 0, 11 => 0x68e80e00403800b40343ca580e00406830002c40681c0035428834d69540e0012803412a4c800040681d241140681c002f402900243d420000223d425014ac0f4289080e3840281c0c9140681c00904
  | 4, 0, 12 => 0x6814600f4068140e9840382c220342b8500e004068700e4440681d2e114068080e00428814700f42b868000f406815120f44981c000340681c3e2c425070004940681c002640681c761141281402004
  | 4, 0, 13 => 0x128154000402804003d4158140e0640681d3e004188700e1f406a78000f4068700e3e406a74200042681c0003406a700e00412a6c26004068140e04403800de03406a680e004068680e1f406a64000f4
  | 4, 0, 14 => 0x98001e5c40681c006444101c000340681d480043c81c6e0040681c16354068200e12406a8c002c406a88000f412814181240681d42004068700e0b41283000114068200e7b40903c220340681c26564
  | 4, 0, 15 => 0x15814540f4068700e5641282880124068380e124129f0807b406820000f4068380e7b40681cba2c40281c02004068001e2c406a940e00406870240f40d868000f40401c9e914068001e1942b8140e564
  | 4, 1, 0 => 0x12900002640681c263b40a01c004b454aa0260040501c24034208141800418870000f4028001ea7412870800040e04c000343c8700e0043401c00a642004c003d4069080e1242882802504068140e3e4
  | 4, 1, 1 => 0x68700e894038004c0340682c1e2c406870860f40681cba11406908000f40281c008641280880004158200e4f4038006a0344b01c00a74068f0000f40e01c000343c828000f406838000f4118140e294
  | 4, 1, 2 => 0x98481e034068700e3b40683890344069b40e12402801560f42a070000f4001141e03406aa80e004158709e0f40293c1e9140101c00034068140e5642082880004050001e034250140028406a300e004
  | 4, 1, 3 => 0x12aa026004028001eaf4549301800401100003d40e07c1e034340340e0b40681490044028d066034250140e564068140eae4028001e5c406ab40e00406964000f412830260040681d2426406ab00e004
  | 4, 1, 4 => 0x12814c000403800c80342b8680e00404acd64064069b4000f4068001e6a40681c200040682c1e114042cd640644b01c005c40401c2403406ac4000f40681d60004068705269412900006440384858034
  | 4, 1, 5 => 0x6a780e00406814f00f4069d4000f4068140eb4412900241140003c5803406a640e004068140e92406870180040e0481e03411870000f420814803440501c004b4000140e06328840a0034388001e034
  | 4, 1, 6 => 0x158150a0f4000340a04306adc0e004038dc005c40281c160345482880004068140e9742a2580e0041285c800040681c00b6409800a40340287c1e034069581e114208156a34428804a0114
  | 5, 0, 0 => 0x681c00112929448013280f541ac00281c00abf068140e005068140e005f29441a055e83d41a9d028481ea2502900000f5128340abc00281426000780d41a070594058a0d02aec1eba53c8140e0007a8348407280015720d5c0001eab359000b4035
  | 5, 0, 1 => 0x501ca00001a8340a07628014000d038003280d620140e005288340ac307a9444a1c2014144a790384c00a510e04ca0035128140e0025a944f21c0394141a0503848a4a05038018403560834f40007a8340a070012d41a02038007aa513401ca0a65
  | 5, 0, 2 => 0x28aa55013282b3c0a072000159c0d028001ea0d3f81c00cd506ad45c07002834ca070000d4a20d03940fca250681c0064528834d607282835980a03801596ca02b24a0a00068700e124068700e0024a9441a056425558e0d0281c00ac606814000f5
  | 5, 0, 3 => 0x281c002c01a8000a120780d0a2140394096a51068140ed45129280a070028340abb0003d40000078440684a068140e0050008c0a0007a14438d30780d41a05038a466ad206870a00f502b440e0001a835a005038014000d0380058851069b4bc0f5
  | 5, 0, 4 => 0x68140e006f283566b24b845400dd0281ca08510681db850506b6cca070028001a08038011b40d0e1401ea5112900a02650681c1600162834385007b654a20d0e01db0ab96b8700e505000940a0c0020140e0001b5941ad50281c00a5106aec1e115
  | 5, 0, 5 => 0x681566b24c28140e0001b955c80d0380022a250384c00035288700e5001a984a805038014ae790281c00a00069f0f60f428814805e1ea945c80571b894a279051401eae10681ca02c506815c00700295c28b35900141a055a8001ea050003c06df5
  | 5, 0, 6 => 0x778340a07772b041a000784540a07003b406a5106bb1a60f500034fe0007a0340a480003d5cc0d028481ea0d75814000f5288340eea2828340a0007ba54a20d3581c00a0d02801d00f5208140e40002945ce072800d5cc0d0003c22ae4068140e125
  | 5, 0, 7 => 0x2889404402828953a0520001580b35900006af80394022035158140e401a28340a07003dd41a1c03941eca0d02858a0f55068140ef40028343807283cd41a0a038001ea510681ca0f25000340a162823041a050903d41a0709bc400a5106815e00f5
  | 5, 0, 8 => 0x5c834000f08ab2c1a0503801590070004406a0d0281df4005288350e072829441a422803d45605039ec06a05038a400035068140e001ea8340ee30980141a820281c00a41068140e34506b6c0e130028941a730380144a0700044ceaf90281c00035
  | 5, 0, 9 => 0x288700e0001a94414500780d4a22502bf0a0a250681c24115068140e507da8340a48200d1552250290000a0006870000f4000140e0053a0ac0a070900d456070004406a51039404c0355c8340a1207a814a00f01bcd40ac80384806a0d028001e525
  | 5, 0, 10 => 0x68700e0034ac041a0503801426500780d74a0d4eaa026005658340abc0028340e5008c0141a07001141eaff068140e505069b40e505d28700a000780d4560559ac80ca0006b9c000f47f0140e5e01a834f407003d541a0728045b2ac1068140efd5
  | 5, 0, 11 => 0x288140f0a01a8340ac90abd541a7c039ec06a0d848140e0051c8340a0728281610070000d60e0d0281c00b06068140e00506815910507a8940a400004541ac00394174a0d042cd647b506c100a07002bf81a0503c0d4a20d02c081ea4102ad40e005
  | 5, 0, 12 => 0x2b894f807002814000f3480d4a2050385406a00068380e004068140e1287ac384a05200014a8050390000a51068700f0d52b894140700295c1a0a0380141a9b0384c00a0d042cd64125288080e5001a8340e130903d41a050380218a0d02c2c000f5
  | 5, 0, 13 => 0x68700e1f07a94627120780d41a1c0397974a0d0281c68335720340a0007abe01a1c0394141a6d0394000a0d0281c760f506bb00a0007a9441a1c03c454a2502283c06a4a0281c003d5000941440002034f81c0003d400790501c0080d0281c01105
  | 5, 0, 14 => 0x7f8340a0700283580072800140a000780e30b17068140e0050394058035d29440b0d0780d41a05242d468a0d4e8280e0051281480001a28140e0001c59426500003c06ac11281480005029200e3401a8362a0503801552050380006a0d0e451a60f5
  | 5, 0, 15 => 0x6814000f33a8140e5001c7141a058d81c00a0d0281e34005288340a072b28340e0008bd54a24203b899aa5102c441e03528834a00f2d28ac1a1c0380141a7f03b8c00a511283026505288355807282c641a050003d41a1c6401c00a250685c0e005
  | 5, 1, 0 => 0x3484070020340e0c000455520d0501c00a0d0e1300e005068163c070028340b1d038015de050384806a0d3281c800051c8340a070028340a07500014a2052803cb8a0d0e01c00035068140e127aa814bc0f01ae9456320380006aef0380022035
  | 5, 1, 1 => 0x2880880501ea8340a070048541a050394240a2b028001e035068700e002f2835ae1c038014a2056983c06a0859ac89e915690340a5007a83438077880140a070025006a0d0281c011f5128140e006fa81590000780d41a050383024a000681c162c4
  | 5, 1, 2 => 0x1281481245d28340a075e0014a20503c8c06ae60281c00035910140e0001a9444aa80994141a051483cd2a0d0e01da61f528835265007a81ca0001600d4000a03800068515493018505128340a1207a834401c0003d5c20d0394022a25068001e115
  | 5, 1, 3 => 0x68164e0778a83550050384940a079300006a0d5401c001151281c8013002944bc0f0880d41a1c829401ea0d0281c00cd502800bc0f01a815e2000780d41a820394174a510681cbc2c5608140e0001abbc1a058283d4a20d0e4941ea5112900a0645
  | 5, 1, 4 => 0x2a0140e600028940b2b200014a20d03840a0a0d3881c000f560834140700283438008903d41a1c8a01c00a4a0281c0049528a580e502e28000a0727a452540d0281c00a0d02ca40e0057c0340a078529444a050617941a050380250a5106ac4a00f5
  | 5, 1, 5 => 0x68700e1207a8343805038014560d028a41ea2b0281c807b5208340a660028000a07002ad0a20d369401eaef068700e0050003438004a20340a07004b94a20d0e3c584ad70281e5b165960340a5007a8000e002280d038500780d74a51069401e6a5
  | 5, 1, 6 => 0x681c000f1628ac0a07200494a2072819006ab9068280e0051581c800008a8000e130900d0940d028481ea41068140e7b528834a00f37a9281a000784541a075e4c400a51128148130528815c40f66a894805008ae94a2072818806a0d0281c012f5
  | 5, 1, 7 => 0x690966b20929500a070029d40e130000dbea2b068140ee859a0340a0007a8e40a072f00d4000503800b88ef028001e035208340a070929444a05204cd41a050003deab32068140e0050684c520007a9041a07000454a20d381401ea000681c005a4
  | 5, 1, 8 => 0x6816700007a9441a1c061414ae0d098001eb370681ca062528bbc38e207a894f205038014f20d0281c00a0503cd8000350e140000f01a8340a0c0003d66a0d099401eaff069ac0e50528894e640282b041a82649414a20a0394096a0d5a81c26005
  | 5, 1, 9 => 0x68140e009da8340a073304941a059d01c00a0d039980011506814140007a834380007b094a20d368001ea512803c58035001e4260007a0001a930380104a052014024a2520140001159c8140e0001a834f807201ed41a05038004ca0d0e49c0e505
  | 5, 1, 10 => 0x5cb5c0a0796acf81a050380141a0709800a4acf06814000f50003562070020340a070f83d4a20d02bc67aa0d54014000f502c9ca00f01a8353a130003d428b35900096a0d0284a780f506ae00e0007a8341c07000cd4a20d3a9401eae6068164a0f5
  | 5, 1, 11 => 0x1281480003da8343800078b140a48039ec06a0d015040e505289cc0e5001a9441a05a003d4000d0382c2285102900003d52b8340e0016283438c90003d4820d1701c00a0d010140e005068140e7b19ab681a1c039794a20d0281e7eadd602cd64505
  | 5, 1, 12 => 0x2401c001101a9441a6b03c4952cb3590014ea0da2870a00f572034ca07002d101a1c038014a20503cb406a0d0e01c80005068140e1219a8ac6407200016860d028001ea0d5181c001150681c003308abf80a072800d4a20d0e5081ea5112828805e5
  | 5, 1, 13 => 0x68140e00a4a9441a07850b14a20d411401ea0d0281c014856d014bc0f01a8340a562803d4820d1901c00b470681ca0265128148000092834f4070003d4000d3681c008052401c240352b8940a0c00294570500780d68c0d0281ca0a0503849d0035
  | 5, 1, 14 => 0x6a740a0c0028ac0a070012d688050003c06a4106814000f5288354407282ae594050380141a20028001ea2b042cd644f515814800007a94426502900d41a9d0380058a0d0e34c1eba5068140ef10028001a07001bd000130003c068050003c074a5
  | 5, 1, 15 => 0x68140e00a729441a1c03c914a20d0281e9aa2b06814680f5641940e0001a8340a0007cf54f2070980006a0d898700e0050281c000325a945de05a603d4a20da581ca0a51779080ee25910140e400028940adb0380141a056d81c00a0d0e4503e0f5
  | 5, 2, 0 => 0x6d440a070029440e372817141a1c0287c1ea0d028a8000f5289ac0e5001ab981a130003d41a1c0d0001ea0d0281c00285068700e505d28340a07a800141a320399800ae40681c26005288369e072829441a1c0387d4a27a2803c06a515482880505
  | 5, 2, 1 => 0x68b80e0019a8340a560003d5a0050380006a0d02998000f589814000f01abe01a50078b140007000b00682b250140e0050687000d307a834d607004a15820d098001eaa90681418005288280e5e01a83438290003d5820d0281ea4a5103940fc035
  | 5, 2, 2 => 0x2b834380007ab2c4a052000141a0503d5000a250681c00455069f00e0025a9205c070000d44a05200007aa0d028481e495128148000a9ab740a07284594820d0281c7ea4a0281c0003528816480f01acd41a1c2803d4000d0903c2280d0003c92115
  | 5, 2, 3 => 0x69200e001aa944361a039415520d4e84c00a254d8140e0050681ca0265d28ac0e130000d41a9b0281c00a0d0e01ca0005308340a070029441a1c03bc141a05038481eab90684c000f56401c260001a83438480380141a05005541ea5106b4c1e2c5
  | 5, 2, 4 => 0x6816ae07002834e6c8038014009d098000680d02d580e1252a0340a0007a80170070000d00a480003c06a0dab01c00115028001e0374a8353a1c0003d5820d0380058a0d028001e33506828a00f5d29441a1c8503d4a20d0e9401ea250681c26125
  | 5, 2, 5 => 0x68140e290928340e50000994a20d0401ca0a0d0101ca0ba50281c00031eaae41a07000b141a071480022a51128141850506816b00700283598050003d44a052004c00ac10687192505288340a07a928001a82038010a20d3d01c2aa0d0e01c00525
  | 5, 2, 6 => 0x68b80e0007a9041a05240d141a070904406a003d01c0003400070000f01a56c0a070000d41b5a0281c00b47068140e505068140e155d283414500003d66a0d0394022ae4069fc0e00528835800792ab2c0a070000d4a20d0d34c1eb590281c00035
  | 5, 2, 7 => 0x6583414070028004a400004501a0a038007aa0d0e014240f5068140e00b0295c4a050384966e0d2803c22a0d0399abe00506870000f08aae5ba05039414ae250380022a2502900003f5068140f5e0029441a1c0384941a0503d7400a0d0281c255c5
  | 5, 2, 8 => 0x288001e1101a8340a481483d41a050003c58ac00394006ba506b200e003f2d901a050003d44b630290000a41158140e4f587034380007a834d6c80380141a32038001ea0db10140e0052b9300e0c002834380007a516c20d0281cbca001281480124
  | 5, 2, 9 => 0x60834380007a9441a070a84541a056438c00a51068200e005042cd641201a8340a0762c5941a070604c00ae606870000f5288940a0c0028340a075dae941a05b281ddaa51028481e0357781c260001a835d81c0380141a020394000a0d0384c00f55
  | 5, 2, 10 => 0x158342e07002aa41a050384941a07000462ca0d0384c005c577834e607002aa41a07000454005102804a0800068780e00412834260007a8340a4803ba144ac60281c00a0d02aeece0f528834a02f07a95cf8070000d41a1c000d01ea0db30140e005
  | 5, 2, 11 => 0x288700ed301ab481a1c0394140a070000d22ab906870000f506816d2070029e40e400980141a0503c1650a0d0380058a65608340ac90aa8340b560003d40a07000fc06a0d0281ed0ba50681400ed07a8340a070945945605039989eaf80681c862c5
  | 5, 2, 12 => 0x6870a01f07a8ac0a070037d41a0503802d4a2b06814f60f506814520007ad8c0a070000d41a05280ec1ea5106b000e5e5068680a0007a8340a481a0cd40005038480680d5401c26005000340a5607a3e01a50078454a237099401ea0d0281d76005
  | 5, 2, 13 => 0x118340a0007a8140e5001db14560d028481eb3506814a00f506872480f5d28340e0b088b144a055a81c00a250681c002c515834000f08a9441a0e0394141a1c0013c1ea00068702600406816ce5007a9441a500789940b6b0380006a0002acd64064
  | 5, 2, 14 => 0x1290026505d29441aec03b4d5cc0d0281c24a1b06870000f502b24a0037aa8941a05060014ae25028001eae60681c00115068140f6d002bf81a052f03d4000d0501c2480d028481e0352881418501ea9441a1c0003d5976302900a0a0d0003c22035
  | 5, 2, 15 => 0x288340b0a07a9280a5024ae94820d0384c00a0d02c20000f5069b40e0007ab2d9405038015de7f0380006ab9068140ec551581c8013002dbc1a05038016dc0d028001ea003c814000f4288340a077828140ebc0000d4940d098001ea0d0e001c40f5
  | 5, 3, 0 => 0x28835700796a8340ae0038d14a225201408aa0d0281cc0005000b80e0001a03438000f83d4a20d2101ca0a0d02921780052baa00a070028340a07b92e94a20d011401ea05038025003506a740a0007a836e2070003d41b70028001ea68068140e005
  | 5, 3, 1 => 0x288340a0762a8948013280014000d038c02280d2681c000f50003438070021444a0a200014a2258990224a51069180e5050692080130029441a0e038014a20d0e4c01ea2506a7426005288340a1507a8941ab8038016e60d0e0001ea0d0281c00525
  | 5, 3, 2 => 0x25014a00024add41a050003d4000d038006a80d2803c58ba50681ccc130029441a1c9983d438050380006a05ba01c0003506814000f8b28340a481a03d4a20d359781ea001901c000340281c80001eaaa41a050003d4a225029021aa0d35c9c0e505
  | 5, 3, 3 => 0x28934a00f01a95c8205038014a24c2803c96aa9540140e00512834f4070028941a1c0003d456050393c1ea2b068c8000f5068140e0053a8340a5007c7141a072004822a00038dc26004288340b7607a9441a820397944a052017974a512514092115
  | 5, 3, 4 => 0x6940000f1628001a0a0003d01aec0281c00a0d0384c003352883420502929440e502280d41a7c0e01c00a540281c000f53c8140e0001a8140e003480d4000d038004c80d02acd649752a25966b20028340a07005e141a0503802eea0d0e140240f5
  | 5, 3, 5 => 0x3c83414070028340e0008a994f8050003c06a5105100a03d57c0340e5e162c641a050380141a0503802f4ac106814000f51281480002f29441a0503de55cc0d028001eb2206814000f506872280769a8340a0796ae9490070980006a0d02d30000f5
  | 5, 3, 6 => 0x34004507a036ad7c038014a20503b4c06a4a06870000f506870001207a8140e40002455720d028001ea2506814cc0050003404070021441a0503ded41a1c001ec1ea510681ca05b5128140e0033a9440a078880d4a20d03940b4a253c8280e005
  | 5, 3, 7 => 0x730340b3307a8001a130903d01a130003c92a5103c2858035be8340a0700295c98070003d4a20d0e01e4aa0d0281c689157f8340a5e07a9441a63039414a20d0397ca0a0d0281c5269506b000e008b28941a050384941a200e01c00a510681e5a115
  | 5, 3, 8 => 0x340a3419a1440b250780d41a050384896a0006814760f4001300e0025a0340e000892d41a0859ac800a1b06814000f5128280e0001a9441a05b903d41a05200481ea2b02b6c0e00515834140700283480000784541a0503b5174a51069401e645
  | 5, 3, 9 => 0xc00340a072828001a07090b10560d0281c52a0dab01c26005bf8140e0001a9444a40280b141b39028001ea510681ca06c50e01ca0035d28000a481a00d01a6b0394000a0d0e01c0112500034381f07a0340a07005f941a05038021ea513401ca0675
  | 5, 3, 10 => 0x681c004501a9440af16100d41a07098a400a0d0281f0600572034e60700295c0a000792541a080380122a0d02e080e0050685c900700281c00111600d4940d0281c24a25068b80e00502802240f01a94426500780d41a050380302a4a0681c00115
  | 5, 3, 11 => 0x681c261201ae141a052f03d41a05241ec1ea0d02b800e125128140e0c002ae41ac00380141a050383000b350681c2650506b800e0008a8140e120780d44a0d1901c00a2b4d8140e005038001e1101a88c0a070003d41a050380308a0d02b800e7b5
  | 5, 3, 12 => 0x2881ca02c01a8340a00079dd400252004c0080d0281c005c5069f00e7b07a8340a480903d400510a01ca080d02849d00f506920000f08a8941a050003d4a20d02cb41ea0d0e04c000f52b8940e1300295c1a070980170c0d0281c00a0d604ac0e505
  | 5, 3, 13 => 0x1280a0024a0340e00088f54f2070604c00a0d0281c01895068150a0007a8001a07001910a20d0e140eeb441281480005068140f880029441a75039415cc0d0281e4aa790281c80005069b40a0007abe01a07850b141b870281c00a0d0e01c00c25
  | 5, 3, 14 => 0x289e4385007a9e41a130003d40a0007b0806a0d028001e4b5288340e130aa834000f08949552572601c00a00288342050400034e20007a0955005038017140d0281c00a3902acd64385068140e121ea8340a070b1414a2051b9401ea0d4d9f00e005
  | 5, 3, 15 => 0x28894140c282944ae0a2803d41a07098022ca570380022035548340e13002e381a052803d41a0503e3650b370681ca02c5068700e001628001a1c0903d01a1c0003c92a0d0281c018c53c81c26002e28343807648014a2253d100a0a0d0281f16005
  | 5, 4, 0 => 0x4e81c001101a83440050380141a0503e4000a0d0281c018f5069205c0007a8ac0a072000141a1c03b4d74a05648001e035129280a0007a9281a050003d4a2250290248a00068001e2c4068700e0007a9444a052820140a070000ec0a570281c24035
  | 5, 4, 1 => 0xc90340a0700283438050387d41a05038a800a0d0281cf6915128149040002834381a038014a21c2803c06a0d098001e035068140e009ea8340ae00003d4560d098001ea39069080e5050690966b20029441a0503e4553a050384806a41068140e005
  | 5, 4, 2 => 0x68001e1133a8001a130014926a0d0e01ca0a0d0380092115000340a1f07a0340a072b00141a057a0001ea0d0281ccc005158340e000ca8340a07092454a20d4201ca0a0d0380022915670140e0001a89414072000141a1c038a400a51069aea7285
  | 5, 4, 3 => 0x28835185007a8340e001600d41a0503849bea0d0380022df506815f40007a8ac0ab5038014560d0380058a510681da62c5ac8340a0007a81452000780d4ae0d0e01c00a000281c6e00406814000f1ea8340a009e03d44a0d0292068a0d0281c24495
  | 5, 4, 4 => 0x68140ebc092bac0a070000d41a075e00022a0503801d003506a743807002800ae0a038010560d0401c00a57028001e0350681546070028340e40001154000d0390c58800068140e0b4288343a0728295c56050003d4007c039ec06800069e8000f4
  | 5, 4, 5 => 0x28834390d07a94484072800d4000d0b81c0080dca0140e00506817260700294404500780d41a059481c24a9d028001e0357c0340f0a08a9441a8d0394141a072004c24a0d660140e00528928265024abe01a07000b141a1c0003cd2a252a0140e005
  | 5, 4, 6 => 0x6815a2070028340a0007a454a279029401ea0d0e0140e12506814003f07a83438070004541a1c2f03d74a510681d1e505000700e0001a0346407002454ae0d3e0001ea0d4e84c000350281c005201a83414480380170a0d0281e04a51068680ed35
  | 5, 4, 7 => 0x68200a07002814000f4a00d41a1c0380068a0d028001edf528900a0111ea8340b6b0003d41a1c260001ea050003c22035b18340a0007a83438000780d41a052401c52a0006814240f415834380007a8340b950380141a1c0380128a510681ca0905
  | 5, 4, 8 => 0x340a072b203480130003d4f207098001ea513ca580e50502800680f01a95c98070012d41a050065c1ea5106830a02c506815780007a94438504a00d41a0503801caa0d02e58a00f5128340e130028340e00088994a20d0384e5aa0d0e000bc0f5
  | 5, 4, 9 => 0x59ac8001901a8340a070066d6582502900a0a0d0e01c004f50681734070029441a07280994820d0b81c00a0d0281c0199525014000f24a8340a07006614000d170001e80d0281c520050681c260025a9444a05009416540d028001ea0d0d0140e005
  | 5, 4, 10 => 0x681738070028340e40000b14a2570d1401eb6e068140e005001e40a070021281a070980166e0d029401ea000a2cd640040d834380700283438050003d4000d190001e8250281c24035068140e1201a8340a070057144a070004406a5125070a0495
  | 5, 4, 11 => 0x68140e00cf28140e0001df941b9d0281c00a512b8500e505068700e000fa835c0070980140e000880c96a0859ac80003506815b6070928941a0a038494a20d0101ca0a07098001e0353c8140e0c002836e0050380141adb0380022a25069f00e7b5
  | 5, 4, 12 => 0x281c0003c0add41a050380144a7c0290000a0d028001f1852883534072828340a07006855520d0281c00a2b0281c9e9151281414400028340a070068141a48098001ea0d070140e0053c8140e002e2cb00a072800d41b9f0281c00a7906814000f5
  | 5, 4, 13 => 0x288353a10282835360700045668050380006a0d02e940e005158140e0c0028340e120784541a05d201c00a25068700e005d18340a0700283744050380141ab3590c032a0d0384c003d5288953613282835c01e0380141a2e0380006a0d4e90026005
  | 5, 4, 14 => 0x6814900c0028340a07a90014000d368001e85102804a03d512814000f01ad101a1c0003d41a1c200001ea0d028481e335288340ef016295c0e130000d41a05038034ea0d0281c162c5069200e001628174c070000d41a9b0281c24a050383000035
  | 5, 4, 15 => 0x12834140007a8343807001ed4a20d5194058a5106a88a00f5069f00e0c002a740e130000d41a0503c9800a41128148000515aa00a070028340a07002014a2250614022a250681c0026500036e20007a03508b3590014d00d0380058a050501c00035
  | 5, 5, 0 => 0x159280a0007a8340e130024540a003d83c06b7f06814000f5000340a071820001a070011501a050003c50a0d0281c01a9525034380700283438070004941a05d401c00a0002900003d4a38340e5008a944f2071b94141a056d8001ea570281c003d5
  | 5, 5, 1 => 0x208140e0001aae41a070018944a050390024a0d0281c8012506a7426002928940e400004541a05001d81ea51099401e5c57c0340e5037a9280a000780d41a000784458a05000481e0350681c260024a80056052783d04a0d0101c00a1c038001e035
  | 5, 5, 2 => 0x1c241101a15c0a070024540a073300006a0d03800ce2c50281c240348a9440a07009414a20d2803c58a41068280e0052886c345007a8ac0a071a00d4000d0e01c3e80d4d814000f50d8340a070028340e130037d41a1c240001ea002a014000f4
  | 5, 5, 3 => 0x68156a070928140e1201b7d41a052419800a0d5a81c001150380022036fa8340a072b03d41a05148481ea050003c063d5d50340a0700283452000784541a0e2401c00a570281c00495068140e0053281566b20324541a05240d006a0d02d60000f5
  | 5, 5, 4 => 0x340340e0008a834da05038014000d098001e80d028001f4a5b78340a070929500a070000d41a0503800eea0d0281c01ac50281c003301a95c1a050903d41a1c0384c00a0d0281c01ab50015c980007a15c1a00078454000d028a4d280d1701c80005
  | 5, 5, 5 => 0x353a00078454000709800b880d0281d0a005
  | 6, 0, 0 => 0x288340a07286b5800790681c26005000340a070012d4a20d0394022df6659441a052803d8a241068140e006ac9441a052803d81a050394000df62895c1a1c0394181a050394250ba6005101a050003d4000d02900000f5288340a50078f58a20d6401ca02c60681566b20029d8a20d0281e142c6
  | 6, 0, 1 => 0x12834f8050380180051069e8a00f528d6c1a052803d800c7068140e005128340a0a0380181a9d0281c000f6288340ac82f03d80051068140f035288340ac87883d8000d641940e005778340a0771801972050394006ba6288340e501600d81a0559ac8017862883484b3590019fc0d0281cbced6
  | 6, 0, 2 => 0x68700a07282e9800513f81ca00352881490072800d8a20d03af0a0116608140e500000d80051068280e5e5288340a5e0780d81a059381ca00360681566b296ae98a20d4e8700e506001441a07281f94a257029401e036288340a07280cd81a0503af0a0006001441a6b039414a20d03900a0456
  | 6, 0, 3 => 0x659441a93039418a20d0281c810d67c1441a07280b19dfb10281ca0036288340e5008b358a20d0281ca1b06288941a0503ebd81a072004ca0006d71441a05039418000d89814000f5731441a0503979800000681c002c4068140e5000335982510394022036288362607204498a22502900a0006
  | 6, 0, 4 => 0x68140e402f2e9972050394000036288348407283358a29d029401e03606814a00f5d3d58a20d0281ca1b26288340e50940458000d240b80e00528bbc1a132803d8a20d02bc4bc0f6068140e50004a18000503b2400035288340a07330018a2250681591536001281a05038014005106816480f5
  | 6, 0, 5 => 0x340e130000d41a0559aca5a006d99441a050394181a056401c8000628b904a05201419b40d0281cbc036068140e00078458000d02b800e005288340a075d83d8002b0681c26005288353a132800d8a20503940a4036000140e000780d572510394022036068164edb039418000d6401c26005
  | 6, 0, 6 => 0x1a9d098010000006ae00e004208941a0503801a880d0281c00036870340a070003d8000d02920000f5288340a07000cd81ac059ac801166068140e0007a518000d0281c01b4528b901a0503c498a225069940e506288343807280458a20d59aca5a116068700a0728001800510e01ca0035
  | 6, 0, 7 => 0x340a0007ae94a20d3d01ca00362883438500780d81a0503900005e6000340a07004f14000d0380022675730340a070003d8a20d0281ca1b56288941a0503c95a1c51068700e506288340b95039418a2ef0681ca02c6288343807282518a20d0e320a00f62b8353a05038018a2052401c00036
  | 6, 0, 8 => 0x32c1a05038014004c59ac8004b506acd64000892d8a2ef06814bc0f6005641a05038014a20d0e130a00f628bbc1a057883d9cc51068700e506068140e0007edd8000d0281c003d5068140e001a03d8a20d03900bc11628814a00f0880d9820d0281c000f6db1441a05039418a36306814a00f6
  | 6, 0, 9 => 0x28eec0a072800d81b130281c00036288340a07286e98a20d0e140bc0f62881590078900d8a20d6b870a00f6288343807286dd8a20d0e3c4a00f628814a00f4a00d8a24259ac8bc036609441a1c0394181a0559ac8244b62883772052803d95257068140e0060003770052803d4a20d029401edf6
  | 6, 0, 10 => 0x731440a500780d800570281c00035bf81566b20000d9720d0281c000f628ef01a052803d84a050394006ba628b900a072800d8a20d0281e480360015c56050380144a0d0281c01126000001a7a038010000006870000f4288941a07099418015b068140e005288340e5008899a1c51029401e036
  | 6, 0, 11 => 0xd883484b3591418a20d602cd645060035c0a07284594a20d2004ca00f6289e40e132803d8a20d029401ecd628814a00fdb80d97251068700e5062895c98072812d8a2ef069fca00f6609440a500780d9520d4e8140e006288340a50cb83d8a20d02af0a00f6004381b2b2803d400ff068140e505
  | 6, 0, 12 => 0x28b900adb039418560d029200e006002740a070000d4a20d0384ca04b628b901a0a0394181a05038009e0f6288340a5007ca180039068140e5050681590480380181a0859ac800916001441a050903d4a20d028001e496003bc1a07098014a20dde814a00f628be44a050394180051068001e115
  | 6, 0, 13 => 0x128140e500000d8a2050394007be6288340a07a9ca180057069f00e0055c83580b35900197251029401e0360681490070000d98e510681c265062883439142803d8a24a029401e496068140ee3282e98a20d0281ea6cd6068140f2407ae981a056d81ca0ba6128341407282e98a20d0281c52506
  | 6, 0, 14 => 0x3566b2001894a24a0681c265062883438072838981a0503bc4a00060014428b3591414a21b068700e506778340ab3596fd8a20d0e014a00f6068140e0001ae98a2ef06870a00f6288941a070980181a0503801c40f6288940e500880d81ac095acd645066095c1a050380199651068140faf6
  | 6, 0, 15 => 0x6815b6072800184a0d0501ca0006608340ac92800d97257068140e006000001a05038490000d0281c004950681566b2c40019820d4e8140e006001441a132f03d40051068700ed3506ee00a072800d8a20d03900a02c60681656070003d8000d0281c00915288340b56038018a20d03bc4a0116
  | 6, 1, 0 => 0x28bbc0a078900d8a2ef02acd643862881ca0110192d8a20d0281e600f6288340a402f03d81a072803c22ba6000140e000880d41a059381c805062881c26500780d8a2790281c1850628836e005039418a20d6d81ca011628834392b0394181a0503b8ca00062883580b3590018a20d0281ca1c06
  | 6, 1, 1 => 0x340a07285b14a27906814a00f6288340a07286798a20d0281cbc4b6288140e5001df9a1c0d9581ca003606a6c0a07282e98000d0281c00df5b99441a1c039418a225069fc0e506288378405039418a20d0281ca1c16000340b6b0380158e0d0281d92506288340a071480198251068140e156
  | 6, 1, 2 => 0x28aa41a050394180a072800d75b46288940a0a201418aeb35900022036288340e000880d99651068140f2562881656500780d84a0d0281d92006289e40a07281719cc0d0281ca1b76288340a079983d9720d4e8140e006639441a05039798000d0281e80ba560b981a05039418010e0281c00035
  | 6, 1, 3 => 0x1441a072f0b1400c10281c00035288353a4009941aea51068140e506000340a075e0014a20d0e014000f628835947a039418a20d029401f1862895c4a05038019cc5106816220f6288340a07284598000d02b24a0f552b81566b20900d801bc068140e005288340a070900d8a20d0281ca1a16
  | 6, 1, 4 => 0x68140e500903d9720d0281c011660681ca000078458a24a068140e5e6000340e4009801572e6068140e506288340e13280f58000d0281c00cd5001444a05200015b40d0281c805e6720340ac803801800050380068035128340a070003db8651068140e506003bc1a7f038015de0d029200e006
  | 6, 1, 5 => 0x1a2e038010720d212cd6450606b280a07282e981a0559ac801c4628835360728045a880d0281c80006068165607284599fc0d0281ca0ed606a6c0a0728001a68510281ca0036000340a07004a1596510681c265065cae166b20000d8a2050394006f56288941a1c039418000dde8140e005
  | 6, 1, 6 => 0x288940a500780da885106870a00f628834f407201418a20d0e100a00f6288340e132f00d8a2570384ca0036288340a072869d8a205e281ca00366301566b20000d8a20d210140e506288ac1a052803d800b90281c0003528bbc1a42039418a205039781e036288140e0c2800d8a20d02b20a00f6
  | 6, 1, 7 => 0x288340af12803d8560d59ac8001960681566b2092458a20d422cd64506289a01a07280b18a2050501ca0036288340a5007f1981ab359000229160003438050380159c0559ac80003606ce53a05038018a2a9068140e006731441a050394180051069b4a00f5000001a320380101a0559ac8f6916
  | 6, 1, 8 => 0x250340a070003d8a20d02b6ca00f62895c0a07280f581a0503800240f6288941a0a2803d81aca0281ca0006128140e40282e99960d0281d92506288340a07204918a29d0384ca0036d88340a072803d8000503c9006ba5288340a07282018a2250681ca026606c4c0a072000181a0503800f60f6
  | 6, 1, 9 => 0x1f166b23d80d4a20d02d40a00f6288340ac8a9ca180079068140e005e39441a052803d8a24a068700e506288340ac80003d8005102900a03d5659441a050397998251068157850628836261c2803d8ae25068140e006001441a4d2803d4a20d0281cbc3d65cb041a05038018a2cf0281ca0036
  | 6, 1, 10 => 0x288941a020394184a0d4e8140e006001fd66b20000d4a21c039401e0362895c0a072f00d9c8ef068140e006288940a40284499820d65015925061583410b35900180051068280e005288340a000780d800059581c00035000349007098014005106870bc0f5ddbbc1a05038018a22b06814000f6
  | 6, 1, 11 => 0x288340a075e495800f8068140e505288353a13281498a22503900a0116001440a079800d41a0559ac824cd6128140e40280018a20d02bc4000f62b8340a070012d8000d3e014000f50001ca01101ae941ab35900022cd6289280a500780d8a20d2803c222c6288340e132812581a052401c80006
  | 6, 1, 12 => 0x681566b2df94181a0503802a60f6000340ac80380140a072800dbeba65cacd64000880db0a0d02acd650262883536052803d8a20d0281e5b166001440a079980d55225068140e0062890966b22800d8a29d0281cbc0362886c1a05039418a20d0384ca0df628834ca07284a1972510681ca0626
  | 6, 1, 13 => 0x28f281a05039418a20d0384ca0cd60001ca0000880d44a0d0281c00116609440e132800d8a3c906814a00f6288340ebc099419c80d02c9c0e506000940a070000d4ae0d029401eba62883438072854d8a20de40140e506608340ac92014181a3259ac800916288340a079b1419720559ac824036
  | 6, 1, 14 => 0x288340a072f12581a05242d40e006d51441a05039418a2052854c1e036870941a050380181a0514940000f6288340e13284a18a20d02d60a00f62881566b28100d8000d0281de2005000001b7103801000510681e142c5b99441a05039418a20d03940ce2c6000140e500900d4000d0281c01c65
  | 6, 1, 15 => 0x68140e50292e980051068164a0f5e69441a050394181a05e601ca0ba6288340ee3e59418a2072804406df65c9440e132800d8000d02b6c0e00528bbc1a050003d80025068280e005068156a07280018a20d0281c801260281ca00001b7d81a9d029401eba6288340e40000458a2052803c063d6
  | 6, 2, 0 => 0x2895c1a50078458000d0e01ca0ba5000340b052803d44a0d0281c003460071c1a05038014ae0d02940000f6608941a050380181a0559acb7e006068200ab359001800000681490344288340a072f37d81aeb029200e00602b224e072800d8a20d0e140000f6068140e130003d8a20d0281ca1ce6
  | 6, 2, 1 => 0x1c81566b271335800510684ca00f528836c4052803d80000158140e4f4288340a5007d298a22502b2480506288340a07281dd801b10281ca0035608140ec92800d8000503800f603502acd652d01ae98017f068140e0052883438070994181a7c0281c0003628f3c1a0503941800512b930a00f5
  | 6, 2, 2 => 0x288340a072f3358a20d4e9401e116001440e1328171400052803c06ba528835d81c2803d8a2680681ca01165c8941a050380197251068140f2d606a740a500003d8a2ef0281dc4cd6609440a072f00d9aec059ac8a1166000340e00088b1400050380024035000340a008903d4ae4c59ac8004b6
  | 6, 2, 3 => 0x288340a072f4a1800002a0140e004000340e00078454a20d0281de32862883438076983d800ef068140e005068140e50001498a2bf068140e506288340a07282f98a22502900a00f6288941a055e1418005106815e2c25288340e40099798a205099401e036289e40a072803d8a2b359140b4036
  | 6, 2, 4 => 0x608340a07286d18000d4d8140e00500034380728001668ef068140e00628894f2070994181a050394175776288940a072812d8a2050394184036609441a7a2803d8a20d0281ca04b6288340407280f58000d0281c240f5068140e00079258a20d0394022526609441a0503c0d9720503b24a0036
  | 6, 2, 5 => 0x5cb5c0a072803d8a2056881ca003600014a0000780d4a20d680140e506288340b5603c49800510681ca02c528b3c0a072014199c5106814a00f628834fe072833581a0559ac824036208ac1a05038018a2250681ca0646128340a07922e98a20d0e01ca04965c9440a072f00d8a2c606814a00f6
  | 6, 2, 6 => 0x340a0007b09566b200044064b6288340a400003dba20d0281ca0ba6001444a05061414a2050394006d662883566b2e80458005177815c40f528835aa05039418a2050394058036001441a130003d4a225250140e5065c8340a07286d18a20d02aeca00f600144a00f0880d4a24a068140e506
  | 6, 2, 7 => 0x15c1a07000454a225068140f306128340e5008ae98a2050394006e56068140e008900d8a2e40681ca0116639441a05038018a2250384ca0036720340a072800181a0503bc60a506288340a070012d8a20d02b800e5062895c28b3591418560d0281ccc00628814a00f01b7d81a05ab6580e506
  | 6, 2, 8 => 0x288340a077a1419dfb106814a00f6001441a07000b14a20d0501ca00f6288340e137894181a0559ac8bdd260681566b20045998251069401e116288140e507680d80051069fca00f5288340a482803d8560559ac89e9160015c1a05038495cc51069401e1165cb5d80b359141800002b9300e004
  | 6, 2, 9 => 0x140e130000d4a20d0281ca03d6288350405039418000d4e81c0011528835b607099418a225069cc0e506acb041a0503801800510681e14115288940e500899d8a2f90281ca0036289281a05038018a2254e81480506068700a070003d8000d02b24000f5000340a07005294a225068140f336
  | 6, 2, 10 => 0x1441a1c2803d400c6068140e005128340a07280498a20d02b800e006128340e50000458a205038001e036158140e500000d8a20d029401e5265c9441a500784599651068140e5069a01566b20000d80ac80394000036001441a0503af54000d4e8140e1250681c265007ae9800250281c80005
  | 6, 2, 11 => 0x288340a07789798a307068140e506288940a402804581a0709940000f6000000e000880d0a20d8981e240f6288353aa8099418a20d02920000f6659441a055e1418a20d039408a0f6003381a05038014a21c029401e036068140e00079a58a20d0384c0003628aa44a052014181a4202acd64006
  | 6, 2, 12 => 0x68140e0c282e98a20d0281dc65e6871444a05201418a20d0281e220f6128340a07001ed8a257128280e50628bbc0a0771b898a20d4d81c26506288340a07000f58000d028a4000f5001440ab3590e141a7c0281c800060682166b2280018a20d0281e1a0f62881610072800d800000281c24034
  | 6, 2, 13 => 0x28aa40a072800d8005706814000f5000340ab3590c144a0d029401eba6001441a1c0003d41a0503b2400036128340a07000498a20d76014a00f6000001a7c039ed0a24a0281ca03d6004d41a052803d400511282880505000340ab5038014a20d02b22240f6068140e5e07ae9800050380006df5
  | 6, 2, 14 => 0x68140e50003d58a20d3f81dc6506068140e000780da325106814a00f6003041a05038494a20d0281ca09167f9441a0503941800c10681c0011528814a00f01c618a2570281c00036158340a070003d8000d758140e005288140e5001c598a20d0281da60f6000340a07003a1582511281480506
  | 6, 2, 15 => 0x28aa41a0a039418a20d0e1300e506068140e002f03d8a20d02c780e5065c83566b20018981a0503830a0006000353a050003d47251068140e50606aa00a07282e98a20d0281d405062883438072800d872ef02acd64e26288340a500799d8a20d0281e345060681498070003d9de050394000036
  | 6, 3, 0 => 0x128340a07000f59cc510281ca00360014414072800d40000068700e004288941a500784584a0d02940000f6288343807281798a2050394128036002e41a05038494000d0281c00525288940a072837d800b90681c00115288340a5eaa83d80051069080e505288340e0c280458a29d0281c00036
  | 6, 3, 1 => 0x2883550072804581a050390001126288940e4009941800b3590482203506aa00a07280018ae0559ac800916288340a07002458a205281781e0360001c265001ae94940d029401eba6658941a050380180ab359048069161c834feb3591419720d02acd65d36288340a075e14181a1c039401eba6
  | 6, 3, 2 => 0x2883566b2ea16980051039408a035609441a0a039418000d028001e9452883438508903d8a20d02bc41ec26288343914039418a24a0281ca04960690966b2282e98a2ef06816240f6000340a00078454a20d0e015a60f6288340a07284a18ae2b068140e006288340a070012580000028001e034
  | 6, 3, 3 => 0x289281a50078458560503900a0006001440a078680d41a9d0281c000360001c26500000d4940d02940000f6128340a07098018a20d0e0140e506003981a050003d400518981e24035288340ab3594b581a052803d75b46001441a1c282514a20d0281ca12e6158353a050380181a1c03940000f6
  | 6, 3, 4 => 0x288340a0c2803dafe57068140e0062881c265001b7da685106814a00f6001440a0728171400050397806ba5000340a070019d400510681ca05a5288340a07003358a20d039401e2c65c9441a0a039418000d02800680f5208340a4803801800c106814000f5000140e0001c614a80559ac800036
  | 6, 3, 5 => 0x68140e000880d84b63068140e00600144f2132803d41a7f59ac800cd6000941a05038494a3390281ca0036288340a0728099800250681c001152895c1a132803d8002b0281c000350003566b2000654a2253c8140e506288140f362800d800b906814000f5128340a07000fd81a0559ac8004b6
  | 6, 3, 6 => 0x288340e13281499820d02b200e006000340e130003d4a20d54014a00f6068140ec9200018a20d4e84ca00f6288340f0a088b18a21459ac8a04b62883570072803d8000503800bc035000340b2407ae94a2e40681591536000340a002783d4a20d02ce80e506288340a0a2803d8a20d0e1401ec26
  | 6, 3, 7 => 0xa21441a1c039418a20d0e01c805062883546072804581a050380068036288343850078b19820d0281c000362895c1a07280b18a20d0e324a00f6a20340a070003d8a20d010140e506068140e400003d81a052401c00336608ac1a05038018000d02801c40f50003410b3590014a33e068140e506
  | 6, 3, 8 => 0x288353a0506141a8851029401e036288140e5e01b3581a052803c92ba6001441a059803d4000d2803c22ba5288353a07280b180051099401e03528814a00f01d298a20d0281ca14965c8ac1a05038018a20d0281ca148628834f4072803d9720d02b200e0062895c4a05061418a2e4069940e506
  | 6, 3, 9 => 0x128340e13282e98a20d0281ea05061581566b20900d8a20d0281ca14e615acd64000880d8a2c83281ca0036288340a5007cf58000d0281c18005289e40e132800d8a20503940064b6e3b041a050380199763068140e506001441a059983d4560559ac8f6036004d01a05038014a20d0281e480f6
  | 6, 3, 10 => 0x289280a072800d8a20d2803c9211628b400a072800d8000d028280e005001440e501600d400003c81c2600428834d607284a1982510684ca00f628aa41a0506141b620d0281ca0cd6000941a050003d5cc510684ca00f6000340b3803801400570681c2600528834381a2803d8000559ac800a75
  | 6, 3, 11 => 0x681591272803d8a2254d8140e5066715c1a050380181a9d0281c80006288941b1303c4981a0559ac8010c6000355005038014a25706870a00f6069f166b23d80d8a2250681ca0456000353a07098014000d0281c253c506b0166b2282e981a052401c000f6288340a07788018a22502900a03d6
  | 6, 3, 12 => 0x1453a132800d40ab35900007166128340a072f2e981a1c029401eba628836ac07280458a2e4068140e5e6608340ac92803d8ae250281ca0ba6000340a003d83d4a20d4e870a00f628b91de0503b898a20d0281e600360681ca01101ae9972ef068140e006288941a0503c358a2a906a7426506
  | 6, 3, 13 => 0x158c966b20000d84a2b068140e006000ac0a07200014a20d66014a00f6288940a4009941800000384c00034609441a052f03d8004a06814000f5000340a000903d4000503800074a5000940a40282e94a20d0e01ca0526288340b57039419cc5106814bc0f628834e6c8039418000d0e01c000f5
  | 6, 3, 14 => 0x14438500780d5725106814bc0f62881590072f00d8002b068140e34528836b405039418a20d0e01ca00062b8340a48038018a2e4069fc0e5060003484b35900141a050390000116ac9440a072800d9720d02b24a00f6005100a070000d40041068140e005608359405038018a20503940063d6
  | 6, 3, 15 => 0x28834d6c8039418a205280001e036000340a073300141a9d029200e0062895c9807061418a20d0e1401e94606bad3a05038019fe0d0281ca1286001444a40280454a20d0501ca03d6548340a07282e98a20d0281ca1606288343850078458a2571281ca0116128340a0700179800513d01ca0035
  | 6, 4, 0 => 0x340a07000cd4a20d0384ca05c628bbc1a73039418a2a90681ca0116068140e000900d81a9d0281c00526288941a132803d81a0503800f60360001566b227a454a20d0383026506068140e40000d18a20d029401e2c6288359007281f9800510281e4803528896c60520141800000681c24114
  | 6, 4, 1 => 0x288340a292803d81a0564140000f628d8c0a072800d8000d0284c000f52883434052803d8000d660140e005288355007099418a2790390026506288340e501629980054068140e005288340b562803d800052401c000350001566b2002ad400050380006e95288340a507683d81a0559ac8012e6
  | 6, 4, 2 => 0x28db81a052803d800513c814a00f5288140ebc2800d8a24a0684ca00f606815e2500003d8a21b06870a00f6004dc1a07280454a22506814185062895c4a052803d8a20d0281eda50628834a00f0880d800c102b24a0035288941a07280b18005106870265052a01566b20029d8a20d0281e25286
  | 6, 4, 3 => 0x288349a072803d800250681c26005001441a1c039414a22506a7426506288340a07281498a20d4e814a00f628836e0052803d8a268068140e506288340a07204c18000d0281c002c5000001a050903d0000d028001e49528834da072803d80000068001e114001441a1c6983d4a2ef3f81ca0036
  | 6, 4, 4 => 0x69f00a070003d8002b068140e7b5000340a07148014560559ac8004b628aa55005039418a22506870a00f6001440e37099415de0d02940000f6ba9441a052803da8825068140e006288700a072800da8c0d02acd64506068140e130000d8a20559aca5a036288140e40280f58a2a906814a00f6
  | 6, 4, 5 => 0x68140e40001ed8000d0e014000f50015c4a0503801400fe068140e5e5000340a070900d4005106828a00f5288941a0503c918000d0380022035000ac1a05038494a2790281ca0036000ac1a0700045400510681ca026502acd64000192d8a20d0281ca1786158340a070024597251068140f026
  | 6, 4, 6 => 0x28836ad7c0394198e0d0281ca0ba6000340a00079a54a24a06870a00f6128340a480380180051068080e505069f166b20012d81a05039000012628894f20a039419ba0559ac8a11662b8340a07060018a20d0394022a66000004a052000123251068140e50600000f205038010a22502900a05e6
  | 6, 4, 7 => 0x288340e500892d8a20d042cd645062886c1a052803d8a2250501ca003628834380503b4d8000d029781eba5000ac1a32038014a20d201401e116288342650079258a2572601ca00f6000340a48038d1400a9068140e00528b901a050380181a056401c01286001441a502283d4a22b0281ca0036
  | 6, 4, 8 => 0x2895c0a50079258007c0281c000352881ca0111600d8a24a0681ca0116000340a4c0003d40122068140e005000001a0a038010000d028001e0350681566b2ae80181ab35904822036000ac1a050003d4005106815a60f5000340a07002514a20d0281ca17e606a75500503801800512601ca04b5
  | 6, 4, 9 => 0x288340a50079dd800511290026505288340a072817181a050397806ba6288941a052803d8a20d0e04ca00f62895c4a0709941800000681c004542b9f166b20000d8a2250281c18506288340a070614181a0559ac98b166068140e40098018a2072803c22036288340a07286118a20d039408a036
  | 6, 4, 10 => 0x288340a500792d8a20d2803c2252628aa4ae4c0394181a059381ca1286000340a072004971451068140e506000340e40000454005125014a04950001566b20900d4a20d03940223d6289e40e0c09941a88511281480506289e40a07201418a20d36814a00f6000001a070984900ab35900006916
  | 6, 4, 11 => 0x68140e290003d8a20d0281cbdc16289041a0503941afe2b068140e00628a740e500880d8a22b0281c805062889494052803d8a24a06814a00f6001441a50078b14a20d0e01ca00f62895c0e500880d8a2a90681c26506288343807280b18a20d0e1401e496289e40e13281718a2790684ca00f6
  | 6, 4, 12 => 0x28834a00f0899d800510684ca05252b8340a070003d8a20d0394092116000001a130003d0a20d0281ccc506288340a072f4598000d029200e125288941407201418003259ac800035000340a07093a14000d2401c001150003566b2180454a20d0e0680e506000340a48039ed4a20d099401e036
  | 7, 0, 0 => 0x1566b20000e30c002881566b28680d8a225778340a0728380001b1068140e505003041a0503b24a0c0028c4d66b28900d80000068140e003da9441a0559ac8a12e7006ec1a0559ac800c5106a740a0728149c000d02b224e0728300172510681c26506288941a0503943aae57158340ab359001c0000288140e5e01a800a20d02942a60f6
  | 7, 0, 1 => 0x2e4a20d0281cbcd7f2b8340ab359001c00b9068140ec92830000ab35917806ba6000340ab359000cec00288140e5001ae98005106814265007b1477657068140e507001441ab359140b4cce5c9441a0503941ca20d02acd640066b800000d029401eba5001441acc0281ca0c00609441a050397980000068140e00092ae40b2b59ac8a0037
  | 7, 0, 2 => 0x1a0503802a6b0e0681566b20000dc005159ac8bc1101b000a20d0281ca02c60001566b20017806c00288340a5007925800510281ca00001b0000051069401e115000001a05280001ea57778340ab359001c1a0559ac8001101b9441a059581c80507288340a072854c06f59288340ac803941c002b02acd640001b2e4a20559ac800037
  | 7, 0, 3 => 0x4d01a0559ac800c007781566b20000d8000d02b200e50003000000d0281c260052881566b22f00d9ae0028be41a05039418005106b0166b22832e4560d02acd64007000340a07282eb8cc002881566b2713358005106816ac07283510a225068140e507001441a0503941dac51068140e132800dc000d0281ca0035d3000a2250681c26506
  | 7, 0, 4 => 0x2895c1a0503830a0e00001444a052014140000289e40a07282800a225068140e5e6001441a1c029401edb10681566b228335c00512b8940a072830340ab35949006ba7001441a072804406c510681566b228539c000d0281ca00001b1444a0d898140e507001441a05038001ec5102acd64500192dc002b068140e50003000a20d6401ca0116
  | 7, 0, 5 => 0x144ae0d0281c00c00288340a07284598a225068140e505d3800a2a9068140e5060000172d70281ca0a510681566b29800dc1ab35914022035d3ae5de0d02acd64007288340ac80394250e5106ae166b228459d9c570681566b20038340b2b59ac800037000340ab35904a78c00288340b080394180000000340a0709200000000681c00114
  | 7, 0, 6 => 0x1441a052803c06c51128340a0728001c1a0559ac8a01201b83566b22800022037000001a0503941e6a00288340ac82803d8a20d4eaa00a07283800a20d4e8140e006288340a0720142a6e00a201566b20000d8a20d0281ca11207b800a2ef0681ca0116003bc1a050394000c0002acd640001d29800da02acd645e01b000a2b859ac8a0036
  | 7, 0, 7 => 0x340a072014174c00001440a070000d4a2ef068140e5066b800000006814000f41c8340ab3591419ae002881566b29200d8000006acd641208a800a20d02940bc0f6001441ad7029401ec00000340e13282e94005106815e25007b002260559ac8000360681566b2282ea2ce00288340a4c2803d800e6288340a072830000051068280e505
  | 7, 0, 8 => 0x2e41a059581ca0c002a0340ab35900180000288340a0786a800000d0384ca00050001566b20000dd2c00001441b1303c494a20d59ac8a0118b39441a05039401ec270681566b20004806f345c9441a0503941c0000288340e5022a801820d02cac0e5060681566b2001ec06e000681566b2005558a20d0281c8013283945c825068140e507
  | 7, 0, 9 => 0x4dc1ab35914022c00000340a070000d4005106ce40a072831441a0503940bc037288340ac86d81ca0e00000ac1a050380140000068159007002945de0559ac8bc037288340a07649401ee0028bbc1a052803d80000068140e5e5d2b39720d02acd64007001441a072014022c510681566b289335c000d0281c80500031441a056401ca0037
  | 7, 0, 10 => 0x510a20d029401ec00288340a402803d800f90681566b2003144ae0d0281ca00f700000a20d099401ea00068149007280018a2ef068159007283800a20559ac8240360014566b20004406c00001441a072f0454a20559ac8a00366b800000d0281c005e5000001ad70281c00a00288140e508900d8a2ef3facd645001b800000d029300e005
  | 7, 0, 11 => 0x1444a0d0281c00c000681566b20900d8000d59ac8001101b000560d02acd64126000ac1ab35900022c51128340a0a03941ca20d4e8140e5007b800a20d641940e50628bbc1a0503b8ca0e510681566b2285e1c560d02acd640048bae4a20d02acd6502700144f20d0384ca0c00288340a072812d8002b0681566b23db00000ef068140e005
  | 7, 0, 12 => 0x2883580b3591422ce51068140e5007a51c00510681c265001b144560559ac8a0037288340ab3594b4a0e5106815900720141ca20d0281ca00f08b8340ab35914096ba7001440a072803c06c39778340ab359141c005106b200e13283000000d02c9c0e505001440a076494006c00289281a05039418005106c4c0a5007b00000510681ca02c5
  | 7, 0, 13 => 0x1a050390000a00288340a07280f58002b068c966b2003001de0d59ac800116609441a05039401ee51068140e4028179c00510681ca01133b398a20d0281ca00f700000000d0384c00800003681a05039794a25706a740a07283800005106a7426505000340ab3590022cc00001441ab80394168851068140e5001bc38a20d0281ca00f7
  | 7, 0, 14 => 0x5c9441a05039401ee511581566b20000dca225068140e508938000051069e80e50500000a20d0e1401ea0028d6c1a0503941800510681590072f31441b130281ca003728aa4ae0d0281ca0e00659441a050394180051262cd645025b1441ab359140224b700564a20d0281ca0c00778340ab35904981a0559ac8a00025b8000144068140e005
  | 7, 0, 15 => 0x2b81566b22800d74f345c8340ab359001ca20d0281ca0e207bb04a257068140e507288340ab35943406e005c8340ab3590019725106b0166b22839441b1359aca24037001453a050394006cef0681566b200335c007c02acd640001b0000051068140f245001441a05280001ec00000362605038014a2a906a740a07283800a2570281ca0036
  | 7, 1, 0 => 0x288941a0503b24a0e5702acd64500000dca20d0281ca00001bae4a20d4e8140e50700438a2050394006c00003041a05649414005102acd652501b000a20d0281ca0df628bbc0ab35900006e0028bbc1a0503979800510281ca01101b2e4a257068140e507288340ab359620a0ec1288353a0503941c00000681490070028340ab35917806ba7
  | 7, 1, 1 => 0x2e4a2050394006d44288340a0720141c0051068140e509435fc560d02acd6400700000a20d0281c24a00001441a0700045400510681c80132830000ab3590022403628b901a056401ca0e51128340a072803dc005177834fe0728300182510281ca0036001441a0503af0a0c0028ef01a05039418a25759ac8a01101b8340ab359000bc037
  | 7, 1, 2 => 0x681566b2280019ae51128353a0503941ca2e4778340a07283800a279068140e506000340ab35900096c512b8941a0503941ca24a068140e5007b9441b130281c80507288340ab35917a2ce002883438050394199c5102acd645001b9441b394e8140e5070681566b22800122e00288340ab3594b5801850681566b22f31458c0559ac8a0037
  | 7, 1, 3 => 0x1441a056401c00c51068140e132803dc000d0281ca00f5d3000a225068280e506000340ab35900278c0006acd64000899d8a20d0281c8050003800000d5c2cd64005a20340ab35900006e51128340a0728045c0051128140e5001b000a22b068140e5065c94566b22804406e51548941a0503941ca257068140e5025bbbf620559ac8a0037
  | 7, 1, 4 => 0x353a050394174c00000340ab3590494000d02acd640048b000ae0d0281ca0ba60015c1a7c59ac800c00288353605039418a20d0281ca00f24b800a20d039401e116000001a7c0281c00a00288340e50088b18005106814a11207b144ae4c59ac8a04b70015c0ab35900006c510681566b29200dc00571581566b2003304a225068140e507
  | 7, 1, 5 => 0x9a1440ab35914006e00288940a0720141800510281c265001b000a20d4e81ca0116288343805039401ee00000340a0700449400ef069fd66b20031441a0559ac8a116700000a2572601ca0a002895c1a07280458a20d0281ca11201b8001a0559ac8a16c6001441a052803d84c5159ac8a0110192dc0051778340a070030000ab35900022036
  | 7, 1, 6 => 0x1a05038001ea51068140e502f03dd725106acd6450313800a20d4e814a00f6001440ab3594c006c510681498072803dcae0d02acd640025b801dfb1068140e506288340a072803c06e00288340a4803941800512b8340a5007b000a2050394006df600000a2072804406a00671441a050394180000068c966b20029441a4202acd64507
  | 7, 1, 7 => 0x1566b20004806c00000ac0ab35913d400510281ca0038c31441a9d0281ca0037288941a050384ca0e0002acd64003d80d800002b8340a07002802fe0d02acd64006069f00ab35900006e00288340a5007a518005106814a00f08b0000051029401e035000001b7159ac800a51128340a07280f5c0000288343807282800a20d0281ca0526
  | 7, 1, 8 => 0x340a07282eb68c000015c98b3590014005706acd640008b510a20d0281ca00f7288340a07201401ee00000340a070004558251068159007283800a20d0384ca00f60000000050380006851068140e500880dc0051128340e5008b2e4a20559ac8bc037288340ab35914096e00001500ab3590014000006a740a07002945de0559ac9c4cd7
  | 7, 1, 9 => 0x1a7c59ac8f6ab928bbc1a0503941ca20d4e8140e40283800000559ac824035001441a9d0384ca0c00002cd64000880d40000068140e0027a80000513c81c26505001444a0d029401ec002895c1a070994180051068140e0c28371d8251068140e507004d0a20d0281ca0c00000340a07000d157251068159007283800ae0d02acd64126
  | 7, 1, 10 => 0x25068140e005288340a072014022e51068140e500003dc0144288140e5001b00000510384ca003500144940d029401ec00288140e5001d298a20d02acd645048b800a20d0e01ca00f6
  | 8, 0, 0 => 0x15c1a0559ac8a0ba79a145de0d02acd6450800000a20d4e8140e506000001a7c02acd64006001441a0559ac80003700000a257068140e50600144560d02acd6400700144560d02acd6450700000a20d0281ca00f62895c1a0559ac8a04b800000a20d0281d9250600001b40d02acd64506001440b2b59ac8a003728eedde0d02acd64508002e4a20559ac8a003700000a20d02acd64126
  | 8, 0, 1 => 0x338a20d02acd64507001458c0d02acd64507000017251068140e506002e4a20d5c2cd64507000000ab35914006ba6000001a0559ac801126000018251068140e50600000a257262cd6450600144ae0d59ac8a01170015c1a0559ac8a0007288340ab35914224038000021c51068140e50600000a20d02acd6525600145de0d02acd6400700000a20d0281ca01160000000510281ca0035
  | 8, 0, 2 => 0x1440ab359140bc0372895dde0d02acd64508288340ab35914022038001441a0559ac8bd557001440ab3591400718700000ae0d02acd6400600000a225068140e506002e4a20d59ac8a0117003bf620d02acd6450700000a20d3facd6450600000a20d02cac0e506002e41a0559ac8a0ba700000a20d0281ca0e2600000a2ef02acd64e2600000a2b35914022036000000ab35914000036
  | 8, 0, 3 => 0x5c945de0d02acd6450867144ae0d02acd64508000001a0559ac800e26000001a0559aca48ba60000000510681ca0115000001a0559ac8004f600000000d0281ca000500001720d02acd64006004d0a20d02acd6450700000a20d0281c2650600000000d0281ca0ba5000021c0d02acd6400600145de0d02acd65127000001a0559ac80011600000000559ac800035871441a0559ac8a0038
  | 8, 0, 4 => 0x340ab35914006ba7000000000068140e004001440ab3591400003700000a20d0281ca05e600000a20d029300e50600000a20d0281ca0036002e4a20d02acd645e7000001a0559ac800126000001a0559ac8007b600000005106814a00f500146260559ac8a0037000001ab3591400011600510a20559ac8a003700000a20d02acd65306000001ab35914022ba6001440ab359140074a7
  | 8, 0, 5 => 0x1a05262cd64006000001a0559ac800036288340ab359140bc03800000560d02acd64006000001a0559ac8bcba600000a20d02acd650d600000a20d89acd6512628bbc1a0559ac8a0cd8000028851068140e50600000a20d0281c80506003bc1a0559ac8a00070000000510681c26505001441a0559ac8a116700000000d02acd6412500000000d59ac800115001441ab35914022037
  | 8, 0, 6 => 0x288340ab35914000038001440ab3591402203700144ae0559ac8a003700002880d02acd64006001441ab35914022677a21441a0559ac8a0038001441a0559ac8a04b7000001a0559ac8005e600000a20d0281ca0006
  | 9, 0, 0 => 0xa20d0281ca0a510681566b228045c005102acd645001b144ae0d02acd64507288340ab35914224e00288340ab3590018a20d02acd6450003800a20d02acd645e628836260559ac8a0f44288340ab359141ca2ef0681566b2283800000d02acd64005288340ab359140bce5106b5c0ab359141ca20d0293166b22839441a0559ac8a0037
  | 9, 0, 1 => 0xa20d59ac8a0116
  | 10, 0, 0 => 0xa20d02acd64506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff87fc3fffc07e03e301f24fe000fe07ff80ffa483801ff8003e33ffb6fe007fe07f000ffa4bc001ff81ffe03fe92fe007fe07ffff07db7fffe3fffffe33e1b60e00700000
  | 0, 1 => 0x7803c0003f81ffe03fe92fe007fe07ffff005b43ffe007e03fffe1ff0ffff01f80ffff87fc3fffc07e03e03e0920e00700000f8cffedbf801ff81ffe03fe92fe007fe07f
  | 0, 2 => 0xf80f82483801c00003fffe1ff0e007fe07ff8cf86d83d59ffd5ffe000000fe0000007ff80f82483801c000001cc1e49f1ff8fffff07f005b7c7fe007fffe03e092fe0070007f
  | 0, 3 => 0xf80f82483801c00003e03e0920e00700000f80ffa4bf801ff81ffe03fe92fe007fe07fffffffffffffffffffe0000000e0000000007f005b407fe007e03e03fe92fe007fe07f
  | 0, 4 => 0xf80ffa483801ff81e01fc016d01ff801f80ffff87fc3fffc07e001cc1e49f1ff8ffffffff005b43ffe007e03e03fe92fe007fe07ff8cffedbf801ff81ffe33ffb6fe007fe07f
  | 0, 5 => 0x7f005b7c7fe007fffe03e0920e00700000ffff87fc3801c000001fc016d01ff801f80ffff87fc3fffc07e03e301f24fe000fe07ff8cffedbf801ff81fc00000000000000000
  | 0, 6 => 0xf80ffa4bf801ff81fc1cc1e49f1ff8fffff07f005b407fe007e03e33e1b60e0070000000007803c0003f81ffe03e0920e00700000ffff87fc3fffc07e03fffe1ff0ffff01f80
  | 0, 7 => 0xf8cf86d83801c000000001e00f0000fe07f00007803c0003f81ffe03e0920e00700000f8cf86d83801c00003e03fe920e007fe000fffffffff801c3801fe301f24ff5600f507
  | 0, 8 => 0xffff87fc3801c00003e03fe92fe007fe07f07f07db7c7fe3ffffc1fc1f6df1ff8ffffff8cf86d83d59c05403e03fe92fe007fe007ffff87fc3fffc07e03ffc016d0fff801f80
  | 0, 9 => 0xf8c0049038000000001fc016d01ff801f80f80ffa4bf801ff8003e0000000e0000000000000003c0000001ffffc1f6dffff8fffff000000000000000003fffe1ff0ffff01f80
  | 0, 10 => 0xfffffffc3ffffffe03e33e1b60e00700000f80f82483801c00003fffe1ff0ffff01f80f80ffa483801ff81fc0000000f00000007ffffffffff801c00003e33e1b60f567f1578
  | 0, 11 => 0xf80ffa4bf801ff81fc1cc1e49f0a980ea87ffff87fc3fffc07e000001e00f0000fe07f07f005b407fe007e001fc016d01ff801ff8f80ffa4bf801ff81fc1fc016d01ff801f80
  | 0, 12 => 0x7f005b407fe007e03fffe1ff0ffff01f80f80f82483801fc00001fc1f6df1ff8ffffff80ffa4bf801ff81fc1fc016df1ff801f80ffff87fc3fffc07e03fffe1ff0ffff01f80
  | 0, 13 => 0x7f005b7c7fe007e03e33e1b60e0070e007f80ffa483801ff80001fc016df1ff801f80f80ffa4bf801ff801c1fc016df1ff801fff000000000000000003ffc016d0fff801f80
  | 0, 14 => 0x780000003f8003e3001240e00000000f80f82483801c00003e03fe920e007fe000f80f82483801fc00001fc016d01ff801f80f80ffa483801ff8003e03e0920e007f0078
  | 0, 15 => 0xf80f82483801fc00001fc016d01ff801ff8f8cf86d83801c00003e33ffb60e007fe000f80f82483801c00003e03fe920e00700000ffff87fc3fffc07e001cc1e49f1ff8fffff
  | 1, 0 => 0xf80ffa4bf801c00000003fe92f0007fe07ff8c004903800000003e03fe920e007fe007f80ffa483801ff8003e03fe920e007fe07ff8cffed83801ff80000001e00f0000fe07f
  | 1, 1 => 0xf80f82483801ff81ffe03fe92fe0070e007f80ffa483801ff8003e03fe920e007fe000ffff87fc3801c00003e03fe92fe007fe07ff8cf86d83801c00003e03fe92fe007fe07f
  | 1, 2 => 0x7803c0003f81ffe03fe92fe007fe07ff8cffedbfd59c3d41c0001e0000000fe000f80ffa483801c00003fffe1ff0ffff01f8000007803c0003f81fc1fc016d01ff801ff8
  | 1, 3 => 0xf80f82483801c00003e03fe920e007fe000fffffffc3ffffffe03e03fe92fe007fe07ffffffffc3ffffffe03e03fe920e007fe07ff8cffed83801ff8003e33e1b60e0070e007
  | 1, 4 => 0x7803c0003f81fc1fc016d01ff801f80f80ffa4bf801ff81ffe03e0920e00700000ffff87fc3fffc07e03e03fe92fe007fe000f80f82483801ff8003fffe1ff0ffff01f80
  | 1, 5 => 0xffa4bc001ff81ffe33e1b60e00700000f80ffa4bf801ff81ffe03fe920e007fe007f80ffa4bf801ff81ffe03fe920e007fe000fffffffc3ffffffe03ffc016d0fff801f80
  | 1, 6 => 0xf80ffa4bf801ff81fc1fc016d01ff801f80fff005b43ffe007e03e33e1b60e00700000d6ad07e03795807802b56a1c70b9ad01980f80ffa483801c00003e03fe920e007fe000
  | 1, 7 => 0xfff005b7fffe007ffc0001e00f0000fe07ff8cf86d83ffffc7fe3fffe1ff0ffff01f80f8cf86d83d59fc55e0000000001ff8fffffffffffffffffc07e03e03fe920e00700000
  | 1, 8 => 0xffffffffffffc07e03fffe1ff0fffff1f80f8cf86d83801ff81fffffffff0fffffff8007307927c2a603aa1c000000000000f0078ffffffffffffc07e03e03fe920e007fe07f
  | 1, 9 => 0xffff87fc3fffc07e03fffffffffffffff8000007803c00003801ffffe1ff0ffff01f80ffffffffffffc07e03ffc016d0fff801f80ffff87fc3801c00003fffe1ff0fffff1ff8
  | 1, 10 => 0xfff005b43800000000003e0920000700000fffffffc3ffffffe03e33e1b60fffff1ff8f80f82483801fc01e3ffffffffe00700000fffffffc3ffffffe03e03fe920e007fe000
  | 1, 11 => 0xf82480001c00000000000000000fe07ffff005b438003f81ffe03e0920e00700000fff005b43ffe007e03ffffffffea9f0ea870000000000003f81ffe33e1b60e007f0078
  | 1, 12 => 0xf80ffa483801ff81e3ffffffffe007fe07f000f82480001c00003fffe1ff0fffff1ff8ffff87fc3fffc07e03e3001240f56001500ffffffffffffc07e03fffe1ff0ffff01f80
  | 1, 13 => 0xffff87fc3ffffc7fe01cc004901ff8f1ff80730012402a6002a03e33ffb6ff567ff57ffffffffc3ffffffe03e03e0920e007fe07f000f82480001c000001cc004901ff801f80
  | 1, 14 => 0x7803c0003f81fc1fc016d01ff8fffff0000000000003f81ffe03fe92fe007fe07f0000000005583c55e01fc016d01ff801f80f8cffedbfd59ffd5fc0001e00f00000e007
  | 1, 15 => 0xfffffffff801c3801fffffffffea9f00a8007307927c7fe007e03fffe1ff0ffff01f800000000007fe3c7fe3e03fe92fe007fe07ffffffffc3fffc07e03ffffffffffff01f80
  | 2, 0 => 0xfffffffc3fffc07e03ffffffffe00700000f8cffedbf801c00003fffffff0fffffff8007307927c2a6002a001cc1e49f0a9800a80fffffffc3ffffffe00000000000000fe07f
  | 2, 1 => 0x730012407fe007e03ffffffffe007fe000f8cf86d83801fc00000000000f00000007fffff87fc3fffc07e03fffe1ff0fffff1ff8fff005b43ffe007e03fffe1ff0fffff1f80
  | 2, 2 => 0xffff87fc3ffffc7fe0000000000000fe07fffff87fc3ffffc7e03e03fe92fe00700000f8cffed83d59ffd5e3e03e0920e007f0000f8cf86d83801fc01e00001e0000000fe000
  | 2, 3 => 0x7803c0003f81ffffffffffffff0ff87ffff87fc3ffffc7fe0000000001ff8f1ff8ffff87fc3fffc07e03fffe1ff0ffff01f80fffffffffd59ffd5fc003fe92f000700000
  | 2, 4 => 0xffff87fc3801c00003e33e1b60e00700000f8cf86d83d59c05403e33e1b60ffffffffff8cf86d83801c00003fffe1ff0ffff01f800000000007fe007e00000000001560ff57f
  | 2, 5 => 0x1e00f00000e07ff8cf86d83d59ffd5fffffe1ff0e00700000f80ffa483801c00003fffffffffffffffffffff87fc3fffc07e000001e00f00000e007
  | 2, 6 => 0xffffffffffffc07e03e33e1b60f567f1578fffffffff801c00003fffffffffffff1ff8f8cf86d83d59c05403fffffffffffffff80f80f82483801c000001cc1e49f000000000
  | 2, 7 => 0x7307927c2a6002a03ffc016d0fff801f800000000000003c01e01cc004901ff801f800000000000000001fffffe1ff0fffff1ff8fffffffc3fffffffe3fffe1ff0ffff01f80
  | 2, 8 => 0xffffffffffffc07e03ffffffffe00700007f8cffedbf801c00003fffffffff567f1578fff07db7f8003f81fc1fc1f6df1ff80ff87f80ffa4bf801c00003e33e1b60fffff1ff8
  | 2, 9 => 0xf80ffa4bf801ff81fc0000000000000007ff8cf86d83d59ffd5ffe3001240f56001500f80ffa4bf801ff801c003fe9200007fe0000000000000000000000000000000000e007
  | 2, 10 => 0xffff87fc3fffc07e03fffe1ff0fffff1ff80730012402a6002a03e33e1b6ff567f157ff8cf86d83d59c05403e33e1b60e007fe07ffff005b43ffe007e03e301f24ff560ff57f
  | 2, 11 => 0xf80f82483801c00003fffe1ff0ffff01f80f8cf86dbf801c001fc1cc004901ff801f80ffff87fc3fffc07e03fffffff0ffff01f80fffffffffffffc7fe3e001e000e000fe000
  | 2, 12 => 0xf8cf86d83801c00003fffffff0fffffff80ffff87fc3aa7c02a03ffc1f6dffff801f80ffff87fc3801c00003ffc016d0e00000000fffffffffaa7c02a00003e09200007f0078
  | 2, 13 => 0xfff005b43ffe007e03ffc1f6d0fff8fff80ffff87fc3fffc07e00000000001ff8f1ff8ffff87fc3fffc07e000001e00f00000e07fffff87fc3fffc07e001cc1e49f00000e007
  | 2, 14 => 0x7fe007e001cc1e49f0a980ea87fffffffffffffffffffffe1ff0fffff1ff8fffffffff801ff81fc1cc1e49f00000e007f8cffed83801ff8003e001e00fe000fe07f
  | 2, 15 => 0xfffffffc3ffffffe00003fe9200007fe000fffffffc3fffc07e03e03e0920e007f0000f8cf86d83d59ffd5fc0001e00f0000fe07ff8cf86d83d59fc55fc0000000000000e007
  | 3, 0 => 0xfff005b43ffe007e03ffc016d0fff8ffffffffffffffaa7c02a000001e00f0000fe07ff8cffedbfd59ffd5fffffe1ff0ffff01f80000f82480001c00003ffffffffe00700000
  | 3, 1 => 0x7803c0003f81ffffffffffe00700000f8cffedbf801c3801c000000000000fe07ff8cf86dbf801c001fffffffffffffff1ff800007803c0003f81ffe33e1b6ff567f157f
  | 3, 2 => 0xf8c004903d583c55e3fffe1ff0e00700000ffff87ffffffc07ffffffe1ff0fffff1ff8ffff87fc3fffc07e03fffffff0ffffffff8f8cf86d83d59fc55e3e33ffb6fe007fe07f
  | 3, 3 => 0xffff87fc3fffc07e000000000f00000007ffffffffc3ffffffe03ffc016d0fff801f80000000000000000003fffffffffffffffff0000000000000000000001e00f0000fe07f
  | 3, 4 => 0x3c0000001fffffe1ff0ffff01f80ffff87fc3fffc07e03ffc016d0fff801f80fff07db7fffe3ffffffffe1ff0ffff01f800000000000000000000001e00f0000fe07f
  | 3, 5 => 0xf8cf86d83d59c05403ffffffffe0070007f00007803c00003801c0000000000000000000000003c0000001fffffffffffffff1ff800007803c0003f81fffffe1ff0ffff01f80
  | 3, 6 => 0x7803c000000003fffffffffffffff8000007803c0003f81fc000000001ff801f80fffffffff801ff81fc0001e00f00000e007ffff87fc3801c000000001e00f000000000
  | 3, 7 => 0xf8cffedbf801c3801c003fe92f000700000fffffffc3fffc07e03fffe1ff0ffff01f80fffffffc3fffffffe00000000f000000007f80ffa4bf801ff81ffe33ffb60e00700000
  | 3, 8 => 0xfffffffffffffffe00000000001ff801f80ffffffffffffc07e000000000f000000007ffffffffffffc07e03fffffff0ffff01f800730012402a6002a000001e00f0000fe07f
  | 3, 9 => 0xfff07db7fffe03fe1c0000000f0000fe07ffffffffff801c001fffffe1ff0ffff01f80f80f82483801c00003fffe1ff0fffff1f80fff005b43ffe3c7fe3fffffff0ffffffff8
  | 3, 10 => 0xf8cf86d83d59c05403fffe1ff0fffff1ff807307927c7fe007e00000000001560ff57ffff005b43ffe007e000001e00f00000e007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe70e37fdbfe1cdfe6c6338c496000737f9bff0ff8003fe1ff800000c11b68007848024000fbffdc001edff6ffc3fe001ff87fe040e70188007fe020010063063b61000080040
  | 0, 1 => 0x18f1c802401e320193fcffe008fffffe024fff040023ffe1200939c38c000ff873600018c18ffdc000207f6ffc39c000ff877e000ffcff925bfe1fffe6ffc3fe496ff87fff9b
  | 0, 2 => 0xff0ff8003fe1ff80039c38dff600784802418c18ed87d5ffe55f3fc011ff7ff8049fdbe70e30003fe1cd80039cf9c49effff7ffbf00f007ffc01e007fff9ff8c009ffff36064
  | 0, 3 => 0x18c188004000200103fc062000ff8080000fff1c8027ffffe0193ffffe009fffffe064fffff8027fffff8193ffc10008fff84802400f006da401e000193fcffe009fffffe064
  | 0, 4 => 0xfffff8027fffff819003c01ffe007801fbffffe77ffbfffdffeff9cf9c49eff9f3ff9ffff1c8027ffe320193fc3fe000ff87fe000fffff8027fffff8193fffffb69fffffe064
  | 0, 5 => 0x18f047ffc01e127ffffc3ee000ff87b600018c18ed8400020010000001ff6000001f9bfff1ceda7ffe32019063c720090078c806418f1ceda401e32019063c720090078c8064
  | 0, 6 => 0xe70fbffdffe1edff6ffff9c49effff7ffbf00c007fdc000007f6c00001b6000000000000304002001e120093fc072000ff80c8000fff1c8027ffe32019063c63b69007880064
  | 0, 7 => 0x18c006d800000000039cf9c008ffff7e024000188004000200103ffc72009fff8c806418c18ed84018300183ffffe009fffffe064ffffffffc00021ab0c6338c496f56046aa3
  | 0, 8 => 0x18c18ffdc000200103fc3fe497ff87feac318f1cfffc01e327fff9cf9dffeffff7ffbf18c18ed84000205563fc3fe496ff87fea83ffffffffffffffffff9c000000ff8000000
  | 0, 9 => 0x18c00000000000000003001b61000000040fffff8027fe1ff8103fc010000ff8048000000007fdc000007f6fffc72009fff8c806418f04002001e120093ff3efff7ff87b7fdb
  | 0, 10 => 0xfffff8023fffff809063c73b690078c8064180188004000200103ffc72008fff8c8024ff0ff8003ffffffefc03c00009007800064ffffffffc00020010063063b61f567f1578
  | 0, 11 => 0xe70fb8007fe1ed81039cf9c49e0a980ea8718c18ed8400020010000063ff7000081fdb18f047ff801e127efc03c01b6900780157cfff1c8027ffe32019000001ff6000000000
  | 0, 12 => 0xf00002001e0000939c001b60ff8000000ff0fb8003fe1fd800003c63fff007881fffff0ff8007fffff819003c01fff007800064ffffffffbffffffeff9c000000ff8000000
  | 0, 13 => 0xf007ffc000007f6c63063b61001888044fffff8023fffff809003c01fff007801fffff3ff8023fe7ff801000001ff7000001fdb18c188004000200103ffc11ffefff849fbf
  | 0, 14 => 0x18f1c802001e32009063062001000080040fffe70023fffdf8093fc3fe496ff87fff9bff0ff8003fe1ff800000001b60000000000ffcff8007fe1ff8103ffc72009fffff8064
  | 0, 15 => 0xff01c8003fe1fe000003001ff7006001ffb18f1ceda4006220113ff3ffb61ff87fe040180188000000200003fc3fe000ff87b6000fffe70023fffdf80939c38c496ff8737f9b
  | 1, 0 => 0xfffff8027ffe320190633efff70007b7fdb18f04002001e120093fc3fe000ff87fea83ff3ff8023fe7ff8013fc3fe000fffffe024ffcff8007fe1ff810063c73fff0078c9fff
  | 1, 1 => 0xe70e30003fe1cdfe6f9cf9c008ff9f3e004ff0ff925bfe1ffaa0ffc072000ff87f800018f18fffc000200103ffffe49ffffffeae718c1880040002001039c38c496ff8737f9b
  | 1, 2 => 0xe70e7125bfe1dffe6ffc3ffff7ff87fffdb003046da3d47ce5470600720000000c8000ff0ff8003fe1ff800063c63fff007881fff000e31258001cdfe6c03001b61006001578
  | 1, 3 => 0xe70e30003fe1cdfe6ffc072000ff80c8000ff0ffffdbfe1fffe6fffffe49ffffffffffff0ff8003fe1ff8003fc3fe000ff87fe000fffff8023fffff809063063b61000086ac3
  | 1, 4 => 0xe37fdc001cdff6c00000000000000000ff0ff925ffe1ffff6f9c38c496ff8737f9be7fe37ffbfffcdfeffffffe009fffffe064e70e30003fe1cd80039c38c000ff8000000
  | 1, 5 => 0xe37fd8001cdfe6c63c63b69007880064ff3ff927bffffffefffc3fe000ff9ffe004180fbffdc001edff6ffcffe008fffffe024ffffffffbffffffefffc010000ff8048000
  | 1, 6 => 0xe73e70023fffdf809003c01fff007801fffffc000003fe000000063063ff7000081fdbc60c27e1378189784a94285c72b98513989ff0ff8003fe02000039c38c000ff8736000
  | 1, 7 => 0xfff040027ffe12019063c72009007ffffff18c18ed87ff9fdffef9c38dff6ff800000018f1ceda7d5ffe55f000000000ffff7ffbffffffffffffe320193fc3fe000ff80c8000
  | 1, 8 => 0xffffffffffe0200103ffc72008fffff802418c18ed84001edff6fff3ffb61ff87fe040e70e312582a001aa0c630620010060c0060ffffffffffe1edff6ffc3fe000ff87fff9b
  | 1, 9 => 0xfffe77ffbffe120093fffffffffffffe064000e3125800001aa0ffc39dff6ff877ff9bffffffffffffffffffffc10008ff8000000e70e37fd8000000003ff3efff7ffe7f7ffb
  | 1, 10 => 0xfff0400200000000000038dff6000000000ff0ffed83fe1ffd46063063b61fffffffff18c188007d59fc0183ffffe009000080040e70fbffdbfe1edfe6ffc3ffff6ff87fff9b
  | 1, 11 => 0xe37fd8001cdfe6c00000000007f7ffbffff040020001cdfe6f9c38c496ff8736a83ffc000003ff8100083ffffffff0a988eac7000000003fffdf809063063b61f567f0060
  | 1, 12 => 0xffcff8007ff9ff8183ffffffff0078c8064000e30000001cd8003fffffffffffffffffe70006d83fe1cc546063000000f56040020ffffffffc000200103ff063b61ff8080040
  | 1, 13 => 0xfff1ceda7ffffe55f39cc10008ffff7953ce70e312582a001aa0ffffffb69ffffff57cffcffffdffe1ffff6f9c38c000ffff7e02400018ed840002001039c38c496ff8737f9b
  | 1, 14 => 0x1ff6ffff7ffbf00000000001e12009063c72009f57ff8064000000003d59dc54e000001b6000000151818f1ceda7d5ffe55f39cf9c0080a980e004
  | 1, 15 => 0xffffffffc006220113ffffffff0a8086ac3e73e7127bfe1cdfe6f9c000000ff8730000000000003ff9dc54e063c720090078c8064fffff8023ffe320093ffffffff000081fdb
  | 2, 0 => 0xfffff8023fe1ed8003ffffffff0007b7fdb18f1ceda4000200103ff3fe000ffe7fe020e73e712782a001aa0f9cf9c49e0a9808004fffffffffffffffffc00000000ff877ff9b
  | 2, 1 => 0xe73e7127bfffdffeffffffffffff87fe04018c18ed87d41fc010000000496000001f9bffce37fdbff9ddfeec63063ff7f567f1ffbffc040003ff8120083fc3efff6ff87f7f9b
  | 2, 2 => 0xfff1ceda7ff9fc55e000000000000737f9bff01ced83fe1fe5463ffffe009000080040ffcffed87ff9ffd5e060062000f507f000018c18ed8401830018000062000000080000
  | 2, 3 => 0x188004001edff6f9c38dff6ff8737f9bffcfbed87ff9fdd5e000000000ffe777fbbffc18ed87ff83001839c38dff6ff8731518fffffffffd5ffe55f0003efff7000080040
  | 2, 4 => 0xffcfbffdc000200100633efff70007b7fdb18c18ed87d5830018063063b61fffffffff18c18ed84001ec5563ffc11b68fff848024000000003fffdffefc00000000f57f7953c
  | 2, 5 => 0x304002001e1200900038dff7000007fdb18c18ed87d59fdffefffffffff000080040ff0ff8000000200003ffc73b69fff8c8064e73e77ffbfffdffefc00c10008001808004
  | 2, 6 => 0xffffffffc01e200190633efff7f567f7ffbffffffffc01e320193fffffffffffff957c18c18ed87d41ec5563ffffffffff87fe040e70e30003fe00000039cf9c49e000000000
  | 2, 7 => 0xe73e712782a603aa1ffff9c49efff84eaa718f1c802401e3201939cc10008fff84802400000000001e000093ff3efff7ffe7f1578ffcffffdfff9ffffefff38dff6ff8737f9b
  | 2, 8 => 0xffffffffc01e207fffffffffff000080ac3fffffeda4000200103fffffffff567f1578fff1c802401e3201939cf9dffe0a980ff9fff0ff800400020010063063b61fffff957c
  | 2, 9 => 0xfffff8027ffffffffc00000000000001f9b18c18ed87d59fc55e063c10008f57848024ff3ff927bfe7ffaa1c003ee0000007b6000000000000001cdfe6c00000000001808004
  | 2, 10 => 0xffcfbffdfff8300183ff063b61ffe7f1578e730400202a602001063c63b69f57ff157c000006d83d41cc546063063b610078c8064ffc040003fe012000063c72009f578c8064
  | 2, 11 => 0xe70000003fe00000039c38db60ff873600018c18ffdc000207f6f9c000000ff8000000fff046da3fffde54f3fc3fe000ff8080000fffffffffff9fdffeffc072000ff80c8000
  | 2, 12 => 0x18f1ceda4000200103ff3fe000ff87fe000ffcfbffdc2a021ab0fffc72009fff8c8064fffe77ff8000000003ffc10008007848024ffffffffc2a0200100003efff70007b7fdb
  | 2, 13 => 0xfffe7127bfffdffeffffc72008fff8c8024e70e36d83fe1cdd46000000000ffff7953cff0fbffdbfe1edfe6c03c10009007808064e73e77ffbfe7cffe7f9cf9c49e000006a83
  | 2, 14 => 0x3fe0000003fff9c49e0af84eaa7fffffffffffe3201939c3efff7ff87b7fdbffffffffffffff81939cf9c49e001808004ffcff8003fe1ff8003ffc72009fff8c8064
  | 2, 15 => 0xfffffeda7fffff8190003efff60007b7f9bffffffffbffffffefffc062000ff87f000018c18ed87d5ffffffc00c7200900188804418c18ed87d5ffc55f000000000000006a83
  | 3, 0 => 0xfff040023ff8100083ffc10008fff848024ffffffffc2a622011003c6200900788006418c18ed87d59fc55e3ff3efff7ff8080040000fbffdc001edff6fffffffff000081fdb
  | 3, 1 => 0xfb925c001edff6fffc73b6900008004018f1ceda40062201100000000000000000018f18eda401e200193ffffffffffe7f157800f04002401e12019063063ff7f567f1ffb
  | 3, 2 => 0x18c188007d58300183ff063b61000080040e70e37fdffe1cdff6fff073b61ffe7f9578ffcfb8003fe1ed8003fffffffffffffffff18c18ed87d59fdffec63063b61000080040
  | 3, 3 => 0xff01ced83fe032000003c01fff007801fffff0ffed83fe1ff8003fc000000ff80400000030400200060200139c38dff6ff8737f9b00f00002001e00009063ffe49f007ffffff
  | 3, 4 => 0x40000001039c3efff7ff87b7fdbff0188003fe0200003fc000000ff8000000fff040023ffe120093ff073b61ff80c8040000007fd8000007e6c00c720090078c8064
  | 3, 5 => 0x18c18ed87d59fc55e3ffffffff007880064003e7127800603aa1c0038c496000737f9b00300002001e000093fffffffffffffffff003e7127801fdffeffff3efb61ff87b6040
  | 3, 6 => 0x18f1c8024000200103fffffffffffffffff000fb925c00021ab0c00000000ff8737f9bffffffffc00020010000000000000000000fff1ceda400020010063c720090078c8064
  | 3, 7 => 0x18cfbffdc00021ab0c003efff70007b7fdbff0ffffdbfe1edfe6ffff9dffeff8737f9bfffffeda7fffffd5f000c00008001800004fffff802401e320193ff3ffb61000080040
  | 3, 8 => 0xffffffffffe1ffff6c00000000fff848024e70fbffdffe1edff6c00000496000000a83ffffffffffe1ed8103fc3ffff6ff80c8000e73e712782a603aa1c000620010078c8064
  | 3, 9 => 0xfff040023ffe12009003c00009007848064ffffffffc000207f6f9c38dff6ffff7ffbfe70000003fe1cc0003fffffffefffffffbffff1c8027ffe320193ff3ffb61ffe7ff578
  | 3, 10 => 0x18c006d83d59dc54e063c63b69f57ff157ce73e7127bffe12009000000000f56777fbbfff040023fffdffeff9c39c4960a800ea83
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 70 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 70 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 470 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 470 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 470 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 470 then wireAt i else 0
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
  | 3 => 13
  | 4 => 481
  | 5 => 2089
  | 6 => 2940
  | 7 => 1787
  | 8 => 446
  | 9 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xddc9301dd96fc1b6d432be21c66c3695c3438713b0ae6baa94f5d74b88fabab282470035733cefc75ed24b795ad15319253e1047
  | 4, 0 => 0x1f5b4fb01ef91e651e9e96cd1da747ae1cf7162b1cb81ad31c52653f1c0c01681bd30e881b5c861d1ae316a31a7b29b61a2f715919908340194453301939497517d395d4176b71fd1745b11f16b87404162cfca3161e1fdd1591f0e1158368b2153592d4147e595911d42aa611d1ddd111226b99111fdd57107709ed106a3f0e0fbb0e080f16729e0efc71fe0ef981de0ed61b190e8ef9780e6385270db8ff440adf27c409e0d43709c1fc33096451a608cf9c90089b66170835c4200826aa1b07140f6f06fb754b06d60e9a066c27e9065c912106293dbb058faa3a0518d3bc04c5e6f104b06e14049a9f93033c12b70310a3710209dfe7011ee6e000d111ec
  | 4, 1 => 0x3daa88ae3d7699733c99c0d73c5771ff3ba678ff3aa9e3c13aa619813a67b4013929e3a83887614e382ba850377786d63714d8bb36a2726a34aeccb7347a79ea3441d0d733803f3131544697312382b4311f8a06307521cf3019e9882fde28ca2f4912422ed312f12e66a26e2e4552c22d6c06872d1190982ceee5482bfe56f82bda1a292bc699122b4f6dd02aa275a02a81cd162a76c5232a6baf9629b75cca29897f49292a6e97291d2f012914c86028f232c428c9e76628a0dd2f287e40f4281a226828071e01276d2aab26e8dd95246eec6523d5fc62239759b0236fc37422ff5a1422de6e5622ddfaa0224a3629220dd98422034bd0205f035a20157dfe
  | 4, 2 => 0x5fbbb20c5f74f9f45f15ed7c5e8229055dfed01b5db51a1a5d672f865d2444ff5ce566635c3cbe775aa4f6075a68920e5a15512a597d7d4b5937de0458f1af8f58c1cc865580e8af54b0326151cb449a50a442ae4fdabee04f84baf74ea0fc3c4e1a34914dc2f4054d7a66664ccf76db4cb0be3b4b432cfe4aa0b3fb4a8ff35e4a66bc044a45b33449e4bcb349c64d7d489ff41847f38fd247da66d6477bdf8246b9432e46ad55d0450aa32744858b52443b4ea44431bf58439d47c442d86c0a42d730c242b3645242b34cd84289f8bc426d651841d9a0a14179f27b416eaeee4161ef494124cd8a40edcdfe401626b43ed26e0b3e7a66f43e3e4d253db18858
  | 4, 3 => 0x8089b237802593ab7f4b1c847e96496d7d4d40007cf532cd7c7441167c622b3d7c49a1787be07c9f7b2547807b1c04917a8e14577a0468b87917f4e278b6a057786bd70177ff142d76fab78876cd29d9767f53fb75b9d7e07591f7bb757dbc5a74f0205874c38c16747b159a746ff280736fb242728ffb98728505ea726c2cc071f84065715ee31f711b408d70daa18f6fdd00356f76e3406edbe2af6e8914616dc1587c6da70d3a6d1d61c06cb331396c6981326baea1796a22842669f4bbd169c550a96988c83668f503bf68e3064a68d9c2a865b372de657efbbd6568c16e6384406f637653e862f0cae062d748ea6251c6ea61fc36ee619be02b601c0ce3
  | 4, 4 => 0xa19818e8a0ab60919fd525b99f8750c59edff5fb9eb8f0489dc773949d6f10f59cf03a269c702dba9c4f5c6f9c28c3f19c0f22b79bf3a4e89b770d559abed5959a525266997569779925802798ff6ffd98c054fe97c6c3fd97b849509781021e97377fe895c43b119571673e94a9c1109415fc999385e77893341b519275e332920a8bbf90fe05519035eef9902a630090296caf8fc1b5748f8606508f2927ec8ef3c94f8eb94ef98d6410c48ce040108bb570bd8b8bb0748aea8d0d8ae576e58adc8cee8a5e8987897062e188c15d2f88b564cb881bd34587c0b0c586e9e9ea86dec22786c0f44a85d6276985b261a2857d3ba183c4485982cbf9fe817a2347
  | 4, 5 => 0xc0bebb1bc0b98aa9bef8e999be652522be3d4243be22533ebdaf5d3ebdae4ffdbda5851ebd2a2191bcfc1b9cbad9d043bad25abfbaa07cefba6e3a55ba3b70b6ba17432eb951f882b9244b51b8ff8955b7332af1b6b82ec6b6281c3ab60c9e68b5beac7bb54fe27eb523c86fb4ec9707b4e29627b4c2713eb49ed272b4717e29b46c336bb4482fbab34a4345b170cb0ab1434f47b0e4e1f8b035713dafd61c30af800148af69bc48af63f5b8af207de7ae0f50ccac29c953ac11b619abc986b1aac1073da8a1740ea6ba993aa6667fa2a6423830a5b2ea33a4bfa74ba47112a2a45f70aea459dd19a3cbac37a3370f36a2cfee46a26e9601a1f25190a1dad18a
  | 4, 6 => 0xea15fd02e965946ce857a25ee70f852fe4ea01bce416cd5be3c0e200e2e7fe31e2daffc3e29a1fa4e275598be24516d5e22c5530e1d3735ee16f54d2e13d281ae0104570df6b2294df64207ddf60617edf4c4d6ddd696ddfdce037dfdcd7b02cdc6f08a7da6da11dda61b609d987135bd8d46f07d890f7bcd6c77d81d65c9459d60d4d3dd5e94ab7d59e96e5d3e2d33dd390caabd2314cf6d1fc2dedd187787cd1730cebd14b7ee7d00a8570ced02861cd6e4ea6ccfb919bccf53627cc5d2f38cbec2d9acb7b2385c921539cc7c3a350c73d53b0c4ce0196c4932cfcc453c621c4503e0ac4210a11c2e8c915c255049ec2240016c1943979c1007502c0c280c4
  | 4, 7 => 0xffc68081ff11c6f5ff1134bbfe71f0e5fdcc2c55fd3867defc1d6e5ffc087f42fbe7eaadfbd6a105fbc292c1fb65df84fac3e158fa6a38fefa58c70ff98340c1f8de6174f8cac345f7cbfe2cf788bf11f6136392f60ec34ef314b155f298bb4cf23a41f1f1732dd6f03d8a76ef5a8187ee03ff21ecd5719bebb7f424eba8d4b3ea74bc70
  | 5, 0 => 0x57cde47056bff70055b6270054ad217053d8602052395b9050add7e04e2fe8b04d3f27304972996048e1cad047ef4510465569c0460cdc204607394045f58a5043462ff043433e30427beb0040b9e5c03e4d2e403df067f03d9b69203cfddd903b50ead0396a7180385350d037a6304030ad7390304722502ff747102e0861202c90ae702c4c90b02a06a090271aea0026c63af024d033f02465dad023769e8023744a6022cbd94020adcd201fba65c01f0bb1f01ece83201e7446401d3512501c9db9901810065015369450111f13e00f842f500dfb39c00da7e5f00d111ec00c7764700add05d00964df9007aa233006dbd6c0062f36f0046b9e80028e0b1
  | 5, 1 => 0xb5002af0b3569a50b278a860b16c0470af450ad0ac2ca500aa311090a9eeb0b0a84d9300a4af3200a457d8a0a16d5960a10135d09bb71f609b1b706098e855d098724a1096d8589095f8920095c97bf08cbc4a908a8709a089a7cf208909838088553220859a8f20853ffa9085356be0846936c083ec40c0839f5c10839369e083770670823cf100821969608148c7d07e7100b07cd3a9c07c3cca1078c5085077eaff50774a777076561d2074d3df9072e665a072c8da1072395c106fa03ad06f00ce706e3ae7e06b1448b069582b5068b6d5f06846dc5067030440652ec1605fdfe2e05eb8c3805cdfec405c6da0005c08d8805a39e40059e3353057e5b2a
  | 5, 2 => 0x10f4714f10f31cac10f1505a10e6320a10c34bdd10b7b0a7106a3f0e104ec34910447f2210410b52103d7a550fff86170ffee5e20ff68ffc0ff2299f0ff12da30fc02dda0f91a26e0f6b216b0f4b71540f4a1a590f48992f0f2c69630ed61b190eb7acdd0eab7b8f0e9907490e9767b50e96f29f0e853e9f0e8403570e695f980e53d84b0e272fd80e1a37ad0e0564cb0df77cc10ded2f620dae19cc0da9284b0d9475100d832aa00d6449310d55ad6e0d0efdf90d0ec1de0ceb55500ce9699b0ce1c91e0cdee7280cc4445d0caa1f600c44cc020c3aab380c3920ef0c0b339e0c0a397a0bffe0eb0bfc54bb0b8815240b776f270b6c1c740b689cc70b54e7b6
  | 5, 3 => 0x167354341650867416296f5415ed16a815e5ed2815e2db5e15e2830c15d51eb115c10c4515bbaeaa1591f0e11584a5ed155ccf08154ff281154fe47214e8000114e7932314c4fd5e14c3f93e14abe27d14792472143cfa371421283b13d7aafe13bdc47813b1c82913a06267139c08741397268c1390cb74137c2d0113781a7f135e0f641359247113485d5e131d7faf1307adbd12e5630112dfaca312d3efea12d0517a12c6824212ad16d71297731312976bc41291e9e2128d106e1276fda912680c41126577bb1263403d12592472124123541231fd6b122d28a511ecb09011d4c9b2119209f111762f081175c9a91141053b1136045f1103a3621100eae1
  | 5, 4 => 0x1a9933e31a8148ef1a78bf051a67fbb31a6200d81a5ff3af1a55d8231a5349761a44a7e81a2b8b581a25bead19e9968f19d27cab19c48c3319a09cf5199eaff31998d001198d7be9197ad040197a1f4a1961a02c194f817e1939497518f9b77218eb1e5f18e4378718dbf22018d96f0e18cddbb518bbbd0718b03ccf18ac3dae1894c221188ecd22187c2201184e497f1820f48617fbb3b917fb08ab17e455f217d395d417cdc5b717c48f6d17b8ce2f179cff0d179987af1793671e1791d11a177f8c7a177f21a5177721f51774a66a1771dd6117682d5417565f8f17463bc71745b11f17093a9616d1344f16baf3221699a3a516999a24168dd0c9168991a7
  | 5, 5 => 0x217b0980216e5249215809402139334020fece1f20e6f02a20c15eeb20b0123e20617dd6205e505b2051ce132036a6082028224e2013f3621fd5b4041fa5f62c1f9c73561f9a5a011f51d1d31f4f449f1f48e7dc1f478ac31f435ce91f1ef9571f0cc0561ef91e651ee160cb1ed681781e78fbdf1e512fb01e02d1e91dfa2f271decf1761d59707c1d1fa1181cfb6dd41ce4ba8a1cca8e511cc727f31cb34a451c4883251c4827d21c4757b51c3fab151c3f90531c3896ee1bc771ce1bc05e181babe69e1b9a348b1b94f2e61b81dab11b78a75e1b658d791b639ed91b35418a1afe153a1af7a5521aeebd711ad9cdc81acc64141aca887e1ab828d81a9bb9a9
  | 5, 6 => 0x276d41cd276869022738d03d27327c102706ec0a27025ad926fda46626ee101b26c98bdb26b7baee26b2f6b926aad95c2669dfef260c45242604a701260482d425e486a925c582df25c3c19e25c223bf259d8748257ea70225563b9225500f2e253d766f2526500a24ee964724eb66bc24e49cfc24be125d24ba3e682455743b244bac662448ead9243766ed243614292434e0a22429365223fa34c323f88bd323e313eb23c5354623b5266223a709d823a6040c23a29151239c41e3235ddf1a2347fead23138a0f22ddfaa022ddb79d22cf6d3622c4156e2270a5aa22598275224a36292228381422034bd021f467a921d06bb22199c5a9217df66e217da3de
  | 5, 7 => 0x2cb9632d2c9ae04d2c5810502c4313692c071bd62be682c72be64ef72be5730b2bd7861b2bcdb4fd2b9c5b232b818d522b6b9f372b5048d22b29fb332b1b1dcd2b1584502b11a1542b0f2ae82b0f26172aec00c82acaae782ac2c0112ab898de2a9afd082a72e0b62a41f8982a41e16329e1833b29d0c81c29cb778f29ae509c29aba2b0299d80332993fcad2980bc0b297c9da329751a4d2940648629397e572937b31829315d152924ae82290d647728f6c19628dfc5da28d1179428cbdbf228aa0131288714d728745fcb285fd007285dd7ce284a8d312843be55280a71e527fff0a327d009d827c97d5527c61d9b27abe46027a75945278ebc962781d492
  | 5, 8 => 0x32a9ee3b329055e0328f74f2328dae3d32854c4032590bee324e2003324c81b6324c15993237f8b6322947023209741a31e7201431dbba3f31b6ce3c31821c28315d6ac7315446973146acba3140c86a312df2b23127c629311ad07f30f6ce9e30f2ef3430d868b830c8405d30ac5a2530870c08307a2d6d303283863023889f3000737e2ffc3a4e2fbbafd52fa560872f9b49332f0d5fe62efbce0e2ef611da2ef255e42ebc1f842ea827e72ea125d02e879ce22e74b9ab2e554cdd2e4552c22e3ef74e2e277bb12e096ae02df1f4b42dec8fe52db8bdb72d93b73a2d893c432d60d1432d44662f2d33f3a02cfc860c2ccd0ccc2cc4e4ac2cbf85b22cbcb204
  | 5, 9 => 0x38c714e138b4ac7238a8473e38a4566b38a299bf3869e87b385169b63841a8ac3819ca1a381365d7379e805a3794a7b1379188cd379185bb378105f3377561f43753e6fb374e919937341e1a372349a636f9bc9336e5d81936a2726a36933844365e67bf364a65373639c87335c1a76a35c0df5a359b51be3589950e3587fddc3573f05d357141bb3557eef3354c51eb35359acb352c94643506cb9934f4396534dd7d4434ac875a34a82d83347a79ea346bd55e340355c633f3041d33f11cf533e0f8dc33dad84e33d47e51338798ef337b2de333628bac3349b3cd334713d73341775b3312051c32fecc2832dec13332ce9be132c7ec5c32bae9e632b5ef56
  | 5, 10 => 0x3fba400b3f6237023f6169243f58f37b3f1d071a3eeb3c863ee7dbaf3eca7f1b3ec773563ec2d51e3ea651933e91c23e3e8942a33e7fb2713e45665a3e375f973dfd270d3dd5c3a13db835cb3d9a5c943d6dead73d6962963cec37833ca217a93c6e3e593c1ac66e3c06da5a3bf259d33bef1aae3bd15cdc3bc134243b9ccccd3b86e42f3b683e9b3b63fd383b5b02733b473d2b3b4465e43b3737263b12969a3b0908563af8b9f53af4f9773ad503b13ad2da903abe6ec83abb75a93ab728c93aa8a4b43a734e2b3a60c4083a2e1e563a1819e63a15d73039edf5e639e2dada39dab8e339d0083c3997f5e039821d77395dddaf3955954f3903a1f138ff3dfb
  | 5, 11 => 0x4540b842451658b9450c6928450aa32744f7376344f1285944e6606544d7a1ec44ba8c36448888e444803b1e4471e89d446c34c4446b7f90443aa94f4431bf584401a1fb43f2cfd243f292b243d871e843bf1ab243b6a2d143b57af643b42ae54397dfd04387f7fe43761657436ddd84435e36734343dfd1432af3d942f4338742de5e2c42b2a86542972f6242589e1d4251b6a8424f9a11423d5e6242349383422c26904224507f41ec83ae41a5fc73418a10d84182c4f34178c22c41774744416427d0411f494c40f715fb40beb2a040962441406028154054e3bc40537c25404e068f4044013c4028fd09401db6e9401cc515401626b43ff937e63fc3fafb
  | 5, 12 => 0x4c9de5464c9659ce4c756d314c2928c04c0a832c4bf59fad4bc9954a4bc437af4b875f334b5fbe294b4e657a4b459c0f4b4584954aff98144ae48db04ae176cb4a81ad774a47a8d34a40841e4a29b1404a289c8c49ff7a7b49fea78c49fbb22749ed10cf49c3e88f49a96a0549a73e5149a03ce54969128049434c2e492683a148fa85fe48e8eb0a48e42b0c48d8da7f48a0ea5d489ff4c94865cc90482bcdfb480d25e647f1dbfb47d50fc0479391a74783510e4780a9b6470dc10546ce13a246b9432e46b30e7b469739d84685a71e4683cf0f4682e5fc467f726246768ddc4648eaee463d408c463a4f2b45d47cb9459d1307458af45945775798455068e5
  | 5, 13 => 0x540b3a485402ec4453ed7367539a1dfc5386c722534282b85329c9b6531f5933531a8c8e53163cb152ef999852ed438f5277edf2527444fd5256fa5152556e5d522f97ac522b2034521e4058519dcd605196a5f9516a599a514dde9f511ddad95106a73f50f5ebd850a442ae509df7d2508de730505e61285042c5b050343b925024e848500748dc4fb69ad04fa925fa4f7bc6444f79d9914f54a8004f4e11aa4f25fc794f0385d44ee7aaeb4edb80684ed555724ec84aa64eb2811e4e9b421c4e4b83ca4e400b954e34862f4e297d8b4df0343f4dce5e7b4db062014daef6384da3234e4d8acf384d781a2e4d6f6ee14d49f6cd4d2f3b5b4cf295da4cb81c67
  | 5, 14 => 0x5b2009505b1788e75b068b495b03e2775a3d69a759f336cc59f2b5a759c7c4f3597fd90a5978116f595bbdc5591d628158faa0ea58f6869458e3965458d9b5e058d00499588d12a5583ad689582ca8595820973f57f3522957f0eab557ebd2d157d86b6a57b623cb57aea03157a380a0578e8c4d5772955b576b801d57602c46574f1659573883095736081657323dd65723148d571adbba56fe2414569d523c568dcaff566b335556515c6b563f8e90563f579856387a9e56332d15561fe69f560f877a56063e0455a92d3c55a53cdb556c848e5551effa5524f526551c7e96549ab1f954981c4a549130af548a34435481e3a8547ab6795462d1f854623760
  | 5, 15 => 0x60cd755f60c5302f60a27aef607d4a41605f70ec6038497f60316bb85fea0c405fc9b8175fbbb20c5fa485085f976a9a5f95ebf55f8526a85f32ba0d5f2ec9ac5f15ed7c5f0730085eef1fc15ee400d15ee1188d5ee07ac95edc89965eb6de985ea0f3f85e8229055e6668c65e5377f15e4c475a5e3687315e246da55e13206c5e12faea5e0879a85e0075085dee139e5de613ee5dd19bec5dcbfecb5dc349f65dc1dcce5d79f2535d70f2075d66d3b35d66bb925d4266ff5d1b5e3a5d020f7a5cff6fcb5c94f7ea5c92102c5c894c925c70c7df5c255f955bfac0175bdb4f1c5ba2185b5ba1c5cd5b9b6cdd5b744dcc5b69fe765b568be65b3adf7b5b292773
  | 5, 16 => 0x66e956c566d45d0466d1d78966d0c96266bdcf3266b004ed66a92efb66a4788c66a2d8f86682b67266805828665f498e66299a726617290e6611064765f1869a65e9cb6565e460ba65d0aec26567a6426505381d64f4f7e664cef63464c06e05647d42b0645f8bfe6457fea96415aabd6403262863e3643f63ce987f63bde542637e327963538e89634f9fc86332fbc962b06ff1627c4e106278cad0626d415b626ae79a62441bf5624212dd623b26d4620eb85361ef0bcc61df44fa61d63e0261d01e6f61c370b761bfc9e561bd284961af866161acb49661a33805617496396166be91615b32e16126a2456125464c611799856101e39f60fe170c60d63e5d
  | 5, 17 => 0x6e23b4606df8eaf96df887eb6de43d376de052896ddb9c206d3d96246d1a1ec36d052e766ce44d016cd1d64b6ccf6a816cbcb9ea6c9128956c8c848a6c7207d26c6e8f346c5fc7b66c5b833d6c3e11d46c0c97976bfadcc46be9f5b26be73dfe6bb0146f6bafab566b91fc426b8843976b05331d6ac4d2bf6ac264766ab7f7f36aa658e66a9d2ed46a6eb1806a3e88af6a0df2e569d0777d69b75f4d699786ad698885336981a04b697897b9697828fd693d3ab86930d1326923707568fcc19d68d84a2968d611ac68cebd2068ac489f68aa24c86887003368764ec8682ee774682a358e6821219c6819e3f467da150767d83fa867558b9c674823b86729b6a3
  | 5, 18 => 0x73d0786773c9b47f73c0bed073a7539173a2e5997345ade3732478eb72fcf25572e73b7772dee0e172b1e96c72a41340726c2cc07265b548724ef927723c5f6771f5c17c71f52a1871e4e7fe71d9632d71d4c8c971c81bdc71757c0e716d116f71518b4e714aded7714051237134576571010fa970db639570d94cf870c6f7cd70c5932370b88fba704c89f970333356702c65c970276b397024f955700c43436fd891416fa974996fa870506fa4f8f26fa07ee56f943dfe6f9224246f8a92e86f897e1e6f8377566f8293386f7f06286f7bc15e6f6666b46f5e1e546f58ac656f54cec76f14abd96f03cad56efe5fad6ec664656e9f6e956e9d0ffc6e5226db
  | 5, 19 => 0x7d8a18457d6d6fd97d5364547d0a1f3f7d04643a7cecb8da7ccb9bd87ca90bda7ca35f617c7147237c42d8307c2e4fef7c294b887bb1754f7ba48cc47b7932807b10c84d7b10b2087aade1d97a9dd1b37a8e145779fbbfed79f5fed579d7831e79b3ca7679b06954797f9d747978563d79637a83794d3ab3794cd6c578f2616d788c9a82787a84397851cdb378340cab78269ccd782387d477dde28277ba619f7786e83e775727bb77492ebb771aa37076c9505676a1757f767f53fb766dd9d2761c33717607fb1875f5baf375f2beef75d4b7b9756ac0077561494c7511d06874e6ddd774d6fb9074bebb8874bbc1497496695d7480ec9a7453f4687426bba5
  | 5, 20 => 0x8638576e85f2b59085b40b6785b261a2857ea1c985602051853fe66b853f64e3853cbe23851887e784e22d2d84dbb45884ce66cb84bb0a23845944e4845107428420067583ebd20a83e10bfe83b77f3d837ed62a833f7d1f82fb2d4382cd2a4182b2342582a66e4b828a3937826bff99826768cc825bb9c88231b1c581b9c1df818b713681421c7f80e3313080df596780d2182980d0e78280908ffd808d1e108060880780274fb8801064c48008ab457fdbe87c7fb227227f9d9a8e7f9af0d77f938b417f803af87f3ebe857f3d43c47ef947637eb64a9f7e6e55957e5cb21f7e5212197e229cba7ddea86a7dd139b57db57d1f7da3a7c17d9c1aac7d99ff4d
  | 5, 21 => 0x8ced19f68ce3ab0a8cb5b8808c73bc5a8c72a9c88c55f7088c22252e8c0ec7098bec36c78be127068bb570bd8ba602128b750d938b4ce89e8b4a493a8b3dfa618b373a158af196578ad645ff8a66f02889f3a54289f0801b89e6e91489c8cfcf89c74f6d89aa32b889a7e22189a4b95489945f81897e285289784be8896e5d71895ff210894c39ad891321608910d47388fdd8fb88f9921188be90df888291648866e8fb884eda408846eb8e883df4c9880ef566880d5dcd87d060ba87b7a20c87ab3dcf8781eaf58753efae874c65c587446e0a872a111e871666098713585c86f8d42586c500ea86a2e0ff869a6f768697ff848684ca438682a1928651de0e
  | 5, 22 => 0x963fc2349620ff6295f6488195c43b119580853d957368819542c4ac952d74b09505812b94f85a8c94f7a8c69464961594124b9d9404ab0d93f3ef0093d4e7d493c1333c93a372f9938b8063938239d5936ec4ab9365297e933f8aa39336978892f0c14492e074f492d5638d9288cecc9249eb1c9202ac9291f069a591f0522b919ab0b9918eabc3917cd6d191482cc89116a5f490eb51b490d499b790abb4419057b56c9057210d902ad3518fe2ca768faa80c88f9c86108f838ba98f532c078f5104358f12d74e8ecab4958e971c6a8e72e0288e5dc2268e510a988e0f73b58e0f735e8dd17a448dbea8048d936f1f8d7409228d2a747c8d0a14d38cffaaa8
  | 5, 23 => 0x9ed775ef9ed0370f9e8f89389e85e7319e5ac4ca9e038eb79dfbc4c19de38aa39dcbe9c89da2e79b9da133269d89c85c9d29a8019d1600eb9d15d68c9d07b4199cb1b8009c96676b9c30322d9c0c7c2e9c0536d09bf3a4e89befdaa89bdda9c59bc27b7c9b7034229b6363939b45e0bc9b457f8f9b0629589b042e0c9ae9cf6f9ae861949acbcb0a9aacf0529a8032519a6815039a08d7e69a038c0f99d7218499ccf8b19982b887993f87c79921c20698f2902598e8418198c054fe98b2e55398b09bd998755e5a986ca0f49822c9c897dcf96b97d43af397cb8bc997c5b14e97af4aaa972f2b4a96d2e49996a1b01a969d78ff967a7701965f0e5e9641807c
  | 5, 24 => 0xa804da1ba7fed1d9a7ed0c0aa7bb3ca2a79ed657a776b162a76d0905a73d25f9a6f31c2ea6ec3c3aa6e333efa6d9448ea6c118bfa6aeb69ba65877c3a634eecea62ff43ea622c700a5bba9c4a5418920a5232b30a51ae4f1a508f5a9a5025242a4f2126ba4e78546a4b3473ea4a7f79aa4a48c63a47c6982a44cd51aa415f46fa40110f0a3ed37b4a3cbb050a392d076a35b4748a30ebb7ba2cd3f08a2abb070a298961fa27a61d7a2397a91a2378f25a19ea4e3a165c110a15905f4a10dbc22a0dadd9da0c11baba099612aa0621ceda0373f3ea02aa6a0a0216d4ca00c96459fffc7a69f8da8d59f8120be9f60a5999f5e688e9f1d6e2b9f17c4339f03452e
  | 5, 25 => 0xb1920538b151267cb1438affb0ea672cb056a2b5b02bff24b023654fb021a36daf937f00af80df42af63f5b8af36a01eaf016525aef8b75faeed5332aeb1ff47aea5d348ae571483ae4ac8dbae40da52ae2b57e2adeb4ed8adbf2e58ad7b3d65ad6e8a78ad57ce57ad2b25bead0ec8beacfafa01acfa6494ace778eeac8627bcac821720ac70feabac6fdb90ac226bb6ac10841dab8f745bab79c3caab705e15ab25fdd1ab212349ab115ac4aafb0adbaaef66dcaad76171aac68f3aaa6de27faa444725aa2bf8a5aa24ae58aa085758aa02ba70a9df2c47a9ccff20a9b9b615a9af8db7a9801edda9594fe2a87f4d08a86f30f0a8650ac7a84f0119a817d4c9
  | 5, 26 => 0xba666e8dba5397e9ba4db32fba3b70b6b9f31992b9eb8063b9b45413b9a03e1cb9655c2db8ff329ab8dea409b888bb84b8320912b8209408b80331aab7e0f65eb7bad9f3b7b4bc97b78ca045b77060b9b74af9eab74ae270b720f820b6ebec0cb6e7e26cb6de086ab6c7bc3eb6c5180bb6835ed7b67314a9b644ffdfb611344ab5e354fcb5ae986bb59e7a8fb5984a14b5831eebb554fb6fb553a589b54a3c2bb4c2b3b5b4bc0110b4b61ecfb4812b6db4805ec0b462ca4fb42d35c8b3f33ce5b3e02154b3d820a7b3cea813b37f2cebb3678780b3363598b31ebb2fb2c145c2b277db80b25735feb22dd033b2144e3db204a21ab1d33636b1c37187b1b000b3
  | 5, 27 => 0xc58eac43c5873b78c5598d3ac52d2566c4fae7ccc4d94947c4ce0196c4c5c8c3c4c56b91c4bac1adc4b5e9edc49960efc471174ec4341f10c42d25abc417fcbac3f41d75c38ddd1cc379ea9cc376696ec34b2151c33b1989c2f94788c2ec340fc2acb795c2658006c25eb792c24096bdc23a2624c1ae8b17c1a0d4b4c193f676c118ff0bc0f1d076c0e6016ec0de76edc0d7dc72c0bebb1bc0835bdfc02ad9b4c0009fbfbff80849bfef9768bf840341bf5394fbbf1bdd2abf0b9df5bea116d3be6e0626be05a07ebdbe8e20bdbd5562bdba8906bd11bc2fbcbd5116bc5dcfeebc06953bbbda09c2bba68685bb872acebb5f1251bb120e6cbaecfdeabab65f5d
  | 5, 28 => 0xd0cc545fd0c0a467d0b7289ad08a58dbd0739d65d0573278d055004ed00c1514cfe4318bcf6298fecf38a37dcf37b576cf1571c5cf0027a6ce9fdb47ce8821d7ce6d9ba4ce192ba8cdd48f17cdc1339fcdab2741cda894bdcda54464cd6cba8fcd2d6f28ccee0621cce32504ccd401a7ccc7328ccc8ba13ccc7e8b7bcc280078cc0aede7cb6fefc6cb65d7b9cac68ebecaaf8483ca71268bca624cd3ca5909e4ca175724c9d38d1fc9abfbfec96b9981c93fc8a8c93d078dc8cebda7c8ba08b8c8a0a3bec85757f4c81e8b00c80cdf47c7bc77c0c7a8dc54c79faf41c73c1980c6e9c7cbc6e81a83c66f54dec63ff53ac636fb88c60a2f2cc5e7e807c5d8a381
  | 5, 29 => 0xdcff24b8dcfb3676dcf43356dc7e90efdc6f08a7dc6209d5db8253f8db6d40a4db4e45bedb2d64a2db07620ddaebe84adaaf78a3da3b8193da1c2ec7da00617ed9e53f81d9b59828d96b8b82d93fbc6bd90f5f3cd8f1a5c0d8e9aadcd8ddf73ed8ad6834d87b9ac5d87723e1d8750113d84a32c7d82dcd05d789568ed758d898d7028302d6c9a4b0d6c77d81d6b30bb8d6aa1960d6869c4fd64c4895d60d4d3dd5de1cd7d564c410d5335113d5132cbcd4ef66f5d4ed0061d4bc7e73d32f5880d3149dd0d2b4408fd2a75bced29b4c75d22462b6d21fdb29d20974cbd18b0eb7d188a800d183c780d17626f0d13287cbd0f23177d0eeba19d0d15a94d0cd387d
  | 5, 30 => 0xe987b5f0e946bb9ae92ac8cee90a71ece8f2b672e80747dae7fd5a51e7eeefbae7b889b8e760b540e7544335e6e0d54fe6b566d7e6999899e689260ae674853be60b732fe5f1be24e5c52152e56fc664e53a56cee52cb885e5014064e4230253e3f02f72e3cbe800e3c9f3a6e32e2aa4e31751c3e3038306e2d1bf48e2a9997fe28bdda6e2786495e258eb09e247652ee1d3735ee19fd0c4e17474c8e16f54d2e168e73ee15fa44fe112e299e0d1b415e09423abe01a66a9dfd58825dfb816bcdfaaf674df7594b0df687d6edf68760edf5db2e9df044568def97c64decd975ede42b3ebddf6544cddc6ec69ddbe023ddd8c9957dd7ace07dd2a3dc6dd27f092
  | 5, 31 => 0xf7de7961f7da8454f69af11df675020bf644cb26f5ec46eff5a384f5f5663a3cf50af463f505b3dff4fceeb7f4eba7e8f4927403f36d5f18f32ce4b6f314b155f308b18af2ee3891f2a1087df2361b9ff1fd79a8f1f9107bf1e292c7f1195df9f0fe0168f0aa8fe6f03dafdeefd1ac17ef849933ef34ed6aeef9ceafeec2a25fee660a38ee5c391aee545f0eee2edde8ee1cfb4eee17d69bedf6f279ed90469bed841224ed72b394ed6be655ecd5719becbecebaec9ee637ec96a9c5ec65e5e2ec344e34ec1d65c0ec0b21c0ebf5268febb3c33feb8dab18eb65c944eb52c530eb30aa3beaffc986ea8e74c0ea58f4d1ea1f9949e9ff25f2e9f6ed1fe9aea878
  | 5, 32 => 0xff742286ff658ac0ff1134bbfebd069bfeb87985fd61134bfd3cc01cfd204898fcc0ce7cfcbeb881fcba3e74fc9c52c7fc8e2292fc802643fc77dde3fc767265fc442f6dfc29f5fffc2679fdfc1dd455fc1292b6fc087f42fbec61ccfbe4196cfbb92e24fb89c5edfb74a62bfae1d24cfa866096fa5d3967fa4c4865fa1ec1aafa1ce5e7f9fca67af9a5efbbf8cac345f89a4bd8f88275edf85e79cdf83617e3f81ef2ac
  | 6, 0 => 0x2ebc08402e965fa02e1207e02cb45d902ca179d02c05ebc02b2750c02a9033702a54d5502a14502027bb60b023b679802290db2022240c2022113f6020d98fd01fd2b5001e272b901c3658501b7e04c01b4e0d3019f9fea01992da401987c130193a9450193729f018b4e1c0188a14c01810065017d1d81016f712d016155c60152833a014462b401404cde01369ad20134d07101326dc60122c2ca011e145000ed060600e3110500de66ed00de62c000d6e53200d0241b00cf0a8b00b46e1b00af0fe4007a4b7600770e1c00640830006192e9004d06550037391e00339b29002c10c900286f080027034800251a7000206cd100178c27000840e50003e36c
  | 6, 1 => 0x6c0c02a06ae6e2a06ae389106ad660c069db9e5068d65860687ff3d0687e7c3066b415d06576d9f064f0d60064bea6c064710f0063b46490637717f06324651063133c70628f15f061b0dbd0614ecff05eb8c3805d9e89505b3df9505b2258c05b019fc058a093a0582053205723f95056fe684055fb59605559df3054e399d054ad217052476a6051f9e6204fbb1ce04eeee4904ecc5b404dc919d04ce0d4204c0243e04a1cf6504993a0e049200c20490aadc0487417e046d019c04678a0c0436a935042ca8f30413a5ae03fbff6103c129b503bd641303b6cb8103b5f900039cdb3d0391c3dc037dcef603752fc1036a3b1b036309fa035f0a50034c220a
  | 6, 2 => 0xa81c3f50a60581e0a417f970a4112a70a3705fd0a30290d09c9d75709bc3aae09bc1b7609a9f9a209a891b909a7e2cd0996711c098a3e27097e2b560976e95d096ac2bd095c7b4609557e84094a1888092885b608fc2bad08f516a208f1596608ee206908e725f508e2b90508e1e75408d7f62e08cfbcf408a714d308a2618008701a6308443150083fe7f7083cdd55083bf87d083bc40808360f6d082d9c3f082a87dc081b10bb0813ae7f0803285207fa021907f7c27d07dbf3a407d4e72e07cdc59907c3084707af03ba07a00cf7079b2283078a3ba8077eaff5076f38d4076b023b075d4f8007567c710726107d06fb0dfe06f6773106dc02fb06d50d02
  | 6, 3 => 0xe0037cb0df562cd0df41bb60def00750debf8620dd9d9b40dcfe8e30da70b5b0d9fe2d80d971a6d0d8bb44a0d8a25bd0d88a0760d6449310d635d760d4ca1550d42a5d10d32443f0d271b8f0d1b66df0d099eb10d091ee90cf78e590cdde8a50cc1ab6d0ca3b99e0c9e03cb0c9c6c320c8d692b0c8498480c7e63380c7b78110c7393fc0c6fbef80c6b6f1b0c5de1bc0c53a46e0c4ec1820c44cc020c420c770c34688b0c30242a0c2757430bff49820be2fe130bb91f830bb177330baaa0c70ba5746e0b78d53c0b738e610b540f4f0b27af7e0b2556510b11aff70b0f09970b018dc00aecea8e0ae6e89f0ae4a2860add5bab0ad9f61a0ac430210aa31109
  | 6, 4 => 0x10d7021510d0fbc910cb6e5b10baf95710b44fbb107e4240107b452c1070d2ba10528e1210447f221035763b102ed5c9100b031e0ffbc06e0fecdf6a0fe6a37e0fdc0d9d0fd9579f0fd7a78e0fd2dadf0fc6487a0fc0eb6d0fbe039b0fb3e0b70f948a020f90715f0f826b540f80a4bc0f7f5abf0f7cd7d90f7ba1530f7519090f5fc1c80f5e37480f52644a0f4660060f354cad0f350d9c0f34cc290f1cca940f1a7e4a0f15ea020efdba860efd143c0ef5fe8d0eee06e00ed7c66e0ed48efb0ed212710ec8ac640ebf7d980e9b21ea0e97c6920e950cc50e909a4e0e82b3a70e80c4d40e7fc3e60e57de340e39411d0e2c4fe70e236de60e1a31390e089d1f
  | 6, 5 => 0x147e59dd147a29681466efe7145d56a81453ceac144dbcf21437ed1f14160ae31412ed80140b06e9140308f21402ce1613ed2e5113e23a6c13c092ce13b9160a13ae1ca1138c1538137f2909137c2d0113782c671370ad281359c2fa13594b7d1356f6c51356f62f1355020d134566c6133122c8132a8e5b131cf75d12f1f22812dd7aae12d4fca012b8ee2012b03258128826a412807667127ea373127ae637126780bc124db6691231a2c71230a1a4122f944f122d9c7a12293962121740db11bfbf4211a2855911814f4e117740bc11736dde113d7c9f113c04951113e75b1102cabf11020bfe1101a9f610efe69d10eb906a10e3223210e04b6610dd5fcf
  | 6, 6 => 0x182e6110182ad8f71827c9911822ce88181f90be1811483a1807df9d1803600717dad0ec17d0f6141798a2d5177726fe17700f1d17678831175b9053175337cd1750d3861749e49a17483aea173f9e60170d0110170c44ee1708cc4116f97d1316ea488316e8856016e8104a16e43c8c16d8f98116cb7bae16a03c91169e0cb31672243c166496b21654c0e9162fb6b41629bf1e16269e36161f490715ec767f15ec3cf415eba26715b821ea15aa8fef15a05b9a159d43c4157a60191576f6ef157400db15671aad154ff281154d0f7a1523a3a71515303f150c972314feb80814f11b1f14e7932314e730c014bf30e014abe27d14a7ce2a148b048c1480f2c8
  | 6, 7 => 0x1bbe39af1b983d231b87e22a1b867ef11b7ed1a01b6aa4a91b652f131b37858c1b35418a1b30be7f1b3022aa1b2fcb0d1b2c87641b1428071b01ab191ad1688f1ad10dd31ad0e5311ace2c9d1ab0654b1aa2dd0c1a776a891a751d3b1a6c7c4b1a5597311a5349761a0fc6861a0b0e351a07225119f8594b19f3da0a19d27cab19d2750819d1e5f519d1d31119b9c86819ae2bde19ac26f119a16fd419a1561f195c8ede1955839a193dc56b193cec43190e61f91905d82718ed9e0818e3578118db266018be9d6e18b1474318a20ef5189f37cc189ccaf41893b9721885aedd1884cd4c1863f639185ef77b185ae16018592bce184ea58a1835ad331831bc00
  | 6, 8 => 0x1f691c4b1f51cac31f36746f1f3378981f2136de1f18084e1efcb5a81ef848c01ef29a861edefa921edeee741ec835521ebd513c1ebd37241eb004dd1ead30781e8836641e858ed81e8326d91e80c5321e75a8d01e6410201e3e34531e0ccc551dfb5b3f1dee47c81decc8181de94efe1de034c91dc9d0e91d9c84cd1d967a6d1d819e8a1d774fe61d5630fb1d434f141d2b38e21d27283b1d23cae91d220fd71d1d2e4f1cfbaf591ce59a101cde8ede1cd190ec1cb1d82d1cacc9e61ca543ae1c990af51c84dcb91c7b50541c6a747b1c6349581c60f2dd1c5d8d6b1c54d4081c46daad1c3671d01c202a571c0437df1bef98451beb5c2e1bcca38b1bbe9c94
  | 6, 9 => 0x22729908227265bf2251a323223a479422324d842230418b21f4020621e8844c21ddd91821b8b66621b0fc4321ac5ace21a862e22196c27e216a524d21626b2f21601372215005f8213933402137dc8521217a902113174b20f1150220dd57af20d68dd620d1c7bb20cdc46820c98af420c5b80720c1d88e20b96cb620b43b8b20ab49be209d5622209445352085e00c2084fc07207ee90d2072123120617dd6204521a92035c67d2031d4a12025a83f201159622008f3f01ff6e3521fdf72df1fdd5b8a1fd48df41fc75e2e1fc2fb0c1fc2facf1fb5a8b41fb169371fb0a2b81faf889e1fa8e5e61f9f843c1f9f4a891f9c9c491f9437cb1f776ff91f6bfe6a
  | 6, 10 => 0x25f4cf7525ecb1ab25d2d38225ce92e925c73a3c25c3a1a225b5ee6525a43b4625a009612569ec022540d9c425286f8f25109ba5250dbe6f2502ca7624e49cfc24dd760124c394bc24c1d85724ba41d224b9b50524963a3224957799249238b0247f04cb24786455242e1a1c24102f232409f1ca2405c9eb23ffeffa23f983c623f0030323dfbcba23d0a79d23b8b1f62391f3962387781823790b0323770d282371c21e2366845423612465235b72c6235004a1234892ab233d68e023347bae232ddba9232250dd231f67f0231e979d2314f596230d14e82302ac4e22ecd75422e9d32f22e875f322e872d422a6f5ce22a45b7e22929d1c228ad3262285d797
  | 6, 11 => 0x294d2aca294cfc67294baeb32940a60f292267742911bc602904077b28fea70328f29d7b28e9706828dbe37f28d2a73828c9e41128c0b71d28add40428a9955728918eea2890fa70288b594a2888647328605ff2284b22422826b02f28248344280d677f2803937c27eb7f9727c7a2a627bd31d3279fd6f9279dc9e0276d41cd276ad258275c4d6d2759c87727571bd22751c62127447983272bf90f27138572270cc83127095f1f2703085a26db603326c888f626c7bfac26c69d8a26b3897126b0b50c269c37b226979a9726912b132681a152267e9de1266e79722647964b263f88552638f0812635f96b2633cdd82607b18a2606aa03260482d425f6fbc4
  | 6, 12 => 0x2c400a472c3c2a0b2c383bc92c3138a92c3047a32c2de4bc2c05bfc72bf945aa2be51c142bdd4fc22bcb74282bbae7b22bb88db82bb7121c2bac0dfa2b81b2612b7596842b7589ac2b6b460c2b51b1bc2b462e342b2ef05f2b24dcdb2b1fa81d2b1d4e462b1d20a22b1b1dcd2b02a4142af7fee02af2bb602af2aef62ad781952ac2c0112ac04e7e2abf02a32abb97282ab3b9702ab269bd2a8d33462a8989cf2a895c2b2a76b7a32a6e05f32a5b31222a52ad972a4edb202a410c032a3cb9142a28ed9d2a279e9c2a12561229ff2df329fb99f129e1d1c329d0978529b8c39b29b6e05029b57d6a29afdf62299ae6332998040e2993da25299160a7297d69db
  | 6, 13 => 0x30a4e23a30a458f6309ca9a2309ca967308fe10a304efedd304208a7301e82c03019d51030195ebe2fe09e442fdd8a832fd128fe2fb986ad2fb3cae92fb031ae2f9036d42f783a892f76d15b2f67f00f2f5c75cf2f2dfb092f29ea232f25c2362f1faebd2f11ce2d2efcf0e42efac06b2ef51c0f2ed0146a2ebd2d822ebc1f842eb67bb62eb3bcbd2eb29a032eb1aa0b2ea5122a2e9ab83c2e91c8d52e914b562e689e162e6729972e6702d22e49a7e52e48c47a2e10f3b32dfce57e2dd4e72a2dcfb9552da769d02da6fb802d4d42432d446bc82d1ee6e92d0310582cfc85fb2cfb95b52cc99eaa2cc6f1da2cb7d35a2cb0a94f2ca201f52c50cb922c4c43bc
  | 6, 14 => 0x33f3041d33ef1ebf33eb61a033d7400233c5ae8333a9881733a269dc3390bc793390738a33906a46339057333381f22b33812019337523533373aa09336dc05333699c503350f2573344a27f3320aebe331527633310d77432f8806e32ee424b32ea3d9132d4cfde32cfe8b732cd88a732bc9c2f32b02a7832a03cfb329cedcd32959be4327a5d3d326b2ff73259f58a324fab8d324f2cb932350550322a6271321b1bbb321a9d1231f9ec6f31f6318631f2f23331e69ed231dea49031d92c9f31d41a0231cfb6a331ba3423318972f93178ba3e313af1c63111258531000d1030dce82e30d97b5630d4615430ce2bda30ba646d30b17a1b30ac5a2530a5ec91
  | 6, 15 => 0x378e05cb377ae1c6376bf14f3757d936374bada73747122337444d2d3735c8df373201ad371a7a43370e1b03370a8bd53706628236f58f0b36c5d75636b7e93036a896be3693b07f367cf4d936532b7b3644fae0363eb2db3609418d36006a1235e034e135da1d4635d2996435d15cc435cbf9ae35c2375735bac57a35aaee6435a4236b359f8af7357e7df23568f3a735685ea73554922b3548bdd435487882353fba003539ad4f352be58f35225c573520e6763517cfc93501f56234d4c1aa34c52a3934bd92e334accbb7349af6a634872d0034707a47346b04793469bdd83453fe80344efc1a342c21a0341f8b73341df167340feda7340ad4fd34013a2f
  | 6, 16 => 0x3b86e42f3b7ead863b76f0d13b6b5e5a3b5c29143b5542e53b5426703b4827133b3d98653b3295243b2fc1de3b21acaf3b0520343aeac31b3abaf6e23aab984d3aa7cbe73aa042af3a9d2aba3a9c4f2c3a9045393a8fca833a49e2913a1e588c39eb43203970dedf396229ae395b83cd3951c21a3948e8dc39452d34391fa22c3919a76839195e083907309138f1d8b438e92c0438d20b2738c69dea38c4bb4338c2ae0338bde5a538bafe1138a299bf389ecbb3389a2e3c388ed0c038881a8b387ea8e03874ecb4385283713847ef3f383cbe8738380af3381de186381365d73807b5d7380669c537fc8ee737fb0c4937f4561437f046b037c8003637bb2489
  | 6, 17 => 0x3f2a9de83f082ffe3f05163d3ef280783eebb1d03edcc1943ed17afe3ecaf7103eca7f1b3ec4aef43ec19e863e9ba10e3e9216923e58a9da3e548ce83e25e9fe3e0dbd333e09c8333de5ef953dbd6fa23da30f8b3d8e40ff3d8763c53d7b1e3a3d74ee713d6e86593d6dead73d6be33b3d40ad653d19e4043d07c5563d0634503d0523eb3d0025ea3cf737a43cf5799e3ced66863cdb8bde3cc3ebc13cc117773cc00b543cb5a5793ca8eba83c92400f3c84fb953c7a09043c7117f13c59a20f3c505fad3c267e563c1cd6e63c1baeaa3c1b4f1a3c153f903c0c17e53bd8b98a3bd7c6e73bd3af183bd15cdc3bca152a3bbc9b363bad0cab3ba2eb353b875858
  | 6, 18 => 0x42b3d5c142b2a86542a92efd429a2d894293c9cd428df6374279c7414272e9824267f9ab425eea6c4251b6a8424ec47b424e4814424c63c7424a957c4249976b422c269042214f454217fedc4211a75c41f5c2b041ec95d841e7f1e641e0ffca41de7d7f4179605541696cca4168b64f416427d0413a7efb412f00204125bf1b41255426411f494c4112b10d40ecde5340d7d0bb40ba44b840b99ec340a77410408a2554407e839f4056634c405396d2404e068f40487bee4040431b4039b266401a7f1a401a33544019fb673fefa1e03fed31ee3fddc97e3fcc23803facb2003fa938553fa11cd13f78725e3f6124033f5518d63f532a5a3f4b94213f33f64f
  | 6, 19 => 0x46327a97461d776d461c5ba145fdbc6c45dc1bd745c9875545c1f99e45bd816a45a84da4459d261a459c03bf458f13b5458c8c9e45881ac84582d6b64580d7cc45750fd345720aed455d3be9455d0c304530c94445294c424518a0f145185f4345126a4444fd82e444e71c8244e3cf9a44e0d84f44dfa6ad44d0a35944d080bc44b9e81944aff9b0449d04cd44985a12448716ae447ea5cd4453bd444446c8c1444315794442b9324439f40a442a671a441c35394411f849440392cd4402cba643f2af2d43aaeb8f43a7e55d43a7924143a4ce5743980d184378f47b436fce5643302538432eec97430f95464300273242fd148b42f42d4642e991eb42d5363d
  | 6, 20 => 0x4b459c0f4b4584954b28e5914b0896504affec194aefe3234aefb9c54ae4b7914acc340a4ac609ed4ab9853c4ab7a7694ab3d19d4a7d8f384a2eeb004a2d22c64a1ebf3249dd0d9e49db544449b6971949b14a6e49a37b76496fab89496cf15e495bc6fd4951d68c4939abcd490025b348e2f50e48ce3eb448ce2f5448c3483748c32d7548c119774892cfcb485fae69485e66714843fb3a48361bb2482f83c0482e8491480d54e64809bf8a47eb1a7447bf7b4047b354ad479af6a8476a4056472da969471f903646f48e6b46edc5f746d61c5446c9348946c41a9446bcf0d046894df54676f3574670fd08466da790466a14994653633746466c984638dd74
  | 6, 21 => 0x4ff2ab694fd3534c4fc1cc3c4fb7a7864fb08b784f9ff8c24f847d954f83bf3b4f470e3b4f3069ab4f23ef074f21f2f94f19d2924ef7dd484ed7e7544eba0e1d4eac79524ea78cac4ea665894ea290134e7ac3544e6d767a4e4d8cf64e42f2914e0141004ddf08064ddc66ad4dca47ff4db9c87f4db3ea7e4da97b864d7c22954d7898224d76c7014d71d1f54d5dcc0c4d593f154d2fb2234d13305d4d0bad674cf0c83f4cd76c3f4cc65f984cc2d4cc4cc0200c4cad99654ca8c5964ca8b5f64c9bedac4c85078f4c7a2d574c6f8e124c17c58e4c16fce84c06be134bcb27e54bb377b84b9b91ac4b93689f4b8d530e4b68025a4b66fb524b6463da4b625cad
  | 6, 22 => 0x54e40eb354daa3a854bb607d54b8f683547a466b54609b0c545bf256545ba0d75447e2d1544171c7543d93fe540d2a4854038b5553feddb153fc4d3553f450c953d4896553c7b1e253a4802a53a2dc3e53a25bef538505165376c678535dd71c5348a3af533b58105333cf44532ee9ac532d6636532c53ee532489a853218092530885fe52c7008c52c3389e52aff5c252a59d3352532dbd525042045247c28f523a35a6522dd16c5206103a51f5aa1a51dd6f5c51bc7d8d51a96902519478c5517449f9514399205138abaf511edb15511ec6c0511aafa1510b7d0050fa25f350c99b1650b70edd50b5239c508b169e5056c515504ef691500254074ff4e61e
  | 6, 23 => 0x5987f87359857e19597fd90a595eaa345945a435594041b45937345c5908abfd58f8774958ed956c58a9117d589db4ce5893b3b95885a3ea5878519f5859d0f558439aee583ad6895836d27d57d7977e5796ae45577bc95f57763bf1577475ba576c38dd5760d463575cf215575a00b4574799fe573d886e5738c89657360816571108fa57039ec956d5679b56b3711b56b1acca56a4a22a5687f9525684010556609b14566076345659f5675657427e5648499855f12d9c55c872b255c2886555c1731855b8e2f455b4fa3755b4852155aaa45655910ca155813fdc5567ad225554b4b6553e700755251e7d55171caa5516bfe5550b04175502abca54e640dd
  | 6, 24 => 0x5e2249245e13206c5e0879a85dfc4ed75dfa99e75df4b2305de9ed095de644495dcecad05dbd96cf5d9e6da15d90dd9e5d768c565d6d05a35d4ad6f55d426a1e5d0aa92a5d040f785cfd3b595cd9412c5ccb11a75cbcdb6a5c92b2c15c59852d5c4565c05c26b3395c266eee5c1ece715c1bec7b5c0149b05bfb43ac5be724b35bdee9cf5bcc2aa75bacc44b5b9d351f5b9be8b55b81d1555b568be65b3927c55b192f085b08243e5afdd6ca5ae7a61a5ae48cde5ad68cdd5ab4747a5a98a41e5a9041ce5a8d08025a8472d45a71b9195a5c204a5a578a0c5a4792895a3156005a0b755c5a089c9359ffcfa359fd49e059f6589c59e954ee59dbf05e599b2f84
  | 6, 25 => 0x6369a32d635ca5c3635c644a6354ff7f634fdc61632e60f06311854462dd849862d1c25062c673806287f768628562b1624d10a2624b7ae06244b310622a2191621ba7bc6210f53d62072f1c61e00f2061db8c1561d7775f61c4635a61b94c2b61b402fc61a6f79b61a5119461a27d0e618341bb617ffe4d61736aa561203b1661036f7960fe170c607e0a8e60675ba4604542196040a8b560333831603176a2601625d260075c746000be2a600051305ff643b35fc9b8175fbc73075f9670725f7e10a55f7d03ac5f3e87085f114b5f5f08e9625f0730085ed18f555eb21e5c5eaf33fc5eab3d2c5e9075435e8f6fe35e859e825e79439e5e44a68d5e42bb55
  | 6, 26 => 0x682823b26818f77368167461680ae10867fe710c67fbded167fb05b267e9430167dd04c26792916b678ae4de674cea736742d093673e86fe6738a7e46730ada267215b456720c37c66dd279c66d7d0f166cef40166be0ee566bc91cd66bc26f866a532a7668c36176683411a6682b67266463fe9662f908865f7f87565d9d3ae65c0d7b965b27c9e659db0ac659a6802658bc9e06577c9cb65750f5f65233210651b158864f849bb64f084cc64edfb5764e1505d64d0d3e364cef63464ca439b64b9ee0c6499d45b648ce9c56471b7cf642230ef64221d7c64122c156410a2926404a3156400fe9163f78bd363ba527a639bbade638f388363812b0f637b50e9
  | 6, 27 => 0x6ce44d016ce00edd6cd3e0336cd3ba266cc913fd6cc1304e6c9675cf6c8a42f16c7dfe1f6c42bf256c3873276c0eef826be3519a6bcebfdd6bce3fe16bc07eb56bb02d656b71bc6f6b59d4846b3f518c6b28a6fe6b18346f6b05331d6afd636b6af8e1566aeea7216ae8ebf16addf7f86ad117df6aa658e66aa0a42c6a8a14b66a7c9e1c6a7246dd6a542fb76a3d53686a3b1a8d6a34aaa56a07975f6a02c45d69cf75a869c9653369bce18a69a50106699cf90269904ec96983b6e86981318e697a01ac6977bff0692a099b692937c3690f81fe6901918668e7126768e4f6e868d611ac68d5d55468b939bf689fea6768764ec86848fd786836bcc5683017f9
  | 6, 28 => 0x71405123712df49c7125b82a7111f7987109ef0170ee5bb570db639570d81dde70d1ae5970cd105470c35c9970bafbc1709a3025708c60e070762a8a707133d770649d117042d1a47023f57d7022688b7017934e7011b8de700b73436fda44566fd891416fb320bf6fa49d876f9e83296f9b55ae6f8ed7eb6f6666b46f48043e6f3bc8066f22306d6f1bd3916f1b92496eef3dcb6ee2fb7f6ede36376edc793a6ec489ab6ea8038f6e9f6e956e8e34576e85fb846e7a119d6e3cf3b06e31b4c36e286c4e6e2866056e23612c6e17b7e76e1386cb6e0e254a6da6a75a6d9980516d8e35036d8adaa16d85c3046d54f4c56d424fc26d37347a6d0a294b6cf635a7
  | 6, 29 => 0x770eacca770acd6c770682a8770546fb76e8e9b3769a56f176881ee0767ed9fc7675d5907652e521763f602c762610a4761ab514760b152b75fb360275ea5d0d75c1411575a986d675a86c5e759a850075924c2d757860097565d1f7755c77a175399e4b7500c6f174f8e05a74da8c9b74cd37f974b6362f748d1481747a08d1746740d6744cbaf4742b9b9a741a12a173fbd3ae73fb17b073e1ef9e73c5f8a773c0bed073b3829473a2e59973746c407371e5f573359126731c6a477319db9a730dacf072f22bb572ef6dca72e3095f72d5b98572a9924472990ecf72926259728600de72737145724653ce721abcf071f8a8e371e7969571b87d4471873b7c
  | 6, 30 => 0x7b7b44167b6ff7cf7b463c827b2f29f77b148b6e7b0410707af8dfa87ae507237ad078527abe92a57ab6d2f37aa480637a98c0657a9849427a8b8e867a883c337a8094967a71a1cd7a6700867a6081fd7a5e10b87a4ea6a77a438ff17a2330357a0ecb837a0de2d279ef701579e8086679de834879d88e4979d8025b79cb1df279ca4c4179c5604379afe60979a6b1bc798bfd1c797ee6b6797ab64d7944c9d2792e171979280ffa791e888e78d85dc178b9a2f6789e7b8e78799756787888e4787683aa7874b86b7868f3317821a15c7817e4e77814f70277e7068477e5d2df77e40d8d77dfd28b77c8e08477bbf31b779add2177648931774777387737045e
  | 6, 31 => 0x80c9262280ace2ba80a5d20580914bea807dcdbd807b7031806af80580300a6e802ff487800545b08003b4907fe24fb17fcfc6567fac94f07f7c7ba27f4649f17f21ca8f7f1839747edb56ca7ed08d5d7ea605d97ea331a37e93fba57e8bb4df7e8145c17e6b694f7e66ef767e4c73137e494c9e7e2f5b377e2e7bb17e0afe907df2039e7dd6ddfd7db5596b7db1befe7d896c3c7d89517a7d8258157d459fcc7d3f9ab47d3da9bc7d2efa077d2194f47d1184527d0a1f3f7cfdf9117cf5a7c57cf59ecc7cd6ab007cd0bc8d7ccf836c7ccb9bd87ca51cb17c4166797c387e987c2dba247c24e4a67c16fe037c0a121f7c01e9ff7bfc8b057be4a4dc7b8018bc
  | 6, 32 => 0x8621e93886100eca860dc4a085d258e585c21c53859b6d1285956d8d856195458560f39385602051851ea2748508ff0184fde4ad84b7ef1684aae58c8495566984313eb8841cb386841a8297840b929383e8c10583e1aff183b77f3d83a8dab18354966b834787ea83309ce183303e8d831183a482e386d082d0b54a82cc693282c7a47c82c7650582ab482782a6a1a382a4177b82a38e638284192a8274ffd1825479cc820a9f3681f2f4a981f06d1281dfd63781d8414381d710a181d39e6f81cada7581c973e881c5392781c2519381ac8a5e81664c55815db489814fdce1814c17528148e4eb81471cc28131d7918118bf92810f34a88105bbb180d33dd2
  | 6, 33 => 0x8dcec7918da2b43a8d73cfea8d65714d8d1461878d052d358cb88a1e8c7a39018c73bc5a8c2e63878c0dbe5a8bfa90028bf6d2e38babc0e88ba0d02e8b57cbc18b2f5f268b2b44628aca764a8ac3e9828a84ac408a833f7e8a7d294a8a48cfc88a32aca58a0becac89ebb8e389e5aa0789d9e07c89d0972d89c30a4789a4b95489679120895b531a894f3d0a894af64e89307712892c8616890d0d8f88f4650188cf2ec4889aacc18889843e887bf775887413d38873e1498859c8f08825b57d8809716988041a3487e54c91877eadff877cd2fe8779a2d3876ba44e87506b2a86de6d4186db85ad86be0b4686bbcbf9868b96ec867fc984867652c98638576e
  | 6, 34 => 0x9426c05d9414a73f9404ab0d93da7fb993d928be93d76f6493cf0d6793c907689373f1869365297e935cd7e3934e0b5b9346bb42934158bf932fd525932f9805932815ae9315773b93008f6392ae21a8929b3bc6926491a6923cb05b921938db9204664991efadb891d0cd2f91c5bc9c91c16f15919e0c5e917cd6d1917a63b59170d7839142b5299135ab66911ce997911aa55790d3da6790d22bc190c3210b90a8307390a12d23909c14bf909947df908b632090669cf090614cc39057210d9014203f8ffe8a528ffbb7f38f901c318f75de3b8f6820008f532c078f5012b58f363d398f321f6e8f13e7958f01004e8ec350fb8e8c09df8e0f735e8dd876ff
  | 6, 35 => 0x98d5b05598cac71a98a617d3985ebb79983f465b98378b51983696849817b9c097e7c94497d7789197bf739597a2d1e397747166976f1a04976ebb08974b6f57974a2b3997295427971c1ed39713583f9712151396f71aa696e881f896d13f8a96c10bd096bd011596a1b01a969c55c5969613129665374f9663d817964ac658964a038c9635187d960e283596053d6d9604d80e9600accf95f6488195d013a095cb4cd895c512c495c43b1195c2ac7195b3cb8695805ebf9577547e956e06ee955321dc95525a42953f6dcc94da185a94d019b794cf39d394c40d7594c1582394b45ceb94a0ab659486451e947dbd9594521bc59431e81b9431db97942e2dac
  | 6, 36 => 0x9ff9734b9fdafd259fcaec839fa667eb9f8120be9f6d9e559f61ed9b9f5b72799f5a4be19e929e279e83e3849e6301cc9e1c8a4e9e1851a39df0ae919dd8476f9dcc03029d88c5d79d718b829d6682de9d5e1a019d5cea1a9d11afaa9d0b63ce9ce028a19cd2be679cac74349c97a6b09c56681e9c3fabfd9c2c0d729c0f996c9c0536d09be56df49b9e882c9b9848fb9b662e139b4a01879b4823979b426ef49b32a5009b28b20a9b1aaab19b0982319b013d029af6845c9adf94d99ad55b4d9ad305919a8b6acd9a74fb8d9a71e9c39a7024029a6ef3519a220cdf99ad3c0e99965ab1997d8971993bacdf9938b77a9900ede298f5e3ff98e8418198e66f58
  | 6, 37 => 0xa857822ca84434c7a836183da817d4c9a7f2ae47a7f09fc1a7ce550ea7b8ac40a7841052a76d0905a769adaca728d824a708a7b6a6eb13cea6d9448ea6c118bfa69d3199a6730d69a63b583aa6346944a60d04d3a60a17e5a5e717a5a5bba9c4a5ac0926a5a838a8a58172e9a57c5ceba575fe8fa55cebf2a4f911b9a4ed7551a4b37ac5a4a7f79aa455a0c4a4350491a3ce3602a3c9d203a3c73996a3bee8fba3b7e5a3a3b7bbcca3b71b2aa39eb389a3690913a3483f9ba2f04364a2f028d4a27e558ba25791e1a22c9eeba214fc9aa20df620a20873c7a1813823a158484fa142d396a14258aaa10dbc22a0d7918aa0c67c05a0bbb419a0447e56a032b78e
  | 6, 38 => 0xb092b140b088b25ab07acd4cb07a6cb3b0748170b063a798b03ee8f2b024cf42b0109bb7afffdb3eafef6518afa492b5af672cc7af59bcddaf3cc7fcaf29f927af01ef1baef8b75faee18a5baed2f148aec22bfbae3d5f01ae210624ae1d801cade7a66dadd8696fadc8dfc3adbf2e58ad74e8a4ad6d1236ad68d4f8ad50003dad16233caceede6cacb6f7a6abd1fd3dabae6f93abadcd32ab589a40ab42051eab39e7c1ab0f1a9bab01695faac79bf0aa939139aa77e4ceaa73950eaa3e2cd6aa0db567a9fa9091a9df1d93a9b4b55ca98bcefda97a6efaa9494ccda9186353a9149853a904e80fa8d7f93ea8d62bbda8c67552a8ab4f31a8846438a85a67d4
  | 6, 39 => 0xb88f493bb8887249b8638cb6b7fb84c4b7ee6351b7d8c232b7d085c0b7a0ef87b775f3c4b76becc7b75787ebb744fdbbb73bc824b72fdfe1b6f743d3b6f6f0f3b6e81a53b6db23feb6b645b5b6a4ee6bb685290bb6482caeb60edcdcb60dceb5b60aa661b5e6344eb5e354fcb5cba4cfb592e6ccb564bd0cb551da8cb523aa0db4f85a54b4edfe55b4ec72e6b4c365f5b491fdf7b48f81e3b43704b6b3be0624b385203fb35f08eeb324a04bb31e9cb4b2d84c67b2ce05b3b2cd2f42b2810319b1d7a857b1d37494b1c30205b19e885fb17f1830b14bc069b14bbda6b129eeb2b11c4a4db10168adb100760ab1005bf7b0eabed6b0e9b9e9b09e6ff2b0962a3b
  | 6, 40 => 0xc18bfe7ac17b45e8c132c6cfc11589a3c111ce1cc0fc1042c0f640e6c0e93433c0a218c4c095e8bfc085b24fc03e14fcc038e0e8c02ad9b4c016524bc015f294c0029876bff74d00bff5950dbfce1b2dbf64708cbf641216bf585bb6bf159694bedd8438bec07ca9bebd2cbbbeb8c6b1bea36c07be82a091be69c748be51b12cbe0485a2be0369b8bddc73e8bdbe1939bdba8906bd8e4c60bd79a7d4bd1b9e36bcebd982bcd3d4f5bc572416bc418032bc0c6fd4bbf9bf3dbbc6e10abbab9487bba1630ebb8ba749bb872acebb7b1727bb3c76cebb37e217bb1505c8ba423870ba170c41b9ff69c9b9bbc184b98347cab97208f6b8c58a86b8be0460b8a7483f
  | 6, 41 => 0xcbcb3576cbb872a7cb7fdd83cb7ae626cb26483dcaee7aa2cad6ed30cacb6172ca58d5ccca4682c4ca2c216cc9a1f5b9c999b18cc97736c8c9179749c9124c11c8e37251c89f4cc3c890b060c88a4006c84e2917c8311358c82f66c0c823aedec8126f84c812423fc80524bcc7fcebe9c7ba023ec7608d27c741b6cac7263dc7c6f766f2c6d324eac69e01f9c61b86e9c607d091c60655a9c5f33635c5c64ea7c5ae19bdc5862460c56fa20fc53fa65fc4d30fa1c488464bc47a88bbc445c679c421af54c417fcbac3f8c69cc3e801e0c3c78b4dc39c0c20c39086edc37f4083c35681bbc3290621c320d0a3c2ed0295c2d474bfc2b2eaf4c1a2ba9bc18fd4b9
  | 6, 42 => 0xd5bfa6e5d5ace93ed5335113d4ef66f5d4d1d415d4bba71cd473afb4d41a2aa6d418b9abd3f80f76d3dd200fd3b50aded3933db0d38e0c95d38a7295d37de59bd35d0bc8d327ecbfd31e89f0d2e6617cd2b88bf0d2b22ef2d281c203d2230e1fd1fe7d46d1fa9f4dd1ef3978d1e3739ed1d90532d1add5a3d1a904ecd1a363fed17626f0d16eb718d14a07bdd1120b36d0f23177d0eeba19d0cc545fd084ae12d05e6d00d0534614d010258ccfeecc8ecfd15f90cfc5166ecf8ab4becf739c15cf4d6a17cf424912cf18edcfcee1fb3fced7f62acecf9283ce8ac08cce364cb6ce192ba8cdab5ae8cd957bccccbadc60ccb4560ecc8750f4cc836869cc29be2d
  | 6, 43 => 0xdf94babfdf92f0dcdf5f2847df06e363ded3d96cdec090fcde56d358de4fdca1de0ee76fdddef0dfddd421bdddafe57bdd9ac779dd8c9957dd72a4b9dd68c445dd5f12fedd4c7908dcfbd219dcfb3676dcafa5a4dc7ae136dc6779cfdc471a26dc3caffbdc328f05dc20b05ddc1bb880dbb0c1addb9cd023db92fc5bdb5f2a81db2c60a1db1e2c59dae30765dab212e6daaf88beda7c0e00da7affb4da443a4ada42c962da3c2294d9d65ba9d95e7a40d929c05ed905d522d8d88fb2d8d49765d896861ed8662e17d8369764d7ff90cfd7bf96b7d7b80633d783f0e1d77ea7fdd76d439bd706fc57d6f13b2dd6d4205fd6921efcd6472c38d6087cafd5dced04
  | 6, 44 => 0xeecaae28eebfc61ceebe2611ee9daaecee9d014aee529524ee496bcfee269512ee17330ced72b394ed3868e6ecbecebaecb03001ec96a9c5ec69236cec599d31ec563394ec53063eec2f8318ec132f66ebeebd53eb60e5eeeb30aa3beb1aaf18eb0f668dea8094ffea736f1fe98baec6e987b5f0e884eb17e80d40dee7fd5a51e7efeaa6e7eda12ce73f7e56e73ba8d8e6fd4ae0e6f9f5ffe689260ae66c309de6527f1ce62bee54e621b5bae5cbecfde5baf630e55e04b5e4c757e4e434e2d9e433936de414350de3f02f72e36f892ee369b5b6e3038306e2ca7f28e2b37c0ae20900b8e200006ce1b6f898e1930625e1189338e1185af7e02a7b42e0285707
  | 6, 45 => 0xff9fc06dff690477fe3f77b9fddc4918fd9419d6fcab8fcbfc94d3aafc3b47a7fc3769e7fbc32d0ffacc79aefa5e289cfa38102efa1466c4fa102959f9fca67af9f057b1f94acfaef9455cabf8ec930af85f86ccf831f3fef81ca5c0f7d4bc48f76def46f740f7d1f6f841f5f67a2b4cf6572a41f6203942f5fe1e12f5c365caf571f421f56cf991f5126b6af4fe2260f4de2faaf4603083f42a361bf4234c63f4188c83f3f57519f3e4fcedf33e1643f308b5a3f2e13540f2b2c2c5f242993df1a92d28f1749478f162a8acf0c6df3cf089eb29f0764c63f073f78cf04ac175ef785ea7ef43c65eef35674beedd3046
  | 7, 0 => 0x4700e6304678a0c0451cb6b044700d1043ba3550439e9fb0434ed2004297839041424720402805803f28e3f03e863b503ddb4b703d42f3f03d3c59503afd08103a822f403971641038d3b710382553003767f500335143e0332400802fa77b402f8803c02f5fddb02db817802aba4e8027eb6220265ec620229a8290229321f02187aa102185fdf02159871020a349501e806dd01e6dac601d4ae3101be086c01b60d1501ac8f3d01992da4018d0776018c3f20018b4e1c018519650184b62a01628750015f401001428c6e01404cde0114adaa0112d5c70104b42a00f0291200eb5fef00bcc889008576e50084c8da00286f08002526510017d70e00114778
  | 7, 1 => 0x8abc1eb089d45b6089aa0f8089a391b0870be5608359101081475360812e9d208028ac807fd324207ece02907e7e2c907e435f007c8813f07bfab4607bf4cf207a0920907983db60790c8fb078f05a8077e2f71077e0933076953230756b2e10756736a074a9e19073daca10735b008073325e007329cc807040e3606fd30e406d1977a06d154ff06c7045f0682030e065b88aa0644efc80620bd3c05ecc2ee05d7f35005d7d4d705d62b2705c0e5f605ab6a77057f58270573298d056af0ba0558348705406a460533590b05205a4f050cdc220508aa2204fe422804fa6d9d04e58fe204c75b6e04c3b3ba04bf18d304acfa25049c3de20494925f04715e16
  | 7, 2 => 0xcfdf2310cf78e590ce474970cc143310cbb9b490cb6ad270c9328990c908a7a0c76b2fc0c7515ce0c713e3c0c521a4a0c4664130c3ea8590c2d1daa0c10da480c05282c0bfab2b30bf96f0c0be704be0bdcd57b0bb4968f0bb355150bac83940babe7a60b9e8c080b952b850b78a65e0b077d2e0afdd1e70af8d5700ac430210a9cd3050a9570fa0a7bfb9f0a6e47250a6dfb220a668a080a65faf50a6420920a61674a0a5db90d0a3643350a200d4a0a12a7520a110a380a0ee3b50a01adfb09f0a3aa09e350fe09d6962609c8d28f09baeccb09a428fb09a20a6209980d660993718c0971eb590940bcf6092828ea090b4afe090b2c3008cb9ce108c04d1d
  | 7, 3 => 0x1130e740110c4f6d1102cabf1100bba210f31c5810dd9bd910c4d05410bf3cd9108dfb00107f4f4a106e2b61106d309c106a305a105ccc451039159510334639102fde93101e59b5101cf3100fd7443b0fb89c5c0fb065620faf27d10fa403fd0f8d3dae0f7e64cf0f764fbf0f70bc440f5e8c8c0f52f7e70f29ba8b0f27162b0f250eb00f124de30f0a2ca10ee2931f0edabba70ed51c0e0ed48efb0ebaae2b0eac46d20ea9e7200e888f2a0e7ac7480e78fce70e72d37c0dfa82c30df69f850dde4b6f0dc46a8a0dc2251c0dbb947b0db0d3410daeef0b0d94e4a80d7fcf030d48f5a40d4873680d4180e80d31afc50d223ba40d1892a30d0b05da0d031724
  | 7, 4 => 0x14e7f92b14d70e7314ca5ba114c1c47914a32ea4149a4ea114916fcd148dcbd814701acc146e6172145e9a13143c21441434dc991418efde1404eca013ffb8f813e23a6c13ce3c3e13c54b9e13b859a513acbc76138eec7e13643d0d136087ac136027421357233a1355020d13525f601343600613370a95131b18441305106a12f061ee12de7a7212d5559812d06a3a128412671267856412660b74125dd5f612492a311231c29f122391de1221b459121740db1210281711f47fb211f2b99411e2610411d178cf11c0b69711b565ba119dd04e118defe211837c6411824876116fa9b6116a53ff11595aa81154cd05114d5ad81149f222114305ee113fcc38
  | 7, 5 => 0x190748be18fc4ac618fa400b18f4e10a18f4153718dc84b818da7e671893b97218917f94186b8f5c186ab55718667dc9185e1bcc18570ad7184f5164182077a4181b6ec81804666617f9093917ebe64817e5a7ad17d388ff17cdea1a17cbe58717bee38a17bc20f01797edbf178f9dc8178af2e61783d36c17803e9d17749fbd176707ad1760b431174f74d717403b34173d300d173b76b3171ccc751710490917103fa9170095b516f3a00b16e6100816cbbec016aa88a4168f70151682538b167f671f167ebc1d165fdb941621068e15c5698315b76b3315613a2615554fd015522f70154546da15373ed815303b88151d49a8150353fa14fb3d0b14f031fe
  | 7, 6 => 0x1d2535041d1a31a91d1011b41d0c28de1cf5baa81cedc9de1ccbadaa1cc5a4e91cbc6c011cb8e6d31cb5cdd31cb196b41ca711891ca6c8251c8b594a1c880e4b1c2ebb201c04540f1c0377111beb5c2e1bd2b7021bc06dbc1bab412a1baaee4a1b9b06e31b77905d1b5aa7ce1b409d6b1b30be7f1b23c71b1b0cee2b1af7262a1af445b41af3a95d1ae2adb71ac426e21aa0a2381a5349761a3f93451a181d6d1a13f2831a0a201f1a01d3d519fa5f8b19f3679d19ed676819e2304119ce7c3119ce07e619b9c868199ed9241995db1f1977634c19729319196dac1b196c97d4196926bf196111a7195e4838195c8ede1955839a194c447319231ca3191c8807
  | 7, 7 => 0x20e5768320c4448120c2d72820b43b8b20b225d320a21cdd209ea7d1209c89622094453520786fbf2075f5e62053f773202d96912016bee32011cf6420115962200848ee1ffbcd6c1fd17d591fc2cfe91fc1b3651fbbe0da1fbbaa661fa9b9161fa4671a1fa3ca1c1f9b72531f904b671f8072f61f6469b21f6213f61f4d2adf1f3e99611f2faf931f2940421f08e4281f042e841effa3621eff32671eef9a6c1edb94fd1ed3372d1eb9c8591e85d81f1e6fd4be1e6e6ef41e6c0ea61e5aa9731e3c4a731e2935d41e0c97d61e056e4b1dfd14991dda8a961dda00381dd9d9df1dc7c5df1d84f2641d774fe61d65d4fc1d64beba1d59d57f1d5630fb1d352638
  | 7, 8 => 0x26fa457426bbad50269d04852697822c266f933a262e408025e0072a25d9f48e25a4c1fc2505a2cd24d540a424b658dd24927c1124719a2f246225e6244f7f0b244f7a0a244d67552446970124387f4a242a74e02422aaa324102f23240a406323e95a4623dff6a623cf7d4423b0b5072371f15e236bbd12233bb8cd232fdfb72312f1e922f2103122eebb1f22cf3d0a22a6f5ce227e6a2d22670883225b8f432222da93220f982621f5914321ef344521ed286621b9d61d2181d30c21701c6821677a51216300162161cccc21601372214df4c421451415213b8299213642d82132f5672126b515211e1bdf2114966720ffcf5a20fdc49f20fb4f1320edd6ff
  | 7, 9 => 0x2cbb6e0f2cb128462ca5acfa2c81bcac2c47baa52c383bc92c2e79a02c0662362bf8bc112bf0406a2be803362bb7e6892b98015e2b8592a22b7f1e142b7a22332b6d142c2b61a4f32b5e9cb32b1eb2972b1cbea32b1b2a112aef28452ae6ef722ad006ef2acd723f2aca669f2ac5b9242ac377a92abf74ef2a71985b2a660cc12a48bb442a3de8392a3b178b29ebfa5729e337c729979e4e297d69db297927e7297400f829537897294b4036293af7802919d83828e4af2928e07b2128b5498c289b7f932890fa70285e3efb2846f408284583ac2841347c282ec36b281da14c2813971827fd35f927f8177827dd881c2773e486271a7c96270d63f0270357b1
  | 7, 10 => 0x342a2f42340c055d337e328f3371e82c337098c033639ec433536a9733513a603344a17a333fecef332d34c5331102a832f5b1f632c69f3432c4c0d932b0148932ac8e813298c993329581b03265f66a325d097f3257ee283247800a32416ccd31f3adf831c9450831c93fa9316714ed314fc4ae3146060b313af1c63121f68530ec4ec230ce1fd530986860308f3f3f308e9787308a8d7e307c5741306461c7305bb5123045a10a3044b910303247ff301c9a442fe14a562ef51c0f2ef501342eb1aa0b2e7cb76b2e43e8b62e43c3c12e241e482e1add622dfd8d012de3d37c2da3a6b82d9502332d93f6742d9059d12d69639e2ce1c72b2cc99eaa2cc6b4a2
  | 7, 11 => 0x39d3002739b2b87239a099c4397c9292395f96ae395cecaa39288cbf3924f8c039069cd83901c75a38bf8fec388ed17438879a07384d148938495668384241b9382c37823803efc037ee175337e92e0f37dc1a3637b256d637adab193784d3f5377e2223376907f1373201ad371be021370a8bd536f10f7e369e3d363676c75e3666b6bc366091733660717436532b7b363a5033362bdd6a36271d6f361a875c35db239335d6d1ec3593a5da358f846f3582ec8e3579cd3b354b9aea352ef438352d7e5735097b1835017f8434f2493734f20efe34cfa5e034c730bd34c5c8e434c3851934b3dda7348ee9a334835fc43476152a346f1f54343baa9e342fac53
  | 7, 12 => 0x3eb881093eb336a03e94301c3e5b4eeb3e51fe3b3e4848ff3df6acf93dccbcab3da4b84f3d8671223d7b07e93d6be8d33d6b71c53d5381b93d4da06d3d4d12c53d32d0403d1e57a03ceaa2313cdb82683cdac7313cda993b3cb6c1963c9a6a3f3c8a93293c7bdb083c771e663c73d4ee3c5d77393c5adb003c4f1f243c0b8a543c0502293bfff8103bfbd40d3bf949e53bf920853be696503be010773bd477a23ba453603b5c6a9d3b27d3a13b21acaf3b1ea6523b1437703ae89a9b3ac692903aaf31163a9deb413a9cdd1a3a7d8abc3a46f6ad3a4153e53a3c7d603a3b06ec3a32ce193a2e61823a2cbe023a21f5313a20d44e3a1e588c39f5ae2a39e0e8f1
  | 7, 13 => 0x4591ff1b458bc1a6458560de455f94b3453cceef453ac4344516096f4514c0b4450fbe9044e281d044c5db3d44b9e81944b16072447f5f9c447e12ba4479c38444740693445d2992445493364452ac38442669eb43fd432643f8662a43ed3a3043d387b543bdd24743a4ce57439b4013438040b64361e1b6433fa33f43327a6c42fd434042ee4f3142dc308342c2d7b442a9b9ef42a6c56a4249976b4201313c41c9463d41b667004183d824417ae7e74159fbc641588a4440e6327b405d22dc40580cfb4029a3c8401ab5ae4003e48f3ff1e5783ff07f7d3fcb85333fc6f07c3fbcee743fa4142d3f573ac03f4ed1d33f0f60463efcc9ff3ee60e733ecfc298
  | 7, 14 => 0x4cd1a6274ccd374d4cc65f984cc021bd4cbc073d4cad3d4c4ca150a44c89d3cf4c7d48184c5ca29e4c3ce0ae4c0354124bf87aaf4bef9b8c4bd80f244bce73ae4b3df4294b03ca214afc9a304aee95694aaa954e4a2917854a058ddf49ee7a4949a0cb71498b71b84989a1d849622c00494d2eac4939abcd4909972048fbb94948af750d488b4d574887d5014876b930486b9cc54865a8354860daab485e935b48577165483f6f0a4828eedb47fbf96f47b8148647b5773047989971473a6d92472da969472381e1471727a0470c488146f8474e46ce934446c4694c46b0578646a7e47146a5aa93465a5f9f463c03b7460ae34d45d2253d45bd00e645a49808
  | 7, 15 => 0x5590b905558c950255813fdc55686b30555785125534333754f3ba9654ed7b6554de9c42549f33f15487d76a546f479454617bf9545424d3542bf39c542a337e537109a452bc8da352996d675271f78f524b30b652464216516eeee8514fe3cc511ec6c051128d9c511276ce51006ad850f8862250f4e59f50d632f750d5816650b845f550816807506f73195062e442505e1b3f503e3f224f94cfd04f69161c4f621fc34f5a6fd74f39f6e54edbcfe24ed591294ebdb7684ea78cac4e5aaf8b4e4876704e31041e4e2ff7f04e246c3d4e10be834ded216a4dbcbe694daf9d524d7c1ea04d7898224d595cf34d5504014d46f6c24d2e5b284d194e6b4d121f5c
  | 7, 16 => 0x5d2fc7f05d2594835d0cee365ce49e995cc5a5c95c8e9f345c4882b35c46243c5c3bc1e55bede5135bec2c4e5bb0994f5bacc44b5b8fb71e5b81d1555b212d615afa021e5aafba365a978b145a910ab55a6eaaf15a60bf715a4eb54a5a2cc3f459dae67a59c9a43c59a2dd63593d72f5591f170d58b3eeb058a7c81058871ddb58393100582c78f558224c15581980fa580cf4005805031d57ad98555781a10f574c8dd25745e0fb57213a145710d0685706af7256df399a56cbbe3e56cabbf056bbb54856b21c84569a6a5b56884bea563813515637f9c756337c84562fd87f5627f0d1561160f855fdc57d55fc2fa755f8209255d9162255b82edd5593c310
  | 7, 17 => 0x64b3fc4264b26835648f1a2b648af25d63fc3633639dc48f639a5bfb6362e7d1634fc2fb633cbe4b632a33a46321c39662e9c1c96245d47962266e7c621ba7bc61ac1b6261a4860f618082b2617038c16127374e60f6614460d94e0060aac6e5607909e860454219603fd012603daa68602bde886013f4555ff7d54a5f85bc785f3c5ae35f3c4a0f5f165cf25f14ace15f0f30355f04a3105efdf0c05ee0352e5ed778485ed1d7c75ed18f555ecb30f95eb21e5c5e9cc71b5e917e035e88f3ec5e7b8a525e656a0e5e3ee8a25e3abfd95e2b0c335e21c2f15e11643b5dfc82eb5de391b65dd8273d5dcbb89c5dac22065d94e3875d51de9a5d4fcd3f5d45a272
  | 7, 18 => 0x6e550da16e18985f6e1198fe6e0b83d76dfa3c776de959976de554006d8b3f786d38d8936d2b4d1b6d0997416d045fe86cd98a206cb455396c3062ac6c2261ac6bc1e20c6b8f16a16b18346f6afd64966afb3f026af3bac96aea83286ae458686abafcb96ab0c41f6a7246dd6a698cb76a5afb626a4947f26a4452496a0b31f069c95ce369904ec9698f8f77698b62786989a91e698000976944a17268e5cafa68c3f13e68bc5f31683ce1e367f8c41b67d8e0076792916b677670876773c1ad6772b286676d1e876764cee4675c96116742a7d36724e6de66dbfe436667449e65e0a0996575a41665571c9e653940a965297bd264cbba5064ba2fd864b7656c
  | 7, 19 => 0x762067a37603a2dd75f001ec75cc0e2b75849b9e7559b6627555eda17541e278753cca14753c1a05751f6283751d7b8574cc570674975b2e7484cbd374653a0474076d0c74009a0f73f0220c73d2d4c373c4a75e739c80e8736c3eab7366785c734d34767322a3cc7319db9a7310265e730dacf072e1a38972d87a3472c47d6b72a6417172a389a7723fb1a172232102721abcf07211025471e7969571d8fff671afb55271af6b12715a4b9671541dde714ddd1f7125b82a7125899f70e8ab9670e73c24707653cd70572a75704c763d704c235d701c39856fda5b756fc727d96fc2e55f6f3999c56f33e8a56f2509396edf7c9c6eb6d5ab6e707deb6e58a5ea
  | 7, 20 => 0x7eb20dc27ea4f5627e9f37be7e8bb4df7e6b005c7e66ef767e62c7897dd33d867d4df9067d3e0eb87d02a2e17cfa59d97ce46f237cd6c1477ccf836c7cabb4257c960f687c85f1297c6b304c7c5bec3c7c3bbef57c34289a7c209c567c04d0dd7c024af17be529c17b8e0cc97b6d87f27b4f5d0a7af7ed057ae507237ad078527ab29bd77a9eb29b7a6bf5b27a5142ac7a3fa96779fc07f679f89c7b79eb1b2979bc0c3e79ab8fc5798d30c579810d9c797acdaf79439729792ac031791ed716791ab73b791a899778ed492578ebe05e78b9448078405843780e15a17806e96477ce007a77b62c90774a6cd2774098cf7696cdca767a0851765f42f576372949
  | 7, 21 => 0x8adea12c8ac3e9828ac154b68ac0422c8a7a9db889f7e99f89dd480289d9e07c89284873889f2f01888b0dc68884c3e98856635b8820d241880cdd5b87db306f87d75b9087b1f2078787d6f88782b1a8877510468767333987436f18870c485c869ca762868c39b586577f9686100eca860c2be685ca9cb485721f6a855f328085437c8085061c8184e128be84dc14ba84bb834584b428d583ad7f9a836ffd3d835f36d7833e3f8283147aa1830dbfae83079e278302b3d682dab29782cc6932827719248238a4bb819b4b08817f34c481111f55810cbbf680c6784c80c29efb80b5bf918019ed817f895fd87f5b88137f5664117f1a8fd67eeda02d7eed3701
  | 7, 22 => 0x964c72dd963193be95aaace395a2f5c095a12b5f9590b85b9575e2c795068ca894da185a94bd3dd7949a11839466b5f3945e4da3945092be944d120094434ff49404276e93da0a2093c41c01939fad2793996cb4936f4b1e934efd9c930359e792ce46f592acd3a99268e819923619c092352ad9922628d29219342291f26bdb91efadb8918bc9ce91869cbe9102a26190d3da6790b665a8909c14bf908e60a29062c46e8fe479638fb464b68f95f2698f909c258f7bf8f38f3f4ae28f321f6e8eef66838e902fad8e4b49138db95af58cf0c1668cd9c04e8ccad26d8c89107e8c5216ac8c2a30e88c0dbe5a8bd6f46d8bd6858c8babc0e88b17fc718af9a089
  | 7, 23 => 0xa3c6e07aa3b74bbea3b64be9a34f5698a34c4589a34a2f9ba304b735a2a116f7a29fc71ea22588d2a1b636a0a1529662a13bd84ba0f982e0a0e3e26da05bb1f0a00de0059fbed9729f31eb719f2fb0bc9e5ef84c9e51867d9e33d4ec9e3064849de491ff9daa7bcd9da41f8a9d4055a89d2538dd9d14bd429cf6cdd29ce83a339cc4bb989cbc18dc9cb6d7f69cae9f239c0635639bea9eb89bdf7e6b9bd8f2ff9b97daa69b7956e89b56ad2d9b0132a19af3a5179ab9b4e89aa507ad9a1c8ce89a0605549a030f4099b2b20c998dc66d996bf053996b3453991a12f198f5fe4c983d2b0697f7722d97ac05c29781008d976c891397295427970db1d896a745a9
  | 7, 24 => 0xb34c3be7b3458a1bb341a868b2a00218b26b6643b2301fecb20378d3b1921ebdb158ad0fb156003fb11d1473b10168adb0c0470eb07a2ad2b03b1c5fb0049811affa5471afd52dfdafac5cabaf668ffaaf532b25af189834aec22bfbaeb79d4dae8e3c58adcd7a96ad81abe0ad787ecdacb391a9aca63830ac87dc48abff3386abf9e0bdabe8d6dcabe1281dabe0d486ab806eadab2b4617aafd87d7aa939139aa31ee18a9cd4721a9335defa7ea812ba7df1306a7a0512da7132ca2a7017424a6a93e30a67792b1a6730d69a6126ceea5ef21d7a59d7b87a58b8199a5802367a55cd2cda52c6487a4d4300ea4ce11f4a4980255a43fb11da4234630a3ef733a
  | 7, 25 => 0xc778a050c741b6cac7293beec722d832c6fc3dc5c6ddd2e0c6a0b5c1c5f33635c5a1bf72c5368275c4e571b1c4a909ccc46cd7e3c298d698c1e69797c1b1df49c0aa5d7fc062bd7dc04efcebc01666bdc015f294bfeb3779bfd73578bf076360beaf5475bead66f1bdf13813bddc73e8bce6f646bc7b7697bc333afabc159f94bb525dbabb0bc530bad40945bacdc140ba606b29ba423870ba39fcc9ba35e6a9b9f8020cb9ca7d3ab9b16abcb954389eb9349a65b9163b65b8be36e1b8b4c543b899e362b87a7005b81709b5b7f8aab5b7cdc22cb763de43b73f38ddb6aa2a20b675ad37b6632867b60bf954b607c8a3b5636fb9b4603763b3f6f35fb3eabff2
  | 7, 26 => 0xe2b0f6d9e29557f5e0f2d325e0d47425e0addcd6e010dfbadfa83d6dde786353de0ee76fdd076004dcd2a953dbd6a863dbbcae19dbb0c1addaddd581da0e9f20d9c7449bd9c044d1d9a5ce4ad97adaa9d89c38add89299bad8316a54d7dac142d7d7b214d79366bdd6d6d0f4d3f80f76d3d61ca0d2d200f6d26b7512d20dba9dd205d566d1e1495fd1a23ec2d1667aa4d107dfc8d0fe9c77d0a6d3f3cfb7f3f6cf7ef188cf6d0fc1ce3289dbcdfbffc3cdc8ba32cda86ea2cd6161b6cd13e350ccbd92f6cc82a51fcc5e9a47cc4e89a5cb7e6bccca5895baca1e221ac9f3d846c9e185b6c96fe6b4c8e2cba9c8c9026fc8c4803ec866cfc8c80802e0c7b58e37
  | 7, 27 => 0xfe679caefdf1fd49fdd3d837fd676c26fcb0afc1fb945560fb0de861fb091668f9e34ce5f97b3229f91c22e6f8f64f3bf8c8d450f894cc50f85568a6f831f3fef8037aa5f794877ff7813a1af6f5b193f6c115a5f6281921f61649e1f5fe1e12f5785d8df54a0a26f4b303e2f3f57519f3e4fcedf37209e4f1b92a8cf09b99dcf05dce42f04ac175eff8b96cefe8e2e9ef736b48ef35674bee9daaecee91d2c2ed40940aecc5cb2aebeebd53eb936d71eb7cb150ead54e4ee97f9331e807cc6de7bd6f55e754bf13e6341ff9e532822ce50d18f3e5014064e483c3ade414350de326b103e3085203e2dcb27a
  | 8, 0 => 0xf88aeee0f52f7e70f1c517e0edcd7070ed133ec0ecd7e060eb2ba8a0dc479fe0db6ae630d2e3d660cda57470cd4669f0cc838990c11c00d0c041eab0b203b970b15b6280af1fed60ae68dfb0a9f6c030a6e47250a5133e10a4a180909efeca509d69a7109c8d28f09703723093db680092808eb0907828d08cb2a3508719fb808692cc30820a78307f0d02407a3890607852a5a07540f0806d33f7406940e550626d89105c078cc05a02dba0544cdf604be9b5d0451cc9a0426a54103e5727603a5f4b30346c6ec0327c54502f5fddb02ded44202b75e6a020fff7e01dd076b01c0cf2f019bcd0d0193adbd01737d880132a60a011dc73700f26ece009cec3f
  | 8, 1 => 0x1d3ebfa81d0c61251ce606691c91f0b51c8d2d2f1c7f660e1c3bd1d81c3a2e821c1160c61c02e4e51b9b06e31b96e8611b6588df1b54b30e1b36540e1ae554351ad3e37a1a3039c419ce3c5219b15e6819959b0d19728323196939d2196926bf194eea6e194d07b418ed5c0818b98c20186b8f5c180f157b18097fbf17c028151773f9151703b38d16c885cc169f5cd9169ad4dc167ebc1d161ad833159b56a614e281d514c25be7147be17a147387c8140ddc3213b478a2136b9aa4134220d9133606d9131d3b5412d88d1712c7ac7e12b5374512a036a6128177ed126f593f11f546a611c9fc59117fcfcb10eee49c10bcd6ce108a8de8106602d20f970d4b
  | 8, 2 => 0x36fa74a8368f6cac35db239335a8333935895b04352b3a5933e83ed833c0c90033513a6032db8bcc327c9e7a326fbc013265f799315f0dca3116eaad3069bd2d300d39e92cf45da32cbbaac62c8995d12b7a0cc62b384c952b180f542aa950482a9cb8fe2a5066c52a339e292990644b292c0d972900b4f7288ecc2f280d857f280c081527d93e0027a4a97827928aca26dddbc7261b7d8625e008592547379b24c639ab24c4815c24ba3ed6248349f2244d7067241a19e723bebf2123937e8522f2b39022e094e22238b79e21d460ea21b4474221a9023c214b2741212e127120bd10b42085ba6f204508b51fe30b431e21c84f1dbf2e791da0f8bb1d42c60e
  | 8, 3 => 0x4d476b1d4d2f3c8a4cf4df914cae6cf64c8d80f44c8364a34c6505a34bba97004b8b4c2a4b550f714a93910d49c137dd48be36e9487c560147e56217479295b94691d9b8465f78f845c571634541e848452bb7f644fa1049440fed9243fdcee443ee7c4343cfd02243cc419643cb072843a4cbbe436b49e54323f83b424b4c7341a234a6417604ab412582f0412305fe411da5b740f62fdf40bc65a340b9cff8408d44064026c499400015073fe16c1f3fd89f2f3fd242ec3fc0243e3f9ad3953f521ef63f1911403e7442283e0da1cd3d88f5423d4e78a53d32d0403ce7d84a3c5cd0913bcc4b8e3b9517d93aefec363a4a87f9392a1219387f886f37a1d1e4
  | 8, 4 => 0x6d97aec66d16df326cb455396c96dad26bee9c076be3cd786a314b0769904ec9690b8184680ccfb767e36ec267a3692b679b211f67416bb96724e6de6722ad006608c413655e0be164f10900644d15206438425e63e033f763ce0236621b7fc561b3740a6131850560a67754604bbc7e603fd0125f6ce3e65e6214035e4f53365c6c86d75c5597f65c0fa18f5bf8a09c5b7badac58871ddb567ab1f4567057c4563d6c9d53fc1e2653e9ff7853d9433553ad13b6537f76e65325690852e2f8d7526f455b52377d0751f0701b51bbbb7551a2f1b55111b38450d632f750c1bb7d50a840dd509f8ca35062e4424f1c75a54f01e97c4ed13bb34e793bc74def43ed
  | 8, 5 => 0x98fd6fd7977c745d96f519d995f96264959764f29479d4429301e1e191869cbe91505196903af60b8cb80d3c8ca877188c90870c8b9a7c8c88c8f86088c3fb858899f1fd8861fe13881c49d687263362861b4d8585b3ccb185a3bc0f857f377784d0ab2d8402ce3783b31a7d836cb1a683490ab081a2fbbd8130b34b80d29a39805efbd8801c3ae37f82a65d7db0481d7d57e2b57b84bff87b592f407ab727867a5bb7ea7a076bf279ff8fe97985c097779b444e76cf8eee76374ac775d4877f749a204b7414985b740279ad739f2b3972f58c2c724ff73c71cfa26f71cce639716c3c1f712a2db970eb6c8b7082196870227bd66ebd78496ea16f056e3ca8b5
  | 8, 6 => 0xfc453af5f9d0f0ddf6b22f67f5b2a9a3f303e5cdf1de1c4aec01c0ebebf3dd49ebeba476e3a3bb46e07b3ab3e03fa7b4e010dfbade7c5035ddce86eedb4ac3addab6ff36d916e5cfd24ac501d175aa0ecddc3d11cdc8ba32c98e47ffc77d5d96c52d073fc492f2f4c2157f87c08ae272c088584abfeb7902bead66f1bdb79b24bd90d5bfbc41653bbb5f66ffb981579cb800f691b7f96484b158ad0fafabcd08ae08364ca9f0cc46a906a98fa8dc75baa7420870a6ea9da8a61c3eeda5ef21d7a549f6c7a5312b42a52b97c7a42a80b8a3dc3944a184c90da04f7c219f9b20929de491ff9c31e4e49c26fc249bea8a5f99661cd8991cda3d
  | 9, 0 => 0xf92dd199c0a94172b749d50a8ff96af677cbd18269904ec95d017f514dcf06ac44efaef6448b58423ef2c9303d084ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4e0b28001c808004000e214c0c000010a07101800d82150030300000600144120036485400c0c00caa00429818014c21500300e420a0801c8089940006039010006c10a801804718025406404429088001c80800214d4400c0390868200720200000234412010010a072006060021500038c00000011820900800000000a101800b00501c8080000041038808000000020880801002140e3034eb288000c8080021500038c0c000002420901000000384120100000208144020040016214c0c004282c801800010005885300
  | 1 => 0x21842820600000000a104804006a200429800019421500300ce9a8800148080000085008800000002c42900264984000e4040f2000501c809000180a0390100000192209008018c21500300e212a8000c808c840016325010004282007181800004000e203000204281c6061e364944010100000024601043501a355004040010a860206005916100039011320822803202000d9215003004e9b08000c8080000000000018000d200429800010003885300001b0428206060036485040c0f906ca00072020008553100300
  | 2 => 0x1b242200608000010021480c000000020881000850581030000000000000120002802038c10004282007180000001040a2020002c8010a607c0464d4019011080d20007202765003500a404800344201c8080035485400c039062a000720200000059002000003442a00606c440016315010000d10a80180079000180e4040032a42a006000000012300814000018005103f65001500a404000200b10a606000001621480c006a10a80180211000180e4040029a42a0060700068d5211011b28002c62a020008535500300
  | 3 => 0x3224282060600000d5400800000500c09182001000080630400000428204060000010214800000010a8010180000350852030010a6aa006060021100038c10008000c0718200085400023000032a42a006060026055400c10000700c0918200000454852030002a030246080006900038c1200ca18205202000c121500300003206081c6080000085038800004c20007182041943440a40a0000042a00400000014c2148003c6c928802050000021410200ec9900b192815d526100039010000001c20901000000000e102
  | 4 => 0x4808240400000d4400800000001c8010180119350023040010a0b2006060040054038c10008090a80180000d12141030300000a6a0040600400d4018c100080014071820018025406304000346aa0060800314c4048c10000d1aa4218200000340412020010a06a006069926100039029a80d1aa802050008503100300ec8200b182808000008504880000001a220901764020480e40400000000000029904016305028000810a011800001005885300000088001c608000000e21480c006c02c80182000d44000a304
  | 5 => 0x1a00800c6080000100214800008028042980000c840006304000008001c4000001500038c10000c90a80180000020480e304002322a0146080036085040c00000c22a03182001004500e304000304881c6080020480038c10004c80c011820001a2100e304003288000c60800001412148000008014071820000e21012304000000000000a0000000000000000002a42901801193500a304000008688240400620c5038c1000001a84290000085040123000010a60a006060036485040c000000082649010010c058d1304
  | 6 => 0x3242a00607d93201632501000001aa42901f50d94000a40a00034800146080006412038c100040a0007182001881440e304001320301c6080006454048c100080a0007182000c44000a304000322a0146080040094038c10008c80407182079000280e40a0010a4201c60800620d1038c10000008264101000d521500303003202081c6080040085300c00002c01407182674d44000a40a00200030146080004016304c1000c890a081807640c058c140a002002a0146080021006038c100042982801800018831500304
  | 7 => 0x60000000000008000d20003182000944000e3040010a602006000026500038c100000122209010009935100304ea9308001c8140000085430800004ca280318200000038852000032a428206000060485400c0000422000318200010214d0300000000910a4000034485040c00006ca0007182001003500a3040018a6a80c6080025100018c100042a1a081818001a0400e304000a00b0a26080064085040c013a0d1aa802050001054085300000b28001c6080065100038c10002c02c801820010005884304
  | 8 => 0x200a01c614000000021440c006c02c80185001003500a30a00000002002060040016314c10006c200031820000000000004000b08001c6080036500018c1000801280318200188355003044e8346aa00809d4365000290100042a000718200084059003040010a680206000040016324c10008c8a8011820009901812304001a88000c6080036494400c100080028031820000a0480e304ec8180b1828080046085040c0000c090a801818001a1550030400000a62004000020100038c1000c212a03182000c8058c9304
  | 9 => 0x901c4080043016344c28006482c80182000c93210030400192800146080036494400c28000002c801020001a4000a30a00000000202000000150214800000d20007185000c94000e30a00000429a2406000014121480c000000064081000c93550030a000000010a2000056412008c28008682c081850000043410203001a2080146140000150104810000021020901001014000e30a00000a890a400000001004880000c421a08185000000080a20400000428044060043410038c1000001a8011020000000100100
  | 10 => 0x328068246140003500038c28006499080185001000280e30a000000302440800644c9040c10000020009100000c925500304000002a01440800068d5400c2800000a007102000993510030a001aa801006080046002038c1000801280718500100058c930a002320101c6140000010340800004020007185001883440e30a00000868204000040002038c1000c421a08182000c92550030a000004298240600620d5400c280048020071820000035500203000000801c4060035100008c1000000280310200119058c130a
  | 11 => 0x800044080034410028c10006a9a88018200000214d0200002000b1a26140026416304c10000019209102000d52510030a001aa081206080065100038c28004c20007185000000280e204001b24aa00608000010003881000000200310200000355002040031006a0060800000c121480c006a2000118500010058c130a0000042824406006200d400c2800000040910200095251003040012a4a2006140000000008400000c82407185000814000e30a000002a0044080035010048c10000c9a809185000910400e30a
  | 12 => 0x429a240000464d5040c10000000c07102000002440e2040032860814608000009401881000c01a2071820000050085200000340801c614000400a038c28000002c80101800193550030a000000001c20600604c9400c2800ac82401182001092400e30a002326a01461400064d4048c1000ca21a01182000d94000e30a002304081c614000008504881000001a2429000000030100200000326aa006080004012038c2800002a242901800d50590030a00000800044000036500028c28008682c08182000180480e304
  | 13 => 0x124001c608000014810481000001aa42102001193541030a0023260a006140026500038c28000002c629020000003100200000002aa0040800354d4400c28000010a809000000045081204001900b19261400620c1038c100000000050810011930500304000004801c4080003500038c10000000008081800d54008030a000008602040000000c0018810006a820481850000000012100000180b1826080000115008810000002c68902000000400a204000006a90a4000004802038c10000000c01102000001440e204
  | 14 => 0x429804000035416400c10006ca0005182000000180a204001aa4a200608000001604080000000200710000000520c5204000000101c40800000c8018810000022807102000000000e100000008090a4000000101400800006c92a8018500000520c1204000002a01c40800000d4018810000010a0610000100058d130400000688204000006416344c28004882007182001193500230a000000b02040800000840088100064a0007182000002100e204003006881c6140024010038c28000010a609000000034010200
  | 15 => 0x60900408000000c400810000001a80105000004000e20a0000064990414000001434481000002028010500000434d02040000006a00408000001640082800001aa0810500000050d120a0000080014414000010d040828000002a091020000002500204000000101c414000001404881000001a880102000000400e20a000002a0244080000100028810000010803102000003500a204000008000c4080000114304810000002c42102000004040e204000006202440800000c140080c000010809102000002500e204
  | 16 => 0x4081c41400000d1040810000018280102000003440e20a000006aa0041400000c932081000000188010500000050912040000009014408000001404882800002906090500000520d1204000008010040800000d5240828000021a6810500000520d120a0000064a00408000011420482800001a809105000000400e204000004a2004080000010240810000002807102000004008020a00000080244080000095400828000019280105000000401220a000000901c41400001140088100000182051050000034412204
  | 17 => 0xb1a2414000010c040810000021208102000002000e204000000a12241400000c8400810000010240105000003240a20a000004001c4140000015048828000021a08102000000341220a000000000c2080000009400828000018280105000003240e20400000069804140000012008810000020001105000004301020a000008a00441400000c9040810000002048105000003210020a0000068920408000000a03882800001aa48102000002449020a0000080a0040800000d10288100000192091050000020480204
  | 18 => 0x4081c4080000114038828000021208105000000001210300000688144140000000028410000000060080000003240220a000006881c4080000114304828000000000005000003510020a00000489204080000016304810000002c0810500000058c920400000080144140000002028828000018201102000003240e20a000006a92241400000d5040810000000068881800004540220a000000682440800000d5200828000012a80102000003500220a0000009004414000000d30081000001a809102000003241020a
  | 19 => 0x1a2208000000034042800000008088500000000c110a00000000202140000000038428000000005085000000008010400000002002140000000040410000000048882000000010010400000001922140000115304810000000001082000000000e104000006a92240800000c9028810000000006080000004340220a00000688204140000094038828000002c64905000002510020a000008081c4140000115304828000002405105000003040220a0000060900414000000030440c000000001081800000010c100
  | 20 => 0x44410000000064085000000009010a00000001822080000000300428000000040882000000008010a0000000024208000000024041000000000908500000000c910400000001a22140000000300410000000001085000000008110a00000001a02080000000320410000000080882000000009110a
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x400c060100500c040100300c0200400
  | 4, 0 => 0x101304802044020280303404018060400600c0f0380d0300b028090240301808010040040301c03
  | 4, 1 => 0x240d06c1a00c0300c0400c0406404008030141004003000040241805c1601001014150100001014
  | 4, 2 => 0x340404004024060000d024090140000c04078030180400c1a010030141d00c04028030101c03403
  | 4, 3 => 0x18040100501002010220081001003018050180500803084020381500010080040081f0000901403
  | 4, 4 => 0x34040682a0a410054030342809c150100d00c1002403020260942401406010090000308c0400c01
  | 4, 5 => 0xcc020341c03009098040c831028030100400c000c02f018260b80d0b404010020b0000982b01402
  | 4, 6 => 0xc26014050640404010080380181c0cc030680a038370d8190980507006008350d004028050341c
  | 4, 7 => 0x10020f4190280a01405098020d81e0f02601004008060ec160101a0e802018040e40500c1006804
  | 4, 8 => 0xc090240105002014100140600c3e100040100300c000780d010020100401003078020fc030f81e
  | 4, 9 => 0x41c01004000430100501035068150104200004004040d03e0081000c0400041040050100901405
  | 4, 10 => 0x10c47018100100f09800008030dc0511845098040400201044018430342600404038120400a0100f
  | 4, 11 => 0x802028060100901006038030001a0244b0240100c020284a03406010050700412404024051200d
  | 4, 12 => 0x1002000040004e108040080d0080001402134080340400c040081a04002010040f81e0184c0d802
  | 4, 13 => 0x105300004034260100400c5201000008101441500c060d05003c05064010281a0101013c0401835
  | 4, 14 => 0x7010110040080415c0d018150400601805010120340c00c0200c1c0340305056010061540201054
  | 4, 15 => 0x42
  | 5, 0 => 0x244b08861054600100417c010100d0240300c5e0145d0241501411170090245b000051680016458
  | 5, 1 => 0x1a826028691a00019c0417466194640186317426004101880e174310243e02403010090104709809
  | 5, 2 => 0x80002467010700286f1b80901026174041b4090143e0100a0246c16c040146b178040740906803
  | 5, 3 => 0x302600c0400875174151d0090245b0080200c3e09826174040240a0247319c7200c0c010001c403
  | 5, 4 => 0xc101e8791740a024090e478010021dc04074090281019c76018040e40402809028040100902405
  | 5, 5 => 0x1e4670283e00c7f0980d1f8091f446014460245d0147c0100a00c670107b00c0900c030241002404
  | 5, 6 => 0x10850c0051740919c0901073024091cc0d024840187b028050140a20c090248200c81200670185d
  | 5, 7 => 0x1409028060380a12c26010090245b09805178102208702887010860245b0245d0405d0104602426
  | 5, 8 => 0x10051740a00c0a0100202489010520040a0105d19c030280a024151741c19c06040080240c00c05
  | 5, 9 => 0xd40503409034790248b0105d0140d0f0790108a0145c040050285c024590a0091e40400c5909805
  | 5, 10 => 0x23c05238090108d23006074050300501004030840101d0400502405098001d805010790240901079
  | 5, 11 => 0x24c920289121c03034461747900c100240519c0a0280409809034040145d014091409011c0204079
  | 5, 12 => 0x105d2540001031260790403e024090180900c2125c901b89600c2601054254941e47b034041e404
  | 5, 13 => 0x19009000040245e1800900c04098032749c00c1d26c09268041e40602499098460148916c6402404
  | 5, 14 => 0x30050243e0180900c000680401009024050100d09879098a11e4a026c1527c0a0449e008031745d
  | 5, 15 => 0xbc0109889038090400a05409074a300c6c210790247928879210740345d0280925c260107304003
  | 5, 16 => 0x284030980a04005190090145d07466024792247919c0101009174a4070791740102802024090089b
  | 5, 17 => 0x24260280401477024a92a00301409014090103929c7903403008040146400803024a6008a500c0d
  | 5, 18 => 0x27401014052b409024030380400c750700a0dc040e401018092b0ab00c0e00c05174aa2240901006
  | 5, 19 => 0xc5d19c042c03401099098af01439024090080900c09098ae02409174040185d09826014260240a
  | 5, 20 => 0x2d0b30240a0c03a0243000c05118031d8090000519c092a4b20c85d21c0502409024b100c0904079
  | 5, 21 => 0x280921c67174b9088500180403009024262e000014b72d89f2d4040280800c3400c090108823003
  | 5, 22 => 0x289500c671e0ab0c0bb010050401016c790e80324c940280203409014ba1740e0103a014091e402
  | 5, 23 => 0x1e44604026014be2f467040090400402809098091740a000bc098090980319c601e4790082302830
  | 5, 24 => 0x1404014050145d0080a01067300090240400004024300040921c090246716809008091f0bf00046
  | 5, 25 => 0x10641180300c310100900c261e45b118a50240301421018090280902406024901e41d0400915003
  | 5, 26 => 0x240301005178263142019c9100c3e00c091e400088c430c6e01409030c21780509809174c102409
  | 5, 27 => 0x141d07409010c80400500c0301804024000180a19c0219c260400500c8a2941a098c7014c600404
  | 5, 28 => 0x1e40417c091ec7b17809024b60246700c5b00c6401004324670101c1749010009024090140618004
  | 5, 29 => 0x24040240901409010060041a1e4040245d1e4093303e32cca004040980e07404174770009b02409
  | 5, 30 => 0x545d024090143c11803010060240502409174cd02426024090084b02804010c50241000c300100a
  | 5, 31 => 0x1cc5d34c3c0105c1e40522876164790a0d202467024d1010030080a3400401479040cf024461e4ce
  | 5, 32 => 0x17409010040241000c05024052f8052f8d600009010d501404014d40240a14003024050243218004
  | 5, 33 => 0x24040240902410068040103900404024700240e024090ac8901464360d70980901005180050189f
  | 5, 34 => 0x36c0501409024030240300004054090242602405024da010090100916c7917401014cc3640400c0c
  | 5, 35 => 0x24df0081000cde02479024dd0100519c0527c0a26809010020409937009024042240a070090080d
  | 5, 36 => 0x3901502409010060246438c3e0100502406174040240001405040e2384041900215009008e002403
  | 5, 37 => 0x19c0a3980a17401028093940903803024030540306810024042100319005014041e0030680a0105d
  | 5, 38 => 0x14030e4090240a208260241d0240103009024100400939c5e00c5d00c0a024090080a0242811805
  | 5, 39 => 0x89e00ca40985e240390249f31c0900c023a0792b4090240c174032100d0740900c030140e04004
  | 5, 40 => 0x1404028790240933405118091e4031e4a519c02024cd024090c0043a8e90246519c670544602401
  | 5, 41 => 0x14092405e0108727c050247f00079174ec024260d01d024eb11804028091e405014260180919004
  | 5, 42 => 0x38043bc5d024ee02400118201e4043b4670242621c5d0249f1cccc0041000c310243800c100381d
  | 5, 43 => 0x2406274a402402000050247919c5e00004290151e40a0145d02410118f009806030dd00c1002409
  | 5, 44 => 0xc09224103d0060241d018050e4093cc790685b024021e4f219c340c0f11e08619c05098301e404
  | 5, 45 => 0x140916c5d01009024050240a01403010db17401010092784016c111cc5d2ac04024041740900c1d
  | 5, 46 => 0x287f3dcf60985d0240a11804024dd0280a1e40019c091e4123d409174051745d0080a0c45d234cc
  | 5, 47 => 0x3ec5d204a1024fa0245d1cc79174091e4b6024cc1e4f9024393e05f024790140917473100051dc05
  | 5, 48 => 0x81d17804024cd024090100502467014060141c1dc043300c014011742627c09004670240916c04
  | 5, 49 => 0x174ff0240e174793f8790100119c8700009038fd3f0090349b0688900c090d489028020303c02404
  | 5, 50 => 0xc090250002409074670100e02402098790240900803024090980501079008890105d0280c00409
  | 5, 51 => 0x1e403024890400605409190da0250219d010244600c7901012014791e0890403419c090240904002
  | 5, 52 => 0x84bb1cd04024052f8060285b02810178090100d19d030e47312c09034463145d19804018021e406
  | 5, 53 => 0x1e4090286706800008090245d174054209f19c2641c0a025060245e00c05098020245d38d0502467
  | 5, 54 => 0x981c1dc940245e0050a0106703804010cc010580245e0245d018890ec0903002405090240a16009
  | 5, 55 => 0x45b02405038031e479024461cc043a40300c75054000240a19c050140a00c0917450024c30410b
  | 5, 56 => 0x301c03809010041c48202404024cc010be0245d028370280302446008030249f0245d0290c17409
  | 5, 57 => 0x14092080543d0e0290d008462544b02409024a52ac051740133405010040381002809014791e440
  | 5, 58 => 0x18051e46733079024091e5120b882118904445d3a40901002174000b00419c04440090240501400
  | 5, 59 => 0x2402450042551317409024670047900c7933009024790385d0280a0680920806098010240a0e446
  | 5, 60 => 0x102604009024040c8791d41519c3c0191601515024061dc8900004014120801d0305d254671e410
  | 5, 61 => 0x1e409024090240911879018260246003401028390a0280241a00415460cc45c5d054670245d02409
  | 5, 62 => 0x38092ec060e437024730dc5b00009464031e402024670182600c042940624479160100240902410
  | 5, 63 => 0x1180926c09000022b05d098670381200c0500c791a80909838000670140a014670300919c7900403
  | 5, 64 => 0x140901430028e10285d4680919c9f178030249b0ec5d00c730240a19c2603800024902649f0009b
  | 5, 65 => 0xd19c0911879054201e467
  | 6, 0 => 0x17522485200288719064074090245d47c5d478094751c0283a2ac09174e802405174670145d46c5d
  | 6, 1 => 0x4b0a121d2b4a85b010031745d02409141291745d00c0c1752849c09499251c0fe4905d175230105d
  | 6, 2 => 0x1e4954c45b3b1300246402409028054bc1d0252e099201745d1751e0105d4500a174870105d4b45d
  | 6, 3 => 0x4dc5d27d363f80416d1e02535024da4bd344cc091740511805174093880a4c809024fe024091740a
  | 6, 4 => 0x21d3c014094ec5d174050251e174090245b1813a4bc5d174f6174604e45d4e11d174263f8300245d
  | 6, 5 => 0x21c5d024a10985d0145d174054d9401751c1747946c0936cec0e4094fc460e51e024584f93d21c09
  | 6, 6 => 0x19c260245d174891e409229454cc0921d440245d1412f181435092f2ec093d809180094c88a50409
  | 6, 7 => 0x141019cbb334f61e40a3f8585307952c09174674785d478091754a075035251e3b5205206451d46
  | 6, 8 => 0x1740936c0a1752f5485d0281d545083f80c028d10305d540671805d0108719d4f538300240c0254d
  | 6, 9 => 0x303900c5d5591f21d551752019c7800d1e5512f54d260248746c671745d0252f024600249f4785d
  | 6, 10 => 0x1a85d0245d4bc5d028040252019c875692f0752e16009024261905d4a05d565581740955c5d3651e
  | 6, 11 => 0x1755e22895254051a95d4d51e1611e570ff1745d4cc67570090255c46c5d4780956d20294051e48a
  | 6, 12 => 0x4fc5d25561030265807957c091741d4b45b0c0090280a17410174604ac0a1b86e0240921d2902935
  | 6, 13 => 0x1755c1e4871e47e0e40a2ac040245d2945d028f85900358c0c0e809024090246e5880c3f8090240a
  | 6, 14 => 0x16c5b21caa0116a1745d5a51e478ab0116802460451351740959c5d36c5d47850229660296517538
  | 6, 15 => 0x3f9200313a19c5d3e56f19cfe5b92f50c6a0240a5b56a024091a96c0245d2acfe024f85516b4dc5d
  | 6, 16 => 0x180fe014092ac091e5380111b015710249e0e8092ac795c06a21c6e2246719c26028051903a4bc67
  | 6, 17 => 0x252f5e009119770245d175761ac5d024792245d17575024c65d0031a5730e8670240300d7217409
  | 6, 18 => 0x478093e14b174871b8262297e5515c4785d5a8041747e0157d0113a1757c5ec5d5e85d1b97918005
  | 6, 19 => 0x3f8094cc3a024fe0245d6151b1740502544611834907916c04024031745d6085d025816014e4d57f
  | 6, 20 => 0x15290985b160646245d011880145d024ab1e4091e4091ec813f85d5250a21c5b02587174fa21d86
  | 6, 21 => 0xc0096345d1751e014090254402544174396305b1747901409141370118b17405074500251e1758a
  | 6, 22 => 0x288719c5d19c5d0250a0296a6380921c094801002479010094cc091e479074050245d2240547810
  | 6, 23 => 0xe9930240a5f50a014094787921c5d648094789f175910245d640094781d1ec7b0255d0258f4c426
  | 6, 24 => 0x24050c0670315c01009658811c0090245d1809f4793d334033d879654090285d1180921d3b21d94
  | 6, 25 => 0x100911809174fe46c091900a4e809024095d0900245d1745d4d5510980902597024670105d5d458
  | 6, 26 => 0x988707599174393f8093f85d1740946c5d015851ec5d098090e45d19c5d661741752f4c91d0250a
  | 6, 27 => 0x245d29409174b801087200095195d0753d174bb0159c66c090253c0993b0253321c876680a0245d
  | 6, 28 => 0x3b51b4bc5d0105d1ec5d1757c1745d1740967c5d17409480871759e21c8746cab02529175004799d
  | 6, 29 => 0x21c0a00d5c408050245b2a8046845d27c09180ed19c0900c030245d1745d68009278094951e1605d
  | 6, 30 => 0x248a0246700c05029a30240919c09025780245d029a237403024794d4a55d45d118091746017537
  | 6, 31 => 0x694093743a6100c16c5d6446721d911741d54d8202430175a41ec5d3f804030f921c0a1740502409
  | 6, 32 => 0x255a17487024053345b028090105b4bd3503009010671680517409014260255c0240c0241d21c5d
  | 6, 33 => 0x98cd3f804334043f81d255680980a1ec5d5a91e17520478030241d025a63f8791905d3f85d1805d
  | 6, 34 => 0x405819c050245d21c5a00c090e52047c0916c091752302887074950985d1745b1b8a11e4041185d
  | 6, 35 => 0x69da821c64118604a5234816b4bc5d0245d024094cc09118091a8fe161a700c5d0981d5ac050145d
  | 6, 36 => 0x1742617487024046b06702409029ab0991e4785d00c7b19d68024794cdaa190606a532174951903a
  | 6, 37 => 0x335721745d025b06bd7b6b96b47809024fe024300256f4a4096b409024460252c1745d5c0394885d
  | 6, 38 => 0x4293525479480bb1605d1e52f1a85d5705d4f404025441745d6c85d1753b6c40916c5d21c0902490
  | 6, 39 => 0x174871e4600245d5180945009024794780917514510090240c1b84616c0c1408716c094785d47805
  | 6, 40 => 0x305d025270252600cbb174d91743a6d58100c676d17e21cfe174876cc5d5e8091e4092ac9f2ac79
  | 6, 41 => 0x16d1e0249f5a8096dc03014fe6d8093f80a4f1353746017479098094a4584bc5b1a92c0e56717450
  | 6, 42 => 0x6605d4d087024fe1e409284094b809024600245d21c1d5a0671e4266d80c0280936c58025b9175b8
  | 6, 43 => 0x1ec391ec05014390246a024053f879024091905d16dad21d2f1e1bb17409030261745d02409175ba
  | 6, 44 => 0x174091900a0245d1405d4c4046f85d374bb2940a6f56f16d3d6f11b174092287e1613b174a5010bb
  | 6, 45 => 0x1807b00d2f2d039160b34bc7b174790255a025291749521c5b0745d1751d1a80c174875f45d19dbf
  | 6, 46 => 0x1908019cfe024051740566d5d7090a3f80a0245d7045d030871747921c5d0305d024050251e7010e
  | 6, 47 => 0x240419cf8024053e05d1185d17409024a5174581745d1905d0243900c46174391740419d292e079
  | 6, 48 => 0x1745b174051b81d46d440e8950245d0245d010090240c174a94e0ed1744617404674091e464295c3
  | 6, 49 => 0x1751e174052ec030980a3f805180030c0871e51e0c0503e48721cfe1185d175c516c0a0412f025c4
  | 6, 50 => 0x27c954785d71c1d2291e1740a174031752f480500251c0300c1805d7185d53544528874bc5d46c8a
  | 6, 51 => 0x1749e6185d0e85d0252f40c79025933f8f91745d254093f8671805d1751b0157d0751e4500921c09
  | 6, 52 => 0x2000517467174db1ec301750a025327290a479c91742647887024600240a0c00a51009721200245d
  | 6, 53 => 0x68d1e010031745d02405024fe190640245d21dcb119ba4945d1e45d4bc03294051e12f0745d07487
  | 6, 54 => 0x51c3921c95710050245d2ac50024094791856c79229b00240319d1e02514174051753016c9f1a826
  | 6, 55 => 0x16dcc0985d16c090156b46c090240c21c7917409479841e45b140fe1e4395405d011821b80909805
  | 6, 56 => 0x1b8091611e2240a4bdcd524951e48721c090250a17409174cd240090108711809024090c11e01467
  | 6, 57 => 0x4788746d3c1747b5c88119c6721d1e0c05d024100140c00c670249f201686dc0916c894791b09809
  | 6, 58 => 0x17458014091912f1e4091756d175740111e024fe174091801d174671900921c09175ce024da16174
  | 6, 59 => 0x540093385d1185d480790e45d478fe024640247b024093f91b46c5d02520481cf5b91e2285d6d51e
  | 6, 60 => 0x160877405d2ec26278091e489010090749521cd20e4dd20009024872ac87174090400c479232953a
  | 6, 61 => 0x240a174092948727d2e3f9473545d420677445d2289f0e4091751e474094705d00d460245d02809
  | 6, 62 => 0x1745d1b91e1740916c6722409024957486400c096c00a1e1911745d17409028672280916c4602489
  | 6, 63 => 0x29202a45b00c8711809118093f88a4d00317409174053f8e21745d4a0bb4c07917409024050253c
  | 6, 64 => 0x280921c67028791a85d174040749524c6750d68174da27c0536c05175200145d00c5d024fe5a0fe
  | 6, 65 => 0x520fe0246a36c1d02409024871745d015b10140900c791a85d0140956c781751b1ec5d074091e591
  | 6, 66 => 0x175464bc5d42809024306d8bb1745d028fe3880c21c5b4bdd316c091740527c0511850024870305d
  | 6, 67 => 0x16c8a010094815c024091905d1b8050112e1e46602409025d51e4670255621dd41752f1a47b0245b
  | 6, 68 => 0x181141745d2a0301740919c5d4b860180264c85d025561185d0285d16c09478fe60c461747916c03
  | 6, 69 => 0x1192f02460030091745d175ad174090309f07439031d60240a1185d1e4090253f1e45d0254409993
  | 6, 70 => 0x1745d6d80c204ab16c8027d205c8091e460118091740c191d721c0a1e45d0e40919d1e1c0095192f
  | 6, 71 => 0x247916c6702805024641755b0e84621d2f480ab0112f21cf9760302291e18009174091746421c39
  | 6, 72 => 0x19cfe0743000c301740907487024090245d21c0919d1e2ec6017404518675441d16c1d241331751e
  | 6, 73 => 0x25dc0140419d2f16c870e9db19d2f7696b18039175d955c0a19c0c5505b478030245d0246714067
  | 6, 74 => 0x17479024600240916c051741d2245d0240502404174030746e024792545d2ac301e59377809175dd
  | 6, 75 => 0x19c8721c0917409024791e46e77c6a16c6725467025bd1745d46c9318009174a56d8030300a3e05d
  | 6, 76 => 0x46cfe074260244621cfe031d11745d3fc5b654670c0fa7491e0240521c671605b3f85d2553a17404
  | 6, 77 => 0x42809174673f8094008a7885d174874d1834509f21de11a9a37800c00c0a025541a91e024095f4a5
  | 6, 78 => 0x1740957575744fe0246721c790145d1752025487174501800a4bd954bc500e45d79009175e3024bb
  | 6, 79 => 0x174090c0090140c030091e51e1743027c094d4fa510a80245d00db616c09024dd46c5d0245d4cc5d
  | 6, 80 => 0x17446794091e51b1e45d0253c47809014ab175cf1753309846025b517478180464740c4e83917467
  | 6, 81 => 0x294603745d0e55c175321ec0c798dd02479010b44d8b32945d0740c0145d024396fc100280921c46
  | 6, 82 => 0x985d0245d5980c24c5d59c60174092ed1b0e85d175e7029201740936c090c06721cab2e07900d35
  | 6, 83 => 0x245d7705d14046024091e45d529723f86e21c79254093f86a3f8090106719c5d46d1b1800a2540c
  | 6, 84 => 0x252f174090245d174301e4871e4fe0245d024874787947879118300c193174465a060174641e51e
  | 6, 85 => 0x1a9a83f91e14004438ab479e840d20174261745d1985b191291b86700c0921c09478053f91e09809
  | 6, 86 => 0x21d1e47805014cd29403228091750e1f97c174050247967c5d0e4044783019c8719c05174091e40c
  | 6, 87 => 0x74871745d1e4dd0c046140092b92f199ea46c87511e902479140bb64d1e011440747b228a111839
  | 6, 88 => 0xe52f21c09024871745d354671747919d1e7685d764d217460174261751b0c0877ac5d1748721c1d
  | 6, 89 => 0x24ab19d2f21c670240c0245b0246414009510092aca517426478876f51e140bb21c5b025463f91e
  | 6, 90 => 0x312f0e40c0141d0245d010dd0983021ce2118464780c21c0946d2f19c67748871747819c5d36c5d
  | 6, 91 => 0x21c1d21cbb47810199540244616c6a1191e174670306002446480fe1e45021cbb1a91e
  | 7, 0 => 0x3f8877cd743f9f24808775df14dc0c024097c4877c1ef024ab175ed7b8097b46064c09175747b0fe
  | 7, 1 => 0x7f1f66b5ec03009025fb7e9ee7e1f97e0aa7cd694e5f7175f64bcfe3f91b7d4fe21db446cfe7d124
  | 7, 2 => 0x3206815931800c75cfe3fa04030fe80e0221c87182013f8ff0305d026003f9ff7f8874ddfe7f5a8
  | 7, 3 => 0x46e103f80921e03180870305d69a0f838876b4fe3fe0d829fd8320b8286021e09820aa1811b3fa07
  | 7, 4 => 0x21e025ca1880921699ee7521785d3f025fa480fe21e16854fe4fc09024fe3fa1417613842128440c
  | 7, 5 => 0x8891e8845d7e51e3fcfe8821f47a1e86e1d8721a174fe174097a21b4921a175e64be195fe0b47826
  | 7, 6 => 0x84d2021dfa2a80c69a283f88789cfe1751e21cfe2a8873f887862267f225840098913988cfe3f9fc
  | 7, 7 => 0x1752f4dc878be0c4dd378ba2d3fe2c21dec8985d46df44fe2b4fe2a8a5317f0093f8fe21dd53f860
  | 7, 8 => 0x7d1ad46e323f80c4bcff4e4aa5d1397d9d721e3121c09175ea8c1ea7ce0a174093f88788cfe17593
  | 7, 9 => 0x8e05d025d721dd78dd1e4805d026057c45d3f9723fe363fded5c087482188d6348ccfe5c1f046c26
  | 7, 10 => 0x8f12f4bda41805d85572860873f80946d708ee031753f46e3a6a0603fa3921c5d480fe7a85d5c9fb
  | 7, 11 => 0x74203884fe7e4fe9088749241174873fa40479748fe085c8fe5fe3e1763d64d74024871761121d72
  | 7, 12 => 0x4dc5d6c4fe3fd72799e60240c0245d8522e3f9377ccaa82d1e82d9c8424375d2f1805d16c5d84c0c
  | 7, 13 => 0x7edb192170175208a88791cfe21e044913786e461745d6a12f4e51e4e6458b9a8805fd3fa4484639
  | 7, 14 => 0x4792f21e32742283f80992d7492a264be1c81d72480873fe044ddf17f1fc64e493f85d21d1b174ff
  | 7, 15 => 0x21e2d3f85d8b05d4805d481b4819fc64def8385b8308721c5d1824d3f8879320e478878e8874812f
  | 7, 16 => 0x480aa21d207dc0921d2f7e85d1812f4822f6724e4fcfe030090257f21c5d8f8fe8f93789a382a931
  | 7, 17 => 0x21d9321d1b6912f6b6527dcfe025f13f9a65c9ed8385d94ded94a1a480fe59a2494650890fe93e26
  | 7, 18 => 0x83e043f860176577f40921e561822421c879560646139814fe4c5a84fe24951ea21df621c5d3f9c7
  | 7, 19 => 0x478fe7e4fe46d1e16df7964fe481d4175fd181206a00921d37478ff3fcff3fa0a3fa583f8606c648
  | 7, 20 => 0x90a0621cfe174873f8ff8520f751743fa0f16cfe3f9c7174ff3f8877e1e06c6553fc871765b96887
  | 7, 21 => 0x47a231745d750fe3f9e089a4b175668c1e84dc0c181fc84cfe3f9d43fe4f7a9b17ddf6699938d63a
  | 7, 22 => 0x3f9728f0090245d7b0fe85c877cde4174fe47a1421d20598097aa4897172599a83f9af7f1ee21d1b
  | 7, 23 => 0x24fe3f8fe21e3d1760547809479208c1203fe5d5c11b46df93f92f3f9c77a9204e6034e5a47a9ea
  | 7, 24 => 0x46d704bc5d5c8fe93cfe97c5d5c05d7c40c83087698ff21c5d955209788721e488f4877c05d21e49
  | 7, 25 => 0x21c5d840fe75d6695a4e024097a91e88e28980fe7a8fe7e60b21c5d1748721e217e2515c91e47920
  | 7, 26 => 0x7e0094bdfc3f8fe46e081752f7a087816613fe367ca3d3fd2f3fa1b21caa3f8fe176494e4093fa44
  | 7, 27 => 0x3262176367f205941e621e209511b92a387c4fe3f8fe031ef21e368b85d815e43fc097c0fe3f8fe
  | 7, 28 => 0x6b655182196717275dd58aa3521c87480873fa4e024875c11e2a92f98ded3fa4d7cd1e175205d0fe
  | 7, 29 => 0x8c25d7d8873f9ed3f92f21c5d21c5d740604e5e88f80989a473f8fe694fe0323a8320c1752f2aa06
  | 7, 30 => 0x47a5721e077f860860094bc87998093f80c21e208ad721805d995c73f92f9912f692497c4872a8fe
  | 7, 31 => 0x5c25421df398a064791b7b11b1760c5d0fe7a0fe46c608ba2e6a1f7692317c8ff46c5d3fa672aa10
  | 7, 32 => 0x263a3f8fe3fa3a4ddfc71cfe46c0c5c972944fe174876c4fe3fa4f64e02025f72a9f685cfe5c0fe
  | 7, 33 => 0x9a087478092a8fe7b1d721d1b4792f0985d478fe7d46046d664e5a8750ff7a97f482191751e3fde8
  | 7, 34 => 0x82cfe2a8098ae104bcaa995a8024871745d7c4fe3fcfe3fa6a030fe176694e52f808fe2aa687aa37
  | 7, 35 => 0x25f721df70266b5d11b9157289a055c0603f9ea3f80921d393f85d175ad99c5d2aa3e3f9d775df6
  | 7, 36 => 0x4dd1821d37174fe21e063fa053f8fe4dcfe88caa175394791e85d39176083f9e63fa0b4785d69993
  | 7, 37 => 0x8966846dad4785d3f9f01752f21d37174fe4ddea47a453f8ff3f85d7e8ff480fe4bd9346cfe21c09
  | 7, 38 => 0x21e598505d2ac5d3f8fe3f8096c460480871748721e5c7cdf691487025b12a9fc854875a5fc0251b
  | 7, 39 => 0x6b4aa88cfe478874805d7d96621e6c90a0b3f8aa4811e024fe024873fa0c2a8fe831200992021d2f
  | 7, 40 => 0x25b19a9f34bd934bc877aa453f887175fc8191e025fc21db13f8872aa5546c094791e4bc875e57f
  | 7, 41 => 0x4c4093f920868269ba6d174fe7c487175374e51b9440c7e85d7a8604ddf093cfe46e1d814097d8fe
  | 7, 42 => 0x21c600248702520478fe988aa1763a1823c4c5394fdea3fa131740921cfe174ff950ff025fb3f9d4
  | 7, 43 => 0x84c2621cfe5d21b1811b3f92f3f9f39bc603f8fe5c92f8145d025fc899f93f80c4bcfe985fa21cfe
  | 7, 44 => 0x9c0ab3fd2046cff7da5d1752f2aa48980878a0873f9743fa194785d3f8873f8fe4e4094fdf67cd1e
  | 7, 45 => 0x90c87024fe174fe4785d9c5f3030871761b3f9fd3f9742a9fc0263b1765479a6e980608e5b146cfe
  | 7, 46 => 0x3f91e46d1b3f8608a08721c878613f3f9fc0262021cfe3f86086a1b181a83fe0b46caa750ab1812f
  | 7, 47 => 0x8e9d51760546d1e5d17283c8721d70599d4480aa2a8aa2a91e4785d8b8fe3fe668b4fe174fe02460
  | 7, 48 => 0x3f920175207f11b46cff86c09478fe21e1990c87174fe4792f491fb5fcfe21c876a11e3f8aa5e654
  | 7, 49 => 0x21cfe64cfe17645479205d0fe4bc5d21c5d4fcfe3f9ea21db11748716d72031d73fd1b64e2847a0f
  | 7, 50 => 0x251e6b4fe1811e21e692a9f921cfe7a88747a729880c5c920174873fcfe21cfe478fe21cff175ea
  | 7, 51 => 0x21d723f8871748721d703f9203f92046c874be2364cff868fe3f9313fded7d9a64dd1e176684bc5d
  | 7, 52 => 0x3f85d46c871752046c8721c0921db12a91e4785d3f92f5d0aa478fe46de4174ff6c5d47c5ed3f9e0
  | 7, 53 => 0x1757282cfe180ff59937480fe3f9201752f479f64e52f21df346c8764e682aa0b3f8ab21c873f91e
  | 7, 54 => 0x3f91e181ea5c91b4780946d2f21cab3f8097505b0252f64c87478fe4bd93174ff4620f21d393f9fc
  | 7, 55 => 0xfe9148721c873f91b8a1fc4bcaa3f80986d2f3f9744bc874791e4be174bc5d3fc0c
  | 8, 0 => 0x9f27b9e4fe3fa709e887460fe3f8fe9d6799e0879dd18968fe9da76968fe9d4ff3fcfe9d2739c0aa
  | 8, 1 => 0x3fcfea10fe3fe733fa76968aa9c67fa0cfe21e75a0a812aa8021cfe9f6709fcfe21e7e9e27d3fa5a
  | 8, 2 => 0x3fa8d2aa8da32702a918a2e8aa24aaa26719d2889fcaa3fa78a1e789c683a1a853fe81a0a8121e70
  | 8, 3 => 0x9d67c969183fa79a2e749e6793f8879de862aa7aa38fe9f6713f91821e713fa713fa892aa87a328a
  | 8, 4 => 0x9dcffa167ea2276a468821cff9e8fe9e4873fe743f8fea2e8b3fa773fc879e6733fa84a2a70a428f
  | 8, 5 => 0x3f8ff21cfe3fa75a22883fcfe96a779f2703fe80a31189da813f8fea24fea1687a16749d2929dcff
  | 8, 6 => 0x9d8fe9ea7496a5a9de8821e839c0879c2859f8ff9f8fea0a9121e7021e7a3fa8b954fea2e73a1e8e
  | 8, 7 => 0xa1a5a9de79a16743fa7f3fa7a9f1183fa7696a8b9ee792aa7aa2e77a167e2aa5a9d67d9d6909d291
  | 8, 8 => 0x9dcfea427da3caaa30fe3f8872aa869e8879f4fe3f8ff3fcff3f8aa2a887a0e8d3fa853fa7c9d8ff
  | 8, 9 => 0x9c27a3f8ffa24aa2a9182aa743f8fe3fa8c3fa713fe823fa859c0873f8ffa28879dcfe2a8ff9e0aa
  | 8, 10 => 0xa0887a228b21cff21caa2a8fe3fe889ccfe21cff9dcfe2aa70a34aa21e7b9d0aa9de7121e8221e91
  | 8, 11 => 0x3fa7f2a8879e67a3fcff3f8fe96a81a467021c879d6733fa5521e5a2a8879e6709e8ffa04fe46277
  | 8, 12 => 0x3f8fe21caa968873fa73968ff21e749c4fea08aa9c0879d0fe3f8ff3fcfe3fe863fe7721e743f8ff
  | 8, 13 => 0x21cfe3fa74a0a703fcff3fc873fcaa3fe559d0fe21cffa0a5a3f8aa9e487a04aa21caa3f8fe
  | 9, 0 => 0x461184625595518462554611846255
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 5 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 6 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 7 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 9 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 10 => checkCutEntry dom_59 roots_59 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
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
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 367 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 352 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 367 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160)))) (range_split (range_split (range_split z4_176 (range_split z4_192 z4_208)) (range_split z4_224 (range_split z4_240 z4_256))) (range_split (range_split z4_272 (range_split z4_288 z4_304)) (range_split z4_320 (range_split z4_336 z4_352)))))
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
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1363 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 1360 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1363 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496)))) (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576))) (range_split (range_split z5_592 (range_split z5_608 z5_624)) (range_split z5_640 (range_split z5_656 z5_672)))))) (range_split (range_split (range_split (range_split (range_split z5_688 z5_704) (range_split z5_720 (range_split z5_736 z5_752))) (range_split (range_split z5_768 z5_784) (range_split z5_800 (range_split z5_816 z5_832)))) (range_split (range_split (range_split z5_848 z5_864) (range_split z5_880 (range_split z5_896 z5_912))) (range_split (range_split z5_928 (range_split z5_944 z5_960)) (range_split z5_976 (range_split z5_992 z5_1008))))) (range_split (range_split (range_split (range_split z5_1024 z5_1040) (range_split z5_1056 (range_split z5_1072 z5_1088))) (range_split (range_split z5_1104 (range_split z5_1120 z5_1136)) (range_split z5_1152 (range_split z5_1168 z5_1184)))) (range_split (range_split (range_split z5_1200 z5_1216) (range_split z5_1232 (range_split z5_1248 z5_1264))) (range_split (range_split z5_1280 (range_split z5_1296 z5_1312)) (range_split z5_1328 (range_split z5_1344 z5_1360)))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 1232 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976))) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136))) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216)))))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 425 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 425 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 105 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 105 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (6269950759429995772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130415__k11_aux

theorem PEqualNP.Outside.V_meta_130415__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269950759429995772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269950759429995772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130415__k11_aux.upper, PEqualNP.Outside.V_meta_130415__k11_aux.lower⟩
