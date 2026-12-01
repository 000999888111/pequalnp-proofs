import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103110__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffff00ff00aa00000000000000ffffffffff00ff00aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc0c08080f0f00000c0c00000ffffffffc0c08080f0f00000c0c00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff00ff00faf0000000000000ffffffffff00ff00faf0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0ff80faf00000c0c00000ffffffffffc0ff80faf00000c0c00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 104), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (64, 72), (64, 96), (65, 73), (65, 97), (80, 88), (80, 112), (81, 89), (81, 113)]
def r1sG : List Nat := [8, 9, 24, 25, 25, 32, 33, 40, 41, 41, 48, 49, 49, 56, 56, 64, 64, 65, 65, 80, 80, 81, 81]
def r2sG : List Nat := [72, 73, 88, 57, 89, 96, 97, 104, 57, 105, 112, 57, 113, 57, 120, 72, 96, 73, 97, 88, 112, 89, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [89168641876040, 89236958693472]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xafe63e82
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c0002020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030003000300030003000300030003008080000080800000808000008080003030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3c3e0e661b5a00ffc0018e7f00c0c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3e8e663b5aaaffd0abae7f01c8c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 71), (18, 22), (19, 23), (20, 22), (20, 52), (21, 23), (21, 53), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 86), (70, 102), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [6, 7, 7, 18, 19, 20, 20, 21, 21, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70, 70, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [22, 23, 71, 22, 23, 22, 52, 23, 53, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 52, 112, 53, 113, 54, 114, 55, 115, 96, 97, 98, 71, 99, 100, 71, 101, 71, 86, 102, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [93678925668404, 93627167957044, 91427825934407]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffff803ff001fe001f8f03f0007f879c3ce39e1e181fcc86d6666565bffffe0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaae5bfffffd03ff401feaa1fbf53f42aff87fd7ceb9e1e18bfcc8ed6666565bfffff5555e04
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 48, 52)] (by decide +kernel) (by decide +kernel) low_121

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 22), (19, 23), (20, 22), (20, 52), (21, 23), (21, 53), (24, 88), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 86), (70, 102), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 20, 20, 21, 21, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 70, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [22, 23, 71, 72, 73, 74, 75, 76, 77, 30, 78, 31, 79, 22, 23, 22, 52, 23, 53, 88, 57, 89, 30, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 57, 105, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 72, 96, 73, 97, 74, 98, 71, 75, 99, 76, 100, 71, 77, 101, 71, 78, 86, 102, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [91376288620616, 63974716937785, 93660839823431, 54001080669748, 91462185672775, 63888817610811, 32088881632820, 92480095347528, 63991896819769, 56278132344889, 77129479440480, 31035890407220, 56192455952441, 93652621419080, 91478998403168, 91427425569120, 89168675562056]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 214
  | 7 => 1335
  | 8 => 997
  | 9 => 59
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x52310d6d30047bff
  | 6, 0 => 0x5463c42b5449acd7523d7b2d4f9237fa4f2a97d54cd25c2b4c0dfd034a219f004a0b4bf448db6aad473e34d14655561c443c1da94317e327417c61c84149f1783f713aaa3e5fa2873d0cd4423c4a03b63acb31b3399e1cfe38028fc73701c371327537d231bc74ed310abc0430d6b87e2f3a8aa42e8d3d042e52f8d12c0753bf2b28d00e2b2439b32a0b22fc26b4151521d233c11fed16301f94a1201e79e7ec1e68dfb11b897fef1a90d5fc19a84a20195f690c19513bd017f6bf5a17821429148f02aa1346b5fc114540050fa9bf150fa1a4da0e62baa80c9e49b808e97e1a0802acd60559871705512a3704e3e72003eb20ac0239995400618a9900230636
  | 6, 1 => 0x9ea627909c67beb79c4dcad59bda2ff19b5459809aa0f1cd996d358497af7e17966320af9658b7a88f660d4f8ec7f8698cf978fa8cdb9e198b72df238af62baf8ae9f9b588c5d4d388a019d187de4a1d86a2239d81e9e2fd8127227680c8bf597ef4bc1e7e00d9be7d95f99a7b31b0eb7ab0015979fbe44c7906935b78fe2a20789afcba75904616718219f5703bf0c27009635a6fc3affc6ec0bf7d6e9420496e589f686e249d4f6c74f2946b83b0226b250735686ef5e065a4cefb64e6d5ba64aeb79a642d33726375d358636591d663388f06613f39c6608a7e65601150b35ea105c75e0cd01e5abbce73594311d4591270ca584fe87857fa34ed56226b98
  | 6, 2 => 0xe1014a07df4548b4dd12dfd1dd09bf9ddc7f2d6cdade9f3bdac73649d99e4a44d97f1201d8c9006ad880e2bbd80dd50dd61d19b2d49abf87d4818c7bd3e0f3e5d28f9552d12d4ba0d0ef2f8dd05aad93cf6db5ebcd89b8b8cb97c18fcb1d0069cad1f585cab6b028ca8aa795c5190421c4252ca6c405e489c3bedc65c3036550c22ca502c2220913c0577e98c001035dbec6adcbbebbf161bd760cf5bc784f37bb91db44ba1d51b8b96108cfb7c41d9eb78a3e56b77fee57b50c5a6bb4de579eb1c02771b122dd1aaeb2d146acacef26ac8621ffac28bbc9abf4073ba921cf78a5fae254a5cc402aa537dcf2a44b39f8a4376412a370b51c9fc4467d9fac4d94
  | 6, 3 => 0xffe8c203ff04b439fef41777fed3f6a6feb45bfefe724246fe0a2758fdffbd8cf77a6e83f5d78a13f2d7fa7ff23d11bcee843f1fec27f9b2ebebc7beeb204e2be7ef5af0e76c42d5e704dad0e6c9c847e4eef6c6e1376e0c
  | 7, 0 => 0xe3a65150e150fb00dbf61cd0d8242e70d6c20160d1cb5990cfefdb80cbe7aec0c53cede0bda75390bc14fd20b9cd77b0b6370810b54e87e0a6e173a0a634d600a35e04f0a16031a09e8b8d709a313860990f8f6094af26209451ef709380fd4091783d608ff05a508c5f60d08b20ca8089a90f10894833f0891d3ec080e649b07dca6b807c4f17b074f5184072f7f9a0703f3cf06e6a5af067fba65060a6a3f05cd0c7904efe59204c274a204bc7839049e4094046c56c703afe7780346024903037fac02f1115b02d77f8702d6b59702b5072002af43b6029be8b60220a75202091bed01c1d4af01701e9d01520e1400fcbcf600ddacaa0033d29f00173993
  | 7, 1 => 0x195deabd1935201219011df9187aa23a1874ded0185335d21838238b17bbf6e5176dcd21174963751723dbcb1706bbbc16aed34e169a057a166030cc165ad6cc164c7bca160187df15a62dff158ea45c157a2934155b231b153fddbe1513d52b14e9bf2214a27132142c76a413db80c413cca60e13b0aa69138e489613870ab21385109f137d159a136a28bd13502a15132f3bae130cb9c812f79db512b0971f1266300812373fbc12210860120d0f3e11dcad8f11c0834111b08d6d11afeca81139cdfc1109d36910ffcc9c10d0e74110911804105fae6e101a348c101329a210048b0e0fdcf1730fa231b70fa1a4da0f951dac0f8792400eda3acc0e977a60
  | 7, 2 => 0x25a9658c2567ccd1255ab8c6254d36b02525f79c2519c38225165e1b24b2ba81241bded523daaaca239816802378220f2347de01233d998e231151c2228d49a22280519e22776461226f8be621bc965e21833ea1214d3cad20e5525020d44a1520cf6a4720cdd00120b904b8208cfc25206c5824205b4efb202c095d2014f6c6200418631fe02fab1f83d1e61f714bb31f23ed1d1f0aba111ebb6f221e99ebb21e6a217b1e419d601df8bd821d18c2e81cf51ab41ceaccc41cd9d5571caf01861cadccc41c71e4881c5e9a9f1c1b4f211bf5e1041bbca6341bbad30e1bb123a61b887ddb1b5f839e1b56186d1ae3db291aa030a61a48036e1a4445a419f6e381
  | 7, 3 => 0x2f4f3ae72f3605002f2ce4cc2f1cdf502eecde952ea2529b2e52f8d12e2d98992e1cd4c82df7d7e62dcef4e22db8c1c32d7813492d46e0c92d2626e52cc663a72cbf2b5e2c8ed7c32c76e7bc2c6000622c5fa0942c51623f2bc41b672bb7946e2b895bc02b87e9732b6264c42b00135a2ae907422a9d14172a7509e22a3660b52a23f4e02a11410629ecf39b29e3487529b65cf029118cb728e7344628b46a2128a985ec2899f5ac2891e9e228727a442831dca6282aaa3b2827618028181b2a279c0d672792ed33278b7ca527658a052763609f274327e327085b0226fd19a026cf67d326c7c58d26bde4b6267a268c265d7657260419142603011525f79ed7
  | 7, 4 => 0x3d2e78ee3cc63f523c766e513b8dcaae3b8d52153b6a675d3b56b80b3af7f12a3ad6b3e03a6dfa2b3a6769953a1361173a12801f39cae2fd39c5acda399419c3395d73d2391876fc390d6cb538dddf4338b4604b38ad6ba8384b127a381e1c90371bbcba36e9b4de36b1274836ae2358367e9fd23674f554365c1b033652973f35d77e8e35d2ac5935bd43ca352a871635001e8d349c32e3347febe23456b3bf33a2557d338d7ef43352c39633153461330b3971328181fc327dfa05327888863245056c32385ea931ee013d31cb1f32315db29d311bb38730f8a76830ea050630e893b330c1874830be633530ae718d3096061d2fa77c282f5f39e72f54374e
  | 7, 5 => 0x498de1cf4982a83a495d7fa1494aa0a1492912ae48fb6fdc48eba98648d1af4748a6f85548471d16483e998a4800f8fb47c2e0ae472c79c2470a627b46dbfe3246cafe8146a7880d45d1dfad45553f884519501c44b37bcb449cab7f446036eb4434ab20439b6892434e2aa442d0432442cc368342b7951a428bfec14286ca78426d23c9424d1e514234e402422a4e42421dfd19421a610e41ee1c4e41c9edef413538524128b85840cb0ceb40bd809d407773e1406732c94062af313fbea8f13fa53f6b3f7bf80a3f61959f3f0ca2f23f0028873ee490dc3ea0d5ee3e5784fc3e4b1ee13e0eeced3df1af803de04a3d3dcb5fbb3da1925e3d6d90453d2edc59
  | 7, 6 => 0x551f462254e2d8f754c5c3a154adaf9554ac180854907275548979ee546fb41b545f48fe5431929653fe502253b74a9a5372abb0535ab975530a146a528bda6c526492c85249aa2d523555fe51faa84251bceae65127d968510e3f3a5105728150f6596350145d9c4fe2b4ad4fd735c54f9dc3754f9b58fd4f902fbe4f6d14b64f56601e4f475a144f3dc68f4f27baa24ee0a3f94e6690584e04f6154db453214d974eeb4d9065bf4d6c88044d5727714d51dbb64cdeec904cafc42b4c76b6584bf834c04b9d19a84b81d44b4b55cbb84b4d97c54b453a6c4b2021784afb74aa4add0e754ac5b9a74abafacf4aa28d594a4638e349f3b1cf49dd75b749c3ddf9
  | 7, 7 => 0x5fc85b925fc444005fb94ce95f58cc9f5f57bf115f1830405e7334735e5e75555e542e935e1f4b115e0501665dde03f45dd4e3c05dcf6f935da43b845d6411ef5d4a518f5d448e255d2738d75cf758fe5c64ed535c4ac3c15bff5dc45bce6d9b5bc1c96e5b5bdba75b2b97465ae63bb05a9addfb5a9269665a5319465a3f1ea55a2ad2705a25d20559e3e2aa59b96e7759b50b9858fc3f3e588dd5fc587d3034583a283457efe95c57b3b768578f333a57896fd0577cac46577b60b057725e5657105f8757070c4f56d22b9056d087e556cf2e8f56b5173b56ab2ee3563d0efb563011c7560171f955e5f96d55ca1a565596417f556ef3b35565e3aa554ac3b7
  | 7, 8 => 0x6c11d7556ba88bf96b828e3b6b68de716b3c4b4b6b2507356b105ed16af397156acca3e36ac05b686a5d6d8d6a2a681b6a09992e69f72db069944ca76937a9b7691ce45e690ade586903158268f20d4768d9138c68ba7f136889e073683aaafd6810395f67daed8f67ba188f678286006769073667479495673f4c2865f834e665a3f96a65a1aa9e6546d6d464e7d4c564e4a61b64bc79c564b2fce3647c5dd1646f49c6642d33726414c6136403b65763f6989a63e896a263da69666368653462ccf2c462afc3ac62750143625c6f01624cbc8961c4ca0961ba7c196181971b617e618d6175703f6107235260c2b5c860ae44c560ad96c6600736a45fe8db15
  | 7, 9 => 0x7915f6877911f3f07907e9167900bbea78dc266778c7fc7178804a33786ac26e776d562d7752afe97713c9a1770b5dba7708dc6a76f60c5376f25705768628ac76382ba3761b003275eb62dc75e1679175b65fd375ae762f75ad6749759330d27567283f74d11cd3748714507480cfe873ed845973ec8ea573dba24373b93c3b737288607318b350730835df722f1a6071bb686171a4de5871865e39718219f571422e3d712f4fe970ff8aad70c409cc70abd6ca708c04e0706079156fb1d58c6f6c7b246ed9ebf36e93a4626e85793c6e3170506e295eb96e13b0096def1a866dd475796d9071996cf31dd56cf2899a6ce793366cd6c8606cc0946c6cb6ebe1
  | 7, 10 => 0x85d32e1385c8c27185af0b4385666c8385325e86852758b68494ef12848f9194847892e4846045eb84554d61844ba75f842f35f4842ce84783fff4048395fa12832734518303c5de82f8317e828bbd5d82649a2081bff50581ab1ba08159c9f08146080f80ea673580b0623380761e00806c4422806bd01080174aec800163fe7fcfd85c7f7740317f570ff07f1603c37ed72b9e7ebd748f7e90890a7e0913087d9d1b4f7d6c15fc7d475ee27d3698b97d0d2faf7cd4ce537c674eb07bf5e21c7b9c8d817b6994847b4e4f277b4e07a07b3cfa317b2df68d7b22aca07b2246947b1569587b0c71ee79bc33b4797babda796f7775795538f87929a79179166a9a
  | 7, 11 => 0x91ef0dee91a06b6c917a4b4e913362cd9113a2ba90fd3acd90faa97290e9361a90e847ba90c20f4b90892e68906cc8fd9021a2cd8ff1716e8fe0a3e08f9568fc8f6c11a78f599bbe8f212ce38ef38f198edb91a18ed7b53c8ec54b3f8ebddac68eac1c1c8e8f31768dd917598da15e9c8d6196138d391bff8d32f1478cd964bb8cb286098c0c10e38be6761c8b7af3948b7973b78b41cc588af201d28aa6c8a88a89fb078a6c67b38a3541e589fa684089f3052f89a81592892ffc6e88e8d01d88d88a2d88cdd0f9884a06e7880948ff87ef607b87e6404787c77d85875bae1686e9adc286c8e14d868e9052868151188645f2558624ab3a861c2e0f8612a8a9
  | 7, 12 => 0xa13bc272a12ecd69a11191f4a0af4fdca0ab992ea08d7b9c9ffe549f9fb7ebb69f73db939f3403d49f1ecaed9ef5815a9eecf1c19ee8402f9ed2da6d9ea627909e7c33f89e2701e89e2165459e1e2fe69dede79d9d693aad9d6834e89d4cdf899d1992669c542b6c9b0cbe509a9a9c9d9a8f70539a5746929a552cae9a3f7dfe9a3e72399a2a8d2f9a1ae87b99ffa31e99d39a8b99a96ef6999572f69969f8b9995eded0993a630598d1428798c4220c9886f9ef980446f197b68f5e97b27a7e97acbdb1979656a2975b89c197332a1497047a5c96ec295d96c84868965f42d895fee267956f33f7949cb6d392cbdb9a929de29c9258c13692228e6392106428
  | 7, 13 => 0xaf9c5338af750a15af5c0aa0af586127af2f93d3af1e1cf4af18598aaf133f45aeec25efaec6dd05ae532b4aae46bcf3ae3a189dae1cc239ae0ab91aadc1bc9cadc0bf04adbefb81adbe34a5ad789949ac9d4b7eac8755a3ac65e7a8ac5bd2c7ac52b293ac523555abfe9dd5abef5dd6abc7603faafa63baaa9420a4aa7ec95eaa5056b2aa1d5a1ca9f31830a9e134e3a999d69aa98fd9d3a978411ba92d2baba92d13a9a92a36fba8184d96a8069e47a7d8b92da7a34756a77c3381a7732e94a5ecd2b1a5b70c88a544fc09a53a7ac2a4dddfcfa49337c9a488fc3ea407a841a2feb719a2fcfb56a2d4b0bba2d128c4a2836283a1d88848a1bba7cca153eff1
  | 7, 14 => 0xbadec4f6bace1b3bba7e2584ba4e8a93ba4cdd92ba2102eeb9eb58bbb9be1247b98de3f4b94cd0e8b9375b9fb9279b05b91d4ddfb9092fb5b9012b50b8e1ccfeb8d0c4b4b8adcae5b8a17599b89a4bd5b888e3f1b846c6edb81bab46b8160f6db7ae08a2b7a1f54db77241e9b7599c14b72f2cf1b6d3c395b6a0808bb678c9cab60cddb8b5f18713b5f12616b5e76f9bb5ae34cbb57b861fb55bb435b530286ab50c5a6bb484c6d0b4098ec8b32dd002b3121ee2b2df2d80b2de4f3db2ab907ab28597f4b1bad7c1b17be717b1556ce9b13fee63b135f105b11e3baab08b28f8b03607c1b02dfc91b0040d53affadb47afe00e26afdf39f1afc067caafa095e0
  | 7, 15 => 0xc5c38ed1c5bade81c56630fac55a2346c53154c8c50741ccc506b13dc4ef3ae7c48511e2c45af3f8c4566dbdc43be9b6c403ad38c3eaac78c3e25d53c3a53f24c38757b6c33a5035c3031b4ec2589c56c244f79fc1ef4465c1e6d52bc1dcdf04c18604b2c1609695c1498822c1384c06c1275bc5c1065cbbc0c99b53c0b3ed53c09dc5c3c08cc531c07bc497c047c27ec03691f8c01867f9c000232dbfee87bcbfdc2143bf9f4a40bf9a88d3bf57f4fcbf46046bbf2e94b3beb54e79bea16afebe8be309be31eb63bdcc3961bda6d551bd482c64bc5b4d60bc4b637fbc21c0afbc0b478bbbfe3380bbd88bbfbbc864ccbba811cdbb70eca8bb5dcec1bb34bab4
  | 7, 16 => 0xd2c617f7d2b1965ad29feb48d28a48fcd275bea4d230cccfd202a09cd1d9204fd1d4c5dad1a91410d19870f5d140a754d126340dd10f5981d0a2f2ecd0563805d027902acfb91ec9cf007eb0cefe6ce8cefcf6b9ceb9b6ddceb75b5dce9f144ace91621dce7c4248ce4da72fce143b7dcd9d804ecd886acdcd7830fccd726d92cd679067cd3d5fe9cd221a8ccd184e09ccf611f9ccb2b244cc88d239cc731093cc623daecb214f4fcb03894ccad67017cad1f585ca8794b4ca3cff01c9f7080bc957393dc945605bc91bed65c90df1b9c8a5f2a2c861f688c820d431c81f2730c7e261f9c7846e85c6db6c58c639282cc6301a62c61e73d1c616139fc5c6048c
  | 7, 17 => 0xdda7b50cdda19263dd8c6fafdd777b33dd749ccbdd4a099fdd455094dd3d3700dd1950dedd191330dc9f5b07dc5e3c52dbef145fdbbbd8b2db8b9fa6db620d20db2135bedb126aabdaeafa2fdae8fa02da89dfb6da84ad02da208f12d9ec8cf9d9c529f5d969bdaed9653f2fd95125ffd92f797bd8c55910d8bcdf0bd7c9d0fdd7afbafdd7a4e8f7d74b9fccd72631afd70629ebd6ecf6dfd654ba97d64c5e49d63fe40cd627f433d61f72c4d600bbaed600ba5dd5f4d95dd5b7f70fd57f5945d4faffb6d4f9c91cd4d97a80d4a27a0dd4a25d6ad46a395dd42cda16d40d082cd3e17c61d3ab40f6d39c51fed3984e2ad34f0269d3462c4fd30fc504d2e1e68e
  | 7, 18 => 0xebf02b58ebcdba36ebc656c8eb9028f0eb5b6847ead28c38eab89a10ea86bbddea5ac554ea2a57a9ea27aeb4e9d2a346e95de944e92f5526e9061e23e8ebd523e8bdf12de8a85c02e87bdcd7e8773174e85339ade83af8b5e82e1261e7d97a98e7ce666ee668c321e618b202e5dd8716e5d3c32de575d4bfe4d3fea7e485ba91e441dd62e403b329e3e75bade3d9d697e371d35de36c142be35afae6e2989782e270f368e2646d41e238abade20e9720e1d82185e17c80c5e13de105e13c4d92e123dac1e0f8803fe0e1e53ee0bf6817e08e32fbe062fcdbe02ea024e01c9ac7dfc005fcdf7e4a35df0f2d53deea97d0debad3e1de8d753ade50faa1de4894d4
  | 7, 19 => 0xf67d34d1f66e5f27f5e99d22f57b8d90f55cc17ef5448081f4d3bca8f4ba3161f4a87c20f4959a9af494a606f48dc47df47986ccf473714bf4694b06f40e2feef3ff4328f3e928d1f3aafd0ef383f695f33ec79ef2cf0fadf2aadc43f27ed3e3f264f621f25c94edf2536c16f24d3e18f2366f09f2288866f19ff405f0efa983f0c94cbff0befecff0b3f493f0af8180f08ed41ff05a6807efc2b789efc10a88ef485ecbef23c38bef189e53eeefc172eed4678eeeb9d944ee936416ee5c41c7ee573222edd8a7d4edc258afedb1d2a7ed8889f2ed853575ed755617ed23f03ded0991efecfba301ece089b5ec5b0c38ec4ed445ec3446d8ec1a5c24ec1a55b1
  | 7, 20 => 0xfffdc19dffd52eb8ff958801ff797c13ff3a73d5fed634b2fed01455fecbfde1fecbb93dfe611dbdfe172c6afe0093cffdc0814afd9c6aa0fd5df726fd3f3366fcead502fc792c06fc6db308fc67ec09fc5978d2fc3b2686fbc6e395fbac0ab0fb9fd784fb965278fb762a92fb44f4a7fb3a3182fafe80bdfaa06856fa920a63fa7ade33fa6d2ca9fa2780ecf9fde3c6f9e8ef85f9c94e43f9b12052f9494da8f93bfedcf92eead1f8f9f519f8b68fc1f87c35dcf874c9fbf85763bff7fd7f57f7f01294f7aedcd5f78595cbf75b0221f7361cbcf71c100cf6be1b59
  | 8, 0 => 0x10bf0189105fae6e100ddd37100673930fd78a7a0fc3b1df0f0eb80d0ebf39420ea43b7c0e0eabe20dcb36fc0dadfa5a0dac57240d3268a60cd5cba30c773f860c5d09e50c51f0e90c3965cf0bfe0a830b15f2c70b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609b19a3509362f25090539cd08f35af207c4f17b078c2302074f5184072f7f9a0703f3cf069910f8068a02260650719206313f63053879fc04c06354039fa6b50335e21d030b9f2e02c61e3b029f3d030207384501dbcf0801b3d98b01701e9d012c952501203cb5011ae94c00e34df100ddf2a300cfb35b009aa86a0028e6e600274461
  | 8, 1 => 0x211ed87820e76f1520d53b2f20d44a15209f67772073dbac20413c611f714bb31f6c42e51f62a8161f598dcd1f1de2f31d6cc1251d6b14241d29cf891cf51ab41cca14431cb620801c92f1f71c4f9d401bfa5e071bcad3701b7a5e6c1afe2ed51ac0a6871ab0bdc01a8a871e1a69146e1a017ca419d9378519cec22119adf713191da05119056fde18d249fc17beeb92179e9253168f19c115ecdf7b15c9f8f4155b231b1526407d14e4c638143b447a13e066d313e03d4013d5d67113b9b29913b0aa691398ef50137f559c13753dcd13741cbf134c04e313172ba712afea60127e0843120d0f3e12034bf411f2fca411afeca811aa665d1134d98b10cf47f7
  | 8, 2 => 0x316461b030f8a76830ef0df930e2f8b830be6335304d10ac2fa0f73f2efa42272ee480802ecb0af82e8161812e4d59812de250752dc2dfc42dbc729b2d9c2f0a2d8fa4172d85324f2c54b4db2c1b908a2c07c3d52c05ae5b2b7606152b61d0852b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb298a64c9292cd5a028e43b1e28e371b928d33cda281f543527b71d74278bc2742770017726e769e82651bd62263c19f42629e4ba2617efd52603f20d25eb3ab6257f0c5b254a64ef25050bbd24ebbc0224582c842406283b23d66c01237cdf7522643afd224ab5592240676921fceae3217a73ff
  | 8, 3 => 0x431145a44273a13c426ce2424210a9cf41bedf3841a5e610416b83fa4157e95441579f7d4129e34b41063c8740c7e70740bb7374404f1c0b404bf1994004bb263fa2db913f6bf1183f3c68383ef803273ea9d6383e8e344a3e70b6583dd5d1c13d0801793ceb48163c7335f03c5a87423bef7fd43b6409d33ad1ad2e3ac240543ab9038339d18c6139a231d3394fb8b4392c4c5d38e1339038b59803386f3fd6379bce5137839df3375cae673758d8c136c21e2336b8da2f36703f8936650291360b263135d77e8e35758c3a351f28e73517af4534f241283415ef49340a2dc333fa8a6f3380ffa732f7a626326090e2321af59831e4c1ee31cd2cc231a90883
  | 8, 4 => 0x548865cf547a381d546fb41b53af9a6d53ad0ab153a138d5536d36bc53064a7252f4ce4052c74340529792315259d3f651e8ca4851b693ab5146eedb50f2b44d50a5f51e4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d60ad1d4d1f0d0a4c976bcf4c197ce34beff0934b9d19a84b8bd0864b7de2204a3e12424a225d6049d14abc4999d4f84982a83a4979bcf248c49ed04881287348729a87485d335648262bfc47aa8650479eb2bf4747e7a84729fcca46a7880d467d24f3466ebc01465f8381462e36a1460f732745d30e8d454ab35b451c491b451b37f944bce07c44a1f9124464ac9d43ce3f714328eb01
  | 8, 5 => 0x640b0b2163edca6b63e0daa36341849a632cf89862ec7d2c62e4a82462c0d36d6256236e623d59bb61f6fab761c4ca0961aab76f619d587e6175703f61437d3a611f4c9560e2837260de9ed75ffebdc45fe8db155faa0f485f9c88fb5f09e6af5f0070025ed814615ec4e5225e76f40d5e46c38d5e10b92b5df356535d9313835d2960755d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c4f4d0e5c2d31435c09abb45b9300ff5b104e755ad63cb15abc8ed05aa362225a85d80d5a659f515a3189ca5a2ad2705a126cd75a10bfd658afec95586cdc5d5843cc1457f54dac5709eed656dcfc7456cab36256bc14ea55eec6f455b56957555817c954faa4b6
  | 8, 6 => 0x7349f806733d97b772f0848b72b08f16722f1a60716e180b712eded37124643070c409cc709f29e0709007b3701382ee6ffb47d66ffad12e6ff842d26fefbffa6fe72bac6f7703606efb5b9c6ecbe70b6e9f6f316def1a866def14606ddf9bf86ddf391b6dd35ccc6dc9ac696db13d6a6d9071996d7021b16d097f346ccba2d86c7230226c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916ba28d866b6945db6aad1ab56aa615616a971b296a49ed7c69a020e96990f250698745fb697fbbe56905f1de68cac957687be4eb67c38335670c27f966a00faf668492776673a3f36633c4bb65a3f96a65a07173658d4dec6589e6d0655ad617650d0185648b31c7
  | 8, 7 => 0x7f3218677f1aac2e7f07cb617ee8f9c37edfe1557ed6088b7eb1fcf27e439ce07e29b6107e29734e7df89e587dbe67387cd1c3137c6652a27c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b4f81ea7b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a72d5957a4a86af79fe75a079eed83c79eac4a479e8677d796de2c778dc266778bbf1df789c2ad678684b4e781bbe887761408c771805597703944876f5200b76ccd5727656ba3b7646b1b37610422375ae762f75a338447546e97a748f851c744b2fc67433b9e77432ac4a73f2d57473ed845973d6544573ce2ab673c806ee739aba4d
  | 8, 8 => 0x8e6174548d8d8c8c8d7d2b808d6196138d1ef3018cf9d90f8cf5db518cbc55858ca08ee28c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b46ae338b44b64e8b313f378af104c38abc432d8ab1aaa88a80765f8a59084f8a31c0758a2e6d01891d8b73890870db88d988be887fc3178836d176878f7c00873e4523873abcfc873a781286ca8c49869920c38679d8ee863e8dca85f394f3855fe1768552cf1784a4eb09848e733984833e2e847d64f584554d6184515c628418d0d183a2a3aa8379858d8335bccb8326c83f8319792382bdd06b82912c538269d18281825f1680f8674380bf2f2980761e00805cdfa18059a252800163fe7fd0a08c7f4e6f71
  | 8, 9 => 0xa0580e3aa01ea3699fdffdca9f7083209ee876949eb37de09e7fde839e3da5289e2ebeaa9d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9b53d3019b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199e605dd9980045f99563c299953801d98c4220c98a02c339856c76d9838f144980b9786973ed5bb971b78fa96d0746a96bfd52d95a94f0e956f33f794a40e8994354ce093ef512a936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e7691d4f78c916cbbed913ca0a89132947790f3b9b090e558af90bdf75290bb5efa906cc8fd9052b663904481bd9016997d8fd5b8278f7e85b78f7e68f48f7b7f1a
  | 8, 10 => 0xb02a5e0aafe6373aafb0ccd5af1e1cf4af18598aaedf1bd4aec60e88ae5f719fadeac070adb40031ad8c860fad59fbe6ad3efc7bad2b887fad236b49ac857047ac6a2aeaac0707d9ac040c56ac03c689abfe9dd5abb93d63aba938e9aba72f48ab8d39dcab623f55ab5143c1aaab0016aa8f5ebaaa83b7faa9dcb0daa9167427a8fc6209a8f285a3a87d0737a854886da850758ba8249728a81cf1a1a7d6ccb2a7b45779a7a34756a7451c10a7325707a6c36e48a6b6a45ca69ea38aa641cd3da6132c8fa5b90342a5979a20a4dddfcfa477a994a46d1040a44f8f04a3bc95ada31aba40a2dc573ea2856c09a22ad984a1227608a11191f4a0cdf1f5a08a9f8f
  | 8, 11 => 0xc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c188a4c0c1162fb5c0b1d38bc05ae385c01f313fbf203be4beaa9bedbe9151c1be46a967be3cff8dbe137c31bdadf2e6bd29a123bcfc50b1bceb6dddbca76cc7bc61b383bc358b80bc0b478bbbfe3380bbe65413bba1d803baf6b536ba7e2584ba6412eaba5dd02cb9eb58bbb917cd8fb8c5c946b8a6039ab7f3667ab777c4cfb7687b7fb7304f88b6e81122b6c6f64cb6b87180b6ad522db63c66bbb5ae34cbb54ee1f2b5416367b521d7e2b3a73663b398956eb38e477eb36f1e86b3294770b2eae545b2c3d893b2840b19b270e6dfb1c7f7b8b1c03c6db1b9b89cb1b07a29b1835a13b12b8a76b0ba412e
  | 8, 12 => 0xd2ef3c3dd2e7ae7fd292fa8ed220727dd18f0176d170931fd134612bd0cad57cd0a58c92cf7e006acf539ec1cf2bfc21cf1e1ca8cee4c0d7ceb0de56ce077de0cdfdc547cd75390ecd3d5fe9cd221a8cccf611f9cbeb459bcbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2caff024acacc134fcaada87dcaa8a944ca6f605dca247a61c9a9074bc95ae30ec93813c2c89dcc01c88e04d1c8056c20c7bf2e41c78ef939c74fc98cc749d4ecc6961c3bc665ab70c65c11b6c5c05a0ac5b466f5c5abd254c56e85b2c4fea445c4c3a943c404d970c401c7bcc3b2d527c397ce49c35c2706c31a71ffc3031b4ec2f82f95c2838668c267a10bc25b793ec24a4dcb
  | 8, 13 => 0xe4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e2b31bb3e28d7487e2699555e2409462e1693461e145aa89e052c65fe04b7191dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdc73032bdb9cc1d4db22e5a3db1f1e4fdb1011a3daaf06cdda67937eda40aaa2da3e4308da3bba91d9d7a6ccd9ce1a0cd980a4dad92f797bd8bf007fd8a058a1d86244efd76b586dd7575791d744e4e4d70629ebd6d9413cd6cc961cd64c5e49d61f72c4d57b2f68d56e1b5dd54d50f2d513ef94d4faffb6d4289873d4029aa7d3261dd9d303e22ad2ef6187
  | 8, 14 => 0xf43ab31cf3f7ad9df3b5d1abf2d80fa1f2d2750bf2a17b2cf284aa95f27bd459f2721ab8f2355aabf2301733f1b3c92ff16dda4df1585dc2f1551f9cf110d2ecf0fd7c3cf0fa02bdf0ca0198f0c94cbff09436cef08bbb4af023cf4bef8f5aa1ef602a22ef56e089ef463ff4ef20aaeeee9ef714ee936416ee573222ee4e9137ee43f5cfee40ed3bed4cb68cece089b5ec49cb77ec02065ceb9a0147eb6e52dfeb693e5beb387d72ea6b2033ea5ac554ea52f08fe9c11186e9b0e5b2e98519f3e955a311e92f5526e905cf20e815afe5e7b46f4be7a23e5ee7484ecae6c9add1e6b6c017e646e807e6351d4ae60659a2e5b9d19ce5b3348ae548998ee5439b84
  | 8, 15 => 0xff958801fea82cddfe2600bafe1aa226fe02d276fdae81a5fcfd74c7fc959272fc566e63fc53be82fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb10db2cfaea3f8cfa46cffdfa3b72c5f9f4cbb4f886cad6f8213c27f7e6f7f4f7705476f6b1a46cf65cc7a3f5fca222f5d284e5f589f083f52ca743f50052a3f4ea3e47f4d53b27f4d26aa8f4ae1d67f4a87c20
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35abfe9dd5aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000f0f0a0a0c0c08080f0f0a0a0c0c08080ffffffffc0c08080ffffffffc0c08080ff00ff00ff00ff00ff00ff00ff00ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaa888888888888aaaa888888888888ffffffffc0c0c0c0ffffffffc0c0c0c0f0f0f0f000000000f0f0f0f0000000000000ffff0000ffff0000ffff0000ffffffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0
  | 0, 2 => 0xffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000cccc0000ffff0000cccc0000
  | 0, 3 => 0xffffffff00000000ffffffffccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000cccc0000ffff0000cccc0000000000000000ffffffffffffffff55555555555555555555555555555555
  | 0, 4 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffff00000000aaaaaaaa00000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaf0f00000f0f00000f0f00000f0f00000
  | 0, 5 => 0xfff0fff0ccc0ccc0f0f0f0f0c0c0c0c0aaaaa0a0aaaa8080aaaaa0a0aaaa8080fff00000ffc00000fff00000ffc000005555ffff5555ffff5555ffff5555ffff00ff00ff00ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffaaaaaaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 0, 6 => 0xffffffffff00ff00ffffffff00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffff00ff00ffffffffff00ff00ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffff00ff000000000000000000
  | 0, 7 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0ffffffff00000000ff00ff0000000000fafa0000fafa0000fafa0000fafa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaa80808080aaaaaaaa80808080ffff0000ffff00000000ffff0000fffffafa0000eaea0000fafa0000eaea0000aa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 8 => 0xffff0000c0c00000ffff0000c0c0000055555555777777775555555577777777ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffaaaacccc8888ffffaaaacccc8888ffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0c0f0c0f0f0f0f0c0c0c0c0
  | 0, 9 => 0xf00ff00ff00ff00ff00ff00ff00ff00fffff0000eeee0000ffff0000eeee0000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffaaaaffffaaaaffff0000ffff0000ff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 10 => 0xffffffff00000000ffff000000000000f0f0f0f0c0c0c0c0f0f0c0c0c0c0c0c0cccc8888cccc8888cccc8888cccc88880000ffff3333ffff0000ffff3333ffffc0c08080c0c08080c0c08080c0c08080aaaaaaaa55555555aaaaaaaa55555555aaaaaaaaaaaaaaaaaaaaaaaa8888888800000000ffffffffffffffff00000000
  | 0, 11 => 0xffffffff00000000ffffffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffff00000000f0f0f0f000000000fafaaaaac8c88888fafaaaaac8c88888c0c0c0c0c0c0c0c0f0f0f0f0c0c0c0c0fff00000fff00000fff00000fff00000
  | 0, 12 => 0xfaf00000faf00000faf00000faf00000fff0fff0ffc0ffc0f0f0f0f0c0c0c0c0ffff0000ffff0000aaaa0000aaaa0000fafafafac8c8c8c8fafafafac8c8c8c8ffff0000ffff3333ffff0000ffff3333f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc3333cccc3333cccc3333cccc3333aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0
  | 0, 13 => 0xffffffffffff0000ffff0000ffff0000ffff0000fcfc0000ffff0000fcfc0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffffffffccccccccffffffffccccccccff00ff0000000000ff00ff0000000000fafa0000f0f00000fafa0000f0f00000
  | 0, 14 => 0xff00ff00ff00ff00ff00ff0000000000aaa0aaa0aa80aa80aaa0aaa0aa80aa800505ffff0505ffff0505ffff0505fffff0f0a0a0f0f0a0a0f0f00000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a055555555aaaaaaaa55555555aaaaaaaaff00ff00ff00ff00ff00ff00cc00cc005555aaaa5555aaaa5555aaaa5555aaaa
  | 0, 15 => 0xffffffffffaaffaa000000000000000033333333333333333333333333333333fafaaaaafafaaaaafafa0000fafa0000ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffff00ff00ff00ff00ff00ff00ffffff00ffffff00ffff0000ffff0000
  | 1, 0 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffccffcc0000000000000000cccccccc33333333cccccccc33333333aa88aa88aa88aa88aa88aa88aa88aa88ffffffffffffffffaaaa0000aaaa000099999999999999999999999999999999aa00aa00aa00aa00aa00aa00aa00aa00
  | 1, 1 => 0xffffffffaaaaaaaa0000000000000000aaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffffffffff00000000ffffffff000000000000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffaaaacccc8888ffff0000cccc000055555555444444445555555544444444ffff0000ffcc0000ffff0000ffcc0000
  | 1, 2 => 0x3f3f3f3f000000003f3f3f3ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffff0000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaa55555f5f55555f5f55555f5f55555f5ff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 1, 3 => 0xf0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffffc0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaaaaaa8888aaaaaaaaaaaa88880000ffff0000ffffffff0000ffff0000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffff0000f0f00000ffff0000f0f00000ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaa
  | 1, 4 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffccffccccccccccffccffcccccccccccccc0000cccc0000cccc0000cccc0000ffffcccc00000000ffffcccc00000000fffffffffffffffff0f0f0f0f0f0f0f03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffeeeeeeeeffffffffeeeeeeeeaaaa5555aaaa5555aaaa5555aaaa5555
  | 1, 5 => 0xdddddddddddddddddddddddddddddddd44444444444444444444444444444444f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa888800000000333333330000000033333333ffffffffffffffffccccccccccccccccffccffccffccffcc0000000000000000ff00ff00ffffffff00000000ffffffff
  | 1, 6 => 0xffffffffaaaaaaaaffffffff00000000ccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeecccccccceeeeeeeeccccccccccccffccccccffccccccffccccccffccffffffffccccccccccccccccccccccccffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaa
  | 1, 7 => 0xffffffff0000ff00ffffffff0000ff00f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f58888888888888888aaaaaaaaaaaaaaaa55505550555055505550555055505550ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888
  | 1, 8 => 0xfffffffff0f0f0f00000000000000000ffffccccccccccccffffccccccccccccffffffaaffffffaaaaaaaaaaaaaaaaaa00000000cccccccc00000000ccccccccfff0fff0fff0fff0fff0fff0fff0fff0ffaaffaaffaaffaa0000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 9 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaaff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaafcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaa88888888aaaaaaaa00000000fffffffff000f000fffffffff000f000eeeecccccccccccceeeecccccccccccc
  | 1, 10 => 0xccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000000000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ff00ff00ff00aa00aa00aa00aa
  | 1, 11 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f00000fffffffff0f00000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffff0505ffff0505ffff0505ffff0505ffffffffffff00000000000000000000ffffffff88888888ffffffff88888888f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 12 => 0xffffaaaaffffaaaafafaaaaafafaaaaaffff5555ffff55555555555555555555aa00aa00aaaaaaaaaa00aa00aaaaaaaaf000f000f000f000f000f000f000f000ffffffff00000000ffffff0000000000ffff0000ffff0000f0f00000f0f00000ffff0000fafa0000ffff0000fafa000000000000ffffffffffffffffffffffff
  | 1, 13 => 0xc0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55ffffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffccccccccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 14 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa000000000055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffffffff3333ffff3333ffff0000ffff000005050505050505050505050505050505fffffffffff0fff0f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0c0c0c0c0
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff0000033333030333330303333303033333030cccccccc00000000cccccccc00000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0cfcfcfcfcfcfcfcfcccccccccccccccc
  | 2, 0 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc01111111111111111111111111111111155555555505050505555555550505050cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffff0f0fffff0f0fffff0f0fffff0f005050505555555550505050555555555ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 2, 1 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffff33333333ffffffff33333333aaaaffffaaaaffff0000ffff0000ffffccccccccccccccccc0c0c0c0c0c0c0c0000000000000000000ff00ff00ff00ffffffffffffccffccffffffffcccccccc33333333333333333030303030303030aa00aaaaaa00aaaaaa00aaaaaa00aaaa
  | 2, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaacccccccccccccccc000000000000000000000000ffffffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555
  | 2, 3 => 0x5555000055555555555555555555f0f00000f0f00000ffff0000ffff0000ccccccccccccccccccccffffccccffff00550055005500555555555555555555f5f5f5f555555555f5f5f5f555555555ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccff00ff00ff00ff00fff0fff0fff0fff0
  | 2, 4 => 0xffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff555555555555555555555555555555550000000000000000ff000000ff00ff00ff000000ff00ff0000000000ffffffff00000000ffff00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cff55ff55ff00ff00ff55ff55ff00ff00
  | 2, 5 => 0xffffffffccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffc0c0c0c0c0c0c0c0c0c0c0c0aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaaaaaaaaaaaaaaffaaffaaffaaff30303030303030303030303030303030bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 2, 6 => 0xaa80aa80aa80aa80aa80aa80aa80aa80ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000cccc0000cccc0000ffff0000ffff000000000000000000005555555555555555ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcffffffcfcccccccccfffffcfccccccccc
  | 2, 7 => 0xcccccccccccccccccccc0000cccc0000ffffa0a0ffffa0a0ffffa0a0ffffa0a00000333300003333000033330000333300000000555555555555555555555555000000000000ffff0000ffff0000fffffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffc8c8c8c8ffffffffc8c8c8c8fff0fff0ccc0ccc0fff0fff0ccc0ccc0
  | 2, 8 => 0xccccffffccccccccccccffffccccccccffff8888ffff8888ffff8888ffff8888ffffeeeeccccccccffffeeeeccccccccff00ff00ff00ff00ff55ff55ff55ff550000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaa
  | 2, 9 => 0xffff0f0fffff0f0fffff0000ffff0000afafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000055557777555577775555777755557777fffff0f0ffffc0c0fffff0f0ffffc0c000000000ffff0000ffff0000ffff0000
  | 2, 10 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0000f000f000f000f0f0f0f0f0f0f0f0ffafafafafafafafafafafafafafafafaffffffff55555555ffffffff5555555555555555000000005555555500000000cfcfcccccfcfcccccfcfcccccfcfccccffffffffffffaaaaffff0000ffff0000ffffffffffffccccffffffffffffcccc
  | 2, 11 => 0xaaaaaaaaa0a0a0a0aaaaaaaa00000000aa88aa8888888888aa88aa8888888888ff55ff55ff55ff555555555555555555ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f0000000000000000000003333333333333333
  | 2, 12 => 0x55005500550055005500550055005500ffffffffffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffff0000ffff0000ffff0000ffff55775577557755775577557755775577ffffffffccccccccffffffffcccc0000fafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffaaffaaff00ff00ff00ff00ff00ff00
  | 2, 13 => 0xff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccffffffffa0a0a0a0ffffffffa0a0a0a0aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaa0000aaaaaaaaaaaa0000aaaaffffccccffffccccffffccccffffccccff55ff55ff55ff55ff55ff55ff55ff55
  | 2, 14 => 0xfff0fff0ff00ff00fff0fff0ff00ff00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaa0a0aaaaa0a0aaaa0000aaaa000000000000c0c0c0c000000000c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ff00ffffff00ffffff00ffffff00ffff
  | 2, 15 => 0xddddddddccccccccddddddddccccccccffffffff00000000ffffaaaa00000000ffffffffccccccccffccffcccccccccc00000f0f00000f0f00000f0f00000f0fffffffffff00ff00fff0fff0ff00ff00ffffffffccccccccffffffffc0c0c0c0ffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 0 => 0xffff0000f0f00000ffff0000f0f00033003333333333003300333333333300003333333333330000333333333333f555f555f555f555f555f555f555f555ffffff00ffffff000000000000000000ffffffffccc0ccc0ffffffffccc0ccc03333333333333333333300003333000088888888cccccccc88888888cccccccc
  | 3, 1 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f011111111333333331111111133333333ffffffff555555555555555555555555aaaa8080aaaa8080aaaa8080aaaa8080ffffffffccccc0c0ffffffffccccc0c0555555555f5f5f5f555555555f5f5f5f333322223333222233332222333322220000fff00000fff00000fff00000fff0
  | 3, 2 => 0xcecececececececececececececececeeecceecceecceecceecceecceecceeccffffffccccccccccffffffccccccccccf0f0f0f0fffffffff0f0f0f0ffffffffaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa800330033003300333333333333333333ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 3, 3 => 0xeeeeeeee00000000eeeeeeee00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000f0f00000f0f0f0f0f0f00000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffffffffccccccccfcfcfcfcccccccccaaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfcc0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 3, 4 => 0xffffffffcccc0000ffffffffcccc0000fefefefeccccccccfefefefeccccccccaaaaaaaaaaaaaaaafafafafafafafafa55555555555555555555ffff5555ffffff00ffffff00ff00ff00ffffff00ff00c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4eeeecccceeeecccceeeecccceeeeccccf5f55555f5f55555f5f55555f5f55555
  | 3, 5 => 0xaaaa8888aaaa8888aaaa0000aaaa0000fffffffffff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ffffff00ffff0000ffff0000ffffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa0000000000000f0f0f0f000000000f0f0f0ffff00000f0f00000fff00000f0f00000
  | 3, 6 => 0xffffffffcccccccceeeeeeeeccccccccaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0fafafafafafafafaf0f0f0f0f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 3, 7 => 0xfffffffffffffffff0f0f0f000000000faf0faf0faf0faf0faf0faf0faf0faf0cccccccccfcfcfcfcccccccccfcfcfcfffffffff00000000fffff0f00000000032323232323232323232323232323232ffffffffffffffffffffffffccccccccffffffffcccccccc0000000000000000000f000f00ff00ff000f000f00ff00ff
  | 3, 8 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000f0f0f00000f0f00000f0f00000f0f000000005555000055550000ffff0000ffffccccccccc0c0c0c0c0c0c0c0c0c0c0c0
  | 3, 9 => 0xff00ff00000000ffffffff555555555555555555555555ffffffffaa88aa88aa88aa88aa00aa00aa00aa0055445544554455445544554455445544ccccddddccccddddccccddddccccdddd5555000055550000ffff0000ffff0000000000ff000000ff000000ff000000ffffeeffeeccccccccffeeffeecccccccc
  | 3, 10 => 0xcccc8888cccc8888cccc0000cccc0000fffcfffcccccccccfffcfffcccccccccffffffffffccffccccccccccccccccccaaaaaaaaaaaaaaaaaa88aa88aa88aa88cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa00000000555555550000000055555555
  | 3, 11 => 0xffffffffccccccccffff0000cccc000055555555ffffffff55555555ffffffffeeeeeeeeccccccccccccccccccccccccffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffff000000ff000000ff0000ffff0000ffff
  | 3, 12 => 0xf000f000f000f000f000f000f000fffffffffcccc8888ffffffffcccc8888ff00ff00ff00ff00ff00ff00ffffffffeeee0000eeee0000eeee0000eeee0000fff0fff0ffc0ffc0fff0fff0ffc0ffc0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffff00000000fafafafa00000000fefe0000fefe0000fefe0000fefe0000
  | 3, 13 => 0x5055555050555550505555505055555aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccfffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffff00000000fff0fff000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa05550555055505550555055505550555ffffffffccccccccf0f0f0f0c0c0c0c0
  | 3, 14 => 0xff00ff00ff00ff00ff000000ff0000fafafafaeaeaeaeafafafafaeaeaeaeac0c0ccccc0c0ccccc0c0ccccc0c0ccccaabbaabbaabbaabbaabbaabbaabbaabbf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f55050505050505050505050505050505055555555555555555555555500000000fafafafa00000000fafafafa00000000
  | 3, 15 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaa00000000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffffffff00ff0000000000aaaaaaaaaaaaaaaaaa000000aa000000fffffffffcfcfcfcfffffffffcfcfcfc0000ffff0000ffffffffffffffffffffffffffffffffff00ffff0000ffff0000
  | 4, 0 => 0xccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f05555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 4, 1 => 0xfff0fff0fff0fff0000000000000000000000000000000000000ffff0000ffff000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ffffffffaaffffffaaffff0000ffff0000555f555f555f555f555f555f555f555fffffffffffffffffaa00aa00aa00aa00aa888888aa888888aa888888aa888888
  | 4, 2 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0ffffffafafafaf0f0f0f0fafafafaf0f0f0f0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0000000003333333333333333333333330000ffffffffffff0000ffffffffffff
  | 4, 3 => 0xaa00aa00ff00ff00aa00aa00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffff30303030ffffffff3030303033303330333033303330333033303330aaa0aaa0aaa0aaa0aa00aa00aa00aa00ffff0000ffff0000fafa0000fafa0000
  | 4, 4 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fff0fff000000000fff0fff000000000c0c0c0c0ccccccccc0c0c0c0cccccccc0000aaaa0000aaaaaaaaaaaaaaaaaaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00
  | 4, 5 => 0xffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffffaaaaffff0000ffff0000ffff000055555555555555555555000055550000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0ffffffff00000000cccccccc0000000033333333303030303333333330303030
  | 4, 6 => 0xaa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000f0f0f0f000000000f0f0f0f00000000ffccffcc00000000ffccffcc00000000ffffffff00000000ffffffffffffffff
  | 4, 7 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa00ff00ff0000000000ff00ff00000000aaaaaaaaaaaaaaaa8888888888888888ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 4, 8 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff00000033333333000000003333333300000000ffccffccff00ff00ffccffccff00ff00ffffffccffffffccffffffccffffffcc
  | 4, 9 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000
  | 4, 10 => 0xffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffaa0000ffaa0000ffaa0000ffaa0000
  | 4, 11 => 0xffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaffff0000ffff0000ff000000ff00000022222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00
  | 4, 12 => 0xffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000
  | 4, 13 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000ffffaaaa0000000000ff000000ff000000ff000000ff0000aaaaaaaa000000000000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff00
  | 4, 14 => 0xffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffff000000000000eeeeeeeeeeeeeeee0000000000000000
  | 4, 15 => 0xfafafafafafafafa0000000000000000ffffaaaaffff0000ffffaaaaffff0000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa
  | 5, 0 => 0xffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 5, 1 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00aaaa000000000000aaaa000000000000ffffffffffffffff8888888888888888
  | 5, 2 => 0xfffffffffffffffff000f000f000f00000cc00cc00cc00cc00cc00cc00cc00ccffaaff00ffaaff00ffaaff00ffaaff00aaaa0000aaaa0000000000000000000000f000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 5, 3 => 0xffaaffaa00000000ffaaffaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00eeeeeeeeeeeeeeeeccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffafffff0f0fffff0f000000000000000000f000f000f000f000f000f000f000f00ffffffffffffffffa0a0a0a0a0a0a0a0
  | 5, 4 => 0xffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff0033003300330033003300330033003300aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18030140100140400c02004005
  | 6, 0, 0 => 0x48030500708c006018030801e0880060181200c1408400600c200781307c006018030500702c006018030081e0740060181000c1c06c006018030500706800606406048030501860181200c1405c1660181000c070540060181200c1404c0060181203c1101c0060181000c0f038006034030300702c0060280900c0801c006
  | 6, 0, 1 => 0xd0120cc0f01c006018120c81401c0060181203c1e0c43060181200c2f01c0060181200c140b80060182d00c1401c006018030081e0b00060181200c14090006064060481401c2b60a81200c0f0a40060181000c2801c0060181200c270700060181200c14098006018030501c02c0060482503c1e01c0060181000c0f090006
  | 6, 0, 2 => 0x48030f81401c006040030500707c0060dc1203c1e0c400600c3d0783c07c0060341200c0c0ec00600c020780107c006048030501c07c0060180303c1e01c3a60181200c18054006018030e41401c0060400303c1c07c0060181203c1e0e00060dc1203c1e0d80060280900c1401c006048030500707c0060181200c1e0d4006
  | 6, 0, 3 => 0x181200c1412c0060184a00c1401c0060184903c1e1200060184700c0f0ec0060181000c0f118006018030501802c0060184500c2001c006048031101e01c0060181200c140ec0060181201c150ac00601803080430740060184200c0f0040060181200c141040060181000c0801c0060dc1200c4001c0060183f00c2001c006
  | 6, 0, 4 => 0xdc5803c1e01c0060181000c0f0700060485700c5601c00601803008550040060181401c2b02c0060180303c1c1500060180300853004006018120081e120006064060480301c1560480303c1e1480060181200c141440061401200c0f0780760181213c1e01c0060184e00c0f070006018121341401c4c60181200c14118006
  | 6, 0, 5 => 0x180303c6101c006018030801e1800060181000c1401c0060181200c0806000600c0f0780717c0060181200c140d80060344700c0c01c00601803050071500060185e00c140040060185d1701401c0060341200c5b01c006048030501807c0060181200c140700060181200c5a03c0060184e00c1401c0060640604803164076
  | 6, 0, 6 => 0x1a80600c2004c0060d0121a41401c0060180319c4301c006018031a01e0f000601812020070ac0060481401c2b07c0060180319c1e0f00060181200c6601c006018030081e1940060184700c1401c0060181200c140c40060181000c140700060181200c640f00060186300c1401c0060181000c6201c0060640600c1401c0b6
  | 6, 0, 7 => 0x181200c140600060640604803020076018030f4730780060480303c1e1c8006018121c41401c0060180303c1e1c00060346f00c0f01c0060641200c1401c1f601820078130ac006018030f41401c0060341200c0c0600060186e00c1401c006018031b41e01c0061b00303c1e01c0060181200c0f0786b60181200c14074006
  | 6, 0, 8 => 0x181200c0f01c7b601812050071200060181000c140600060181200c141e8006034121e40f01c0060640600c200781360187800c1401c006018121dc1401c0060181200c141d800603412030070ac0060185800c1401c0060dc1200c1401c00615c030804301c0060180301c1502c006018030783c1d4006018031d01e074006
  | 6, 0, 9 => 0x18030081e2080060480301c1507c00601802078010ac0060181200c0f2040060341200c0f084006018120501c0ac0060181203c1e2007f601803008011f80060640d04803030076018031f40f0780060181203c1e01c7c60181003c1c0ac0061a80600c3d0f00060184900c1401c00601812050070ac0061a80600c02004006
  | 6, 0, 10 => 0x181200c1421c0060181200c1e01c8b60188a00c0f01c0060181200c142240060188800c1401c006064060400303c1c60181000c0f21c0060181200c1401c85606406048030500760181200c1420c0060181200c1421800601810050070ac0060181000c0f01c8560480303c8401c0060181000c0f20c0060183d0783c0ac006
  | 6, 0, 11 => 0x18030f4960780060480303c1e01c9560189400c1401c936018122481420000600c1401c0b07c00606406040030500760181200c08038006018030801e2440060181000c9001c0060640600c3d0783c60181203c1e1208f6018030f40f1540060640600c020780160a81200c1423800606406048030501c62341200c1401c8c6
  | 6, 0, 12 => 0x18031d01e0040060181200c9e01c0060181000c0f2740060189c00c0f0780760181203c5512000601812050180ac0060181200c1426c0060189a00c1401c0060186f00c1401c00601803008430040060485700c1401c006018320804301c0060189903c1e01c0060181200c0f078986048030300725c006018030200702c006
  | 6, 0, 13 => 0x48030200707c006018121e41401c0060181200c1c0540060180303c1e280006018030780127c0060181200c14274006
  | 7, 0, 0 => 0x181200ca701c1b001c06048a600c0f0600070181200c6905007001c060484d0780706c4c70480f10c070ac1f001c060480f0787a0ac0071a80600c0706c0b001c19018030f40f0780771a8061240303c07001c060480303ca521c007018121e40f07807001c6a2901200c0f01c0070181200ca301ca2001c060480303c1e2740071a8060480305018001ca10181200c0f070007
  | 7, 0, 1 => 0x180303cb301c0b001c060480303c1e05c1670181200c0f07813001c060480f01c7e0ac0070181200c0f2c807001cb10480303c1e01c007048032c00f0781f001c060480303caf2b80070183f0480303c07001c06048030081e0600070181228c1e01c2b2b5c060480303c1e2b00070181200c0f12cab001c060480303caa01ca970480303c1e01ca8001c060480f01c481f8007
  | 7, 0, 2 => 0x180301c7e06c0b001cbb0181200c0f01c0070480303c1e2e81f001c061240303c071f80070d0121a40f10c07001c060c80f0801e01c0071a8060480f0702b001c1200c0f2e4b807c0072dc1200c0f0788e001c062500303c1e0749370181200ca32d807001c0600c0f1540702c0070181200c0f078b5001c2a0480303cb42380070184d03c1e01c0b131c062501200c1401c007
  | 7, 0, 3 => 0x6406048033001e01dc060780706c2b02c0072fc0303c1e01c0b001c061240f078070ac007284060480305007001c06048032f81e01c0070180303c0207801001c060480303c1e2f40070181200ca305007001c060480303c1e2f00070181200c0f10c1d001c060480303c1e0380070181200c0f0501c001c0600c0f07807068007064060480303c1e061c062500303c1e104007
  | 7, 0, 4 => 0x181200c0f32007001c060480305007000167064061600303c1e01dc060480328c1e01cc77018450480303c07001c063181200c0f01c0070181200c5c05007001c190dc1200c0f0780770181200c0f078c5001c6a0181200c0201c0071a8060400f01c2b001c00018030500702c0060480f01c2b07cc4001c06048c300c1401c0070181200c0f07817309c0600cc10780702c007
  | 7, 0, 5 => 0x480303c1e1041f001c8d0480303c1e0608c70181200c1401c80001c0d0181200c0f0600072341200c0f078070c1c06048ce03c1e2000070181200c0f078cd001c1200ccc03c0707c0070185e00c0f0781d001c0600ccb10c0702c0070181200c0f078ca001c0600c0f0780702c0070181200c0f15417001c060400303c1401c0073246a0480303c07001c060480303c072ac007
  | 7, 0, 6 => 0x18030f40f35407001c06048030781c06c0071a8060480303c07215c0600c0f078d402c0070181200c4301cd3001c191a8060480303c0771a8060480303c83001c6a0181200c0f218007064060487703c1e01dc060487703c1e21800706406048033484301dc1215c0303c1e074007018033441e01c0b001c060480303c1e0840070181203c1e01cd0001c0600ccf03c1e02c007
  | 7, 0, 7 => 0x34060480303007001c06178030780106c0070185d1701e01c1b001c190480303c4301c1f7064060480303c1e1e9c062500303c1e01cdb73681200c0f0788e001c190187800c0f0780770181200c1401c00231c8d048033001e01c8c7018030f40f10c07001c0604803364072ac007048033600f0781f001c6a01812050070ac007048030781806c1f001c0600c0f35c07358007
  | 7, 0, 8 => 0x181200c0f2187e001ce02341200c0f0780770181000c1e01c1b001c0303c1e0600b07c00737c030301e01c0b001c0600c0f0781c02c0073786a0480303c07001c06048033741e01c0070181000c0f01c1c001c060480303c1c2ac007018120081e01c2b001c6a0181200c0f2240070181200c1e0d81b001c063700303c1e01c0070184900c0f0788e001c6a0188800c0f01c007
  | 7, 0, 9 => 0x38c1200c0f07807001c06048033884301c0070285700c0f07807001c060480303c430600071a82a0480303c8e001c191a8060480303c1c7018e100c0f07807001c060480303cd50600071a88d0480303c07231c062500303c5501c007234121dc0f07807231c6a0181200c0f21c007064060480303c071f9c190181203c1e01c4870181200c0f20c7e001c062500303c1e060937
  | 7, 0, 10 => 0x181200c1401c1c001c063ac0f3a80702c0070181200ce901c1b001c060400303c072ac007018e800c2007807001c6a0480301c1b07c0070181200c0f07824001c190181203c1e01c2b70181200ce703c1e001c060480303c1e3980070181203c1e20c2b001c060480f078860ac007018c60400303c07001c0600c0f0783602c0070181200c0f078e5001c190181230ce4078077
  | 7, 0, 11 => 0x181200c2007813001c191a8060400303c0770641200c0f01c1f311c06048030783c3c80070181200cf107807001c06048033c01401c0070dc1200c0f10c07001c060480303c871f8007018030081e01c01001c19018030780706c0b70185e00c0f0782c001c190181200c0f3bc077064061240303c1e01dc06048033004301c007018033b81e01ced001c060480303c1e3b0007
  | 7, 0, 12 => 0x1a8062500303c0724dc6a018122480f2000070485700c0f07818001c060480303c1e3dc0070480303c5501c1f001c121340f0780707c4c71a80303c0702c1f001c0a0341200c0f01c0070181200c0f078f6001c0600c3d078070f00070a81200c0f2387e001c060480303c1e3d40073d006048033481e01dc8d0480303c071f88c70185800c0f10c07001c063cc0303c071f8007
  | 7, 0, 13 => 0x181200c0f01cfb001c060480328c43060007018121dc0f10c07001c8d0480f078070ac8c7034060480f01c2b001c0600c140780702c0070480301c7e06c1f001c0604803050072ac0071a80303cfa01c0b001c060480303cf90600070181203c1e21c2b001c06048030783106c0070181200c0f3e007001c0600c0f3a40702c0070185d0480305007001c06048030081e238007
  | 7, 0, 14 => 0x187800c0f10c07001c0604803050aa01c0070190300c2007813001c060480303c1e4080070646a0181200c1401dc060480303c183100070189a00c0f07818001c064040303c1e4000070181200c1e01cff001c061bc0303c1e0600073f8060480303c1e3f5c6a0181200c9001c007018fc00c0f07807001c2a0480f0788e0ac0070181203c1e1203c001c0618c0303c072ac007
  | 7, 0, 15 => 0x18120c8d107807001c062500303c071f8937018122480f2007e001c19018122980303c0770181200c0f07908001c0303c071f80b07c0070001200c1401c1f00180600c0f0783102c0070181200ca341c07001c060480303cb84180070181200c0f07905001c060480303c1e2081670181200c0f10c7a001c0600c0f4100702c0070181200c0f2d0b8001c120780706c2b07c007
  | 7, 1, 0 => 0x4380600c0f01c0b001c1200ccf03c1e07c0070181203c4301c48001c060480303d070d80070180303c1e01d0d001c190181200c020780770280900c0f07807001c0600c0f4300702c0070480332c4301c1f001c060480f0780742c4c70480303c1e01c1f001d0a0dc1200c0f01c007018031881e01c0b001c060480303c074240070181200c1401c00131c061bc033001e01c007
  | 7, 1, 1 => 0x181203c4301c2b001c06048030781d06c0070181000c0f01c0044dc1200c0f078074480070181203cd501c2b001c064445c03c1e01c0070180303c1e00510001c340181200c1401c0070d0121a41e01c1b001c060480303c182880070181200c0f0790f001c062500f078070ac93700006048030200700180f078070ac0b07c007048033441e01c1f001c6a0485700c0f01c007
  | 7, 1, 2 => 0xd06903c1e01c0b001c060480346c0f0780071a8060480303c9b001c0600c4301c1b02c0070181200c0f07817469d190181000c0f01c0070184900c0f10c07001c19018124600f0780771a8060480345c07001c060480303c1e4580071a8062680303c07001c060480303c1e454007064060480303c1e20dc6a0186f00c0f01c0070181200c0f07914001c190181200c0f078867
  | 7, 1, 3 => 0x18124800f07818001c6a0181203c180ac0070181200c0f0791f001c0600c0f0781d02c007064064780303c1e01dc2a0181200c1401c0070181200c0f2d818001c060480303d1d01c0070181200c1401c2b001c1200c0f0781c07c0070181200c0f0791c001c060480303c1e1800070485700c0f01c7e001c062680303c1e1e8007018103ac0303c07001c2a0480303c1e08c007
  | 7, 1, 4 => 0x464060480305007001c19034060480303c0772341200c0f07886231c1200c0f0783607c0070181203cf901c2b001c060480303c14060007018121e40f07818001c190181200c0f0788770189a00c0f01c7e001c061bc0303c071f80070485703c1e01c2b001c06048032d00706c0070181200c2010c18001c5e00c0f0780107c0071745c03c1e01c1f001c060480307807484007
  | 7, 1, 5 => 0x18121e4c007807001c0649c0303c1e01c0070181200c1e01d26001c062680f078070ac0070181200c0f07925491c1248c0f0780707c0070186f03c1e01c2b001c061240303c1e004007018030f41e01c1b001c123ac0f3a80707c0070400303c1e01c1f001c06048eb00c1401c0070181228c4301c2b001c1200c0f078074880070642a0480303c1e239c060480316c4301c007
  | 7, 1, 6 => 0x19300480303c07001c060480303c1e1040074bc1215c0303c07001d2e00c0f078074b40070189400c0f07807469c060480303d2c01c0070181200c0f0792b001c060480f0607e0ac0070181200c0f2c818001c0600c0f2d00702c0070181200c0f0792a001c0600c0f01d2902c0070000600c20078130018060480f01c2b3100070641200c1e01c1b07dc060480303d281f8007
  | 7, 1, 7 => 0x1a8060487903c07001c06048030781806c0070181200c0f2d87a001c06178030f40f0780070193400c0f07807001c6a0181200c0f2740070181200c0f07933059c19018122480f0788070181200c0f078071fdc1900c0f0780702c1f70193200c0f07807001c0604803300b201c007048030501e01c1f001c060480303d3101c007018120400303c1c001c1200c0f3a40707c007
  | 7, 1, 8 => 0x480303d0401c1f001c190181200c0f10c0770181200c0f10c83001c060480303c432180070181200c0f0793c001c060480f078482e0007019030480305007001c0600c0f078074ec0070181200d3a07818001c190181200c0f3540774e4060480303c07001c060493800c0f01c0070181200c0f07937001c060480f01ca20ac0074d80303c1e01d35001c06048033b84301c007
  | 7, 1, 9 => 0x18125100f07807001c1200c620780707c0070180303c1e0600b001c37048030780706c0070181200c0f060ab001c0600c0f0780750c0070194200c0f07807001c5700c0f078a501c0070181203c1e01d41001c063181200c0f0600070181200d4003c1e001c060480303d3f0740070193e00c0f07801001c1200c0f0783107c0070180303ca501d3d001c060480303c1e0ec007
  | 7, 1, 10 => 0x19490480305007001c06048030f41e0f00070000d04803030070018065200303c1e01c0070181203cb601c2b001c060487903c071f80070181200c0f51c07001c065180303c1e0040074381200c0f01c1f001c06160030780706c0071a8060480303c17059cde0240303c1e01c0070181200c0207801001c1200c0f4300707c007019450480303c07001c6a0181200c0f04c007
  | 7, 1, 11 => 0x181200c0f15480001c3700c0f0780702c007064060480303cf901dc06048033001e0840072341200c0f10c07231c0652c0303c1e01c0070181200c0f0794a001c6a0181200c0706c007018120400305007001c060482010c070ac007018121dc1e01c1b001c190485700c0f0780771a80600c0f01c1a001c060480303c4321c007018033001e01c0b001c191a8060480303c187
  | 7, 1, 12 => 0x18120c80f0781d001c060480303c131f80071a8060480301c15001c061e0030780706c0070181200c0f0784b001c061280303c1e01c0070194f00c1e01c1b001c190181200ca310c0770181200c1e5381b001c06048030500706000740c030801e01c1f001c6a0181200d3a01c0070181200c0f53407001c060480303c1e5300070a81200c0f10c8e001c060480f050070ac007
  | 7, 1, 13 => 0x1a80600c0f01c0b001c190181200c0f0607e70181200d5505007001c061dc0f0780702c0075501200c0f07953001c06048035480706c0070181200c0f07846001c190181200c0f01cc470195100c0f07807001c190189a00c0f078077064061bc0303c1e01dc1200c4301c1b07c0070181200c1e1e81b001c060480303c171f8167540060400303c07001c060480f07817120167
  | 7, 1, 14 => 0xc0f10c0702c1f001c0600c0f0787a02c0070181200c0f07851001c0600c2010c070040070181200d5a10c07001c06048035644301c00701812078071201b001c6a0181200c0f0840070181200c0f01d5844dc060480f078170ac1670181200d570783c001c060480f078130ac0070181203cb201c2b001c060480303ca701c0070181200c1e01d56001c1200c0f0781d07c007
  | 7, 1, 15 => 0x18125800f07807001c060480303c1e57c007064060480303c07289c060480303c1e5780070180328c1e01c0b2b5c6a0480303c0708c007540060480305007001c060480303c1e574007018125700f07880001c6a0181200c1c06c007064060480f078180adc062500303c4301c937018122480f10c80001c061240303c1e05c1670181200c0f56c07001c06048034e8071f8007
  | 7, 2, 0 => 0x181200c0f07965001c0604803030430600070180303c1e01d64001c06124030780706c0070480303cb401c1f001c0600c0f01c7e02c0070180f078071200b001c1200c0f01d2907c0070181200c0f07963001c000181200c1401c0060181200c0f4fc18001c8d1bc0303c1e01c8c7588060480303c07001c060480303d070600070181200d6107807001c060481e01c1b0ac007
  | 7, 2, 1 => 0x180f078070ac0b001c030f40f0780707c0070181203c070acab001c065a40303ca5060007018c33901e01c0b001c06048034101806c007018125a00f07967001c6a0181000c0706c0070480301c1b07cc4001c000181000c0f0700060185e0480f07848001c060480303c1e598007018c60480f01c2b001c6a0181200c0f0980071a80600c0f0700b001c060480303c211f8007
  | 7, 2, 2 => 0x180303c200781d001c6a5b01200c0f01c0071a8060480303c24001c191a8060480f01c2b70181200c0f01c97001c1215c0303c4301c0070181200c0f0796b001c060489200c1401c0070184e00c0f07807001c0600d550f41e0f00070180303c1e5a80b001c190181200c0f2d80770185e00c0f15401001c060480f078210ac0070185800c0f41c07001c9415c0303c1e01c937
  | 7, 2, 3 => 0x1a806048030a007001c1200c0f01c1f5c80070181200c0f0987e001c0604803374071f800706406048035c41e01dc000181200c14070006064060480303c1401dc060480303caa061137064060487903c1e01dc060483203c1e0600070197003c1e01d6f001c0303c0702c1f3100070480303d6e01c1f001c190181200c2010c0770480303d6d01c1f001c06048033641e01c007
  | 7, 2, 4 => 0x600c3d0783c0018125e40303c1e01c8c70181200c0f07978001c0600cb00f40f078007018122980301c1b001c0a0240303c1e060007018125dc0f07818001c1200c0f0781807c0070181200d7607807001c060480303c1e0700070189a00c0f10c07001c1200c0f078075d48c70480303c0707d74001c060480303c1e5cc0070000600c02078010018061bc0303c4301c007
  | 7, 2, 5 => 0x64bb0181200c0f01dc0600c20078075f00070181203c430602b001c060480303c1e0d8007048033001e01c1f001c060497b03c1e01c0071a8060480309c07001c000181000c1401c0060184900c0f07817001c6a018030500702c0070180303c1e01c54001c061780303c1e004007064060480303c1e04dc190181203c071f82b7064060480303cb201dd7a0181200c0f01c007
  | 7, 2, 6 => 0x480303c076001f001c190181200c0f078bd7018030081e01c0b001c060480303d7f01c0075f81200c0f07807001c190181200c1e01c1b71a8060483203c07001c06048030788306c0070181200c1e2181b001c6f15c0303c1e01c007018125f40303c07001c5800c0f0780707c0070181000c0f07807001c062980303c0702c007234121e40f07807231c063180303ca501c007
  | 7, 2, 7 => 0x18120304301c2b001c0600c0f078076200070180303c1e01d87001c6a018125dc0f01c0071a81200c0f01c1f001c060480303c076180070181200c0f01d85001c121dc0f0780707c0070181203d3f01c2b001c06048036100f0780070181203d0701c2b001c062500303c1e01d83706406048034e81e01dd820181200c0f01c0070181200c0f01d81001c060484d03c1e0c44c7
  | 7, 2, 8 => 0x62c060480303c07001c190180303c1e01c0b70180303c1e20c0b001c065a40f294070ac0071e00303c1e01c1f001c060480303c1e628007018124100706c2b001c0600c0f0788602c0071a806048035543c001c190181200c0f01cab7064063181200c0f01dc0a0181200c1401c0072341200c0f2c807231c060480303c076240070181200c1401c8e001c0a1a80900c0f01c007
  | 7, 2, 9 => 0x18121e40f10c07001c2a048030788e06c007018121340f078070c1c06048030081e05c0070181200c0f0798d001c8d048030780706c8c7034060480301c1b001c1200ca30780707cad70181000c0f0781c001c06048030788706c007018120c80f01c7e001c060480303c1e630007064060480303c1e085c06024030804301c0070186300c0f07807001c1200c0f0787a07c007
  | 7, 2, 10 => 0x180303c1e21c0b001c06048033300f0600070185e00c0f07865001c6a0480303c1c07c007644066400303c1e01dc6a0181200cb003c0070198f00c2007807001c060480f2a8070ad1375b01200c0f0788e001c8d0487903c1e01c0070280900c0f01c7e001c1200c0f01c7e07c0070184700c0f07807001c1203c1e01c4807c0070181200c0f01d8e001c060480303c1e0c4007
  | 7, 2, 11 => 0x181200c0f658b8001c066541200c0f01c0070181200c0f10c13001c1200d9410c0707c0070a80303c1e2380b001c190181200c0f0782670181200c140781c001c0a0240f078070ac0072340303c1e01c0b231c060480303c1e64c0070480f078070ac1f001c0d0180303c0702c0074381200c0f01cab001c6a0480303cfa0700070181200c0f01d92001c1230ce40780707c007
  | 7, 2, 12 => 0x189a00c0f2d807001c190181200c0f10c1870181200c0f0799a001cdf0480316c1e01c0070189400c1e01c1b24dc06048920788006c0070181200d9901c1b001c030780706c0b07c0070181203c1e43c2b001c4900c0f0780707c007018125541e0f02b001c0604803078076600071bc0900c0f07807001c060480303c4305c1672341200c0f07821231c060480365c0706c007
  | 7, 2, 13 => 0x181200c0f68818001c06048034e84301c0070186f1e40f07807001c06250030081e01c0070181200c0f684b8001c06048036800f0780070181000c1407807001c6a0480303d9f01c0071a81000c0f3e807001c060480303c1e678007048036741e01c1f001c6a048030f80f01c0070181203c1e4502b001c060480303c1e6700070181200d9b03c07001c6a0400303c0707c007
  | 7, 2, 14 => 0x181200da603c07001c060480f07880000c270181200cd10781d001c340483e03c1e01c00706406048030304301dc060480303cf904c0071a8060480303c41001c190181200da503c1e70181200c0f079a4001c0668c0f0780702c007064060480305007001c062480f0788002c0070181200c0f0781d001c06048b003c1e0ac007064060480303d3f01dc190181200c0f41c077
  | 7, 2, 15 => 0x1a806048033600f001c6a0181200c1806c0070186f00c0f2c807001c061b80303c1e01c007064065a40303ca501dc0600c3d03c1e000167048030301e01da9001c066a00303c1e01c00706406048034100706dc190181200c0f078f770181200c2007836001c0600c0f10c0702c00769c0900c0f07807001c060480f2e4b80ac0071a81200c1401c1f001c0600c0f3540702c007
  | 7, 3, 0 => 0x181200c0f079ab001c060484d03c1e0604c71a80600c0f0600b001c066a80303c1e01c0070189a00c1e01c1b001c19018120c80f0780770186f00c1e01c1b001c060480303c411f8007018032c00f07801001c060480303cb401c007048030081e01c1f001c1215c030780706c007048a600c0f01c1f001c370484d03c1e01c007018120240302007001c060480303c43084007
  | 7, 3, 1 => 0x181203c1e1042b001c060480303c430980070641200c0f0780707dc1200c0f0788307c0070480303c1e2181f001c060480303c1e01dae70180303cf901c0b001c06048cc03c070ac007048091e40f07807001c06048030607e06c0070196900c0f29487001c0600c3d03c1e01c00715c0303c1e01c0b001c06048036b41401c0070181200c0f15418001c0600c0f078076b0007
  | 7, 3, 2 => 0x181200db510c07001c061bc0303c1e0840070181200c0f07891001c1200c0f079b407c0070181203cea01db3001c060480303c1e6c8007018123600f0782b001c0600c0f01c0b310007018120781806c2b001c190181200d550783c70180328c4301c0b001c1200c0f079b16c00070181200c0f079af001c060480303ca50700070640a0240303c1e01dc19018125dc0f078077
  | 7, 3, 3 => 0x181200ccb10c18001c060480303c076ec0070181200c0f07818001c0604803050070040071a8060480303c46001dba0181200c0f01db970181203c1e01db8001c060480303db701c0070189400c0f4fc0724dc190181203c4301c2b70181200c0f2d01c001c0600c0f0607e02c0071a8060480303c4b001c060480303c1e6d80071a8061280303c07001c000181200c14060006
  | 7, 3, 4 => 0x181200c0f6f407001c190181200c0f2e4b871a8060480303c51001c060483300c0f01c0070181200cc007807001c060487903cb201c0070180303c072880b001c06048031900f01c00706406048032c00f079c0d0480303c0707c0070180f078180ac0b001c06048033441e0600071a8060484d03c07131c1200c0f0788707c0076f01200c0f07807001c061081200c0f01c007
  | 7, 3, 5 => 0x485700c0f4fc07001c060484d03c071f84c7018037101e01c0b001c06048790780706c007019c300c0f07807001c060400303c072e00070181200c4301dc2001c060480f534070ac007018940c80f0780724dc0600c0f07807704007234060480305007001c6a0181201c1b0ac0070181200cc070007001c061600303c1e01c0070181200dbf10c07001c06048036f81e0f0007
  | 7, 3, 6 => 0x185d1700f07818001c060480303c1e5380071a8060480334407001c6a0181200ccf03c0070185c03c1e01dc9001c06049c800c0f01c0070480303c1e01dc7719c9400c0f0780707c9370489203c1e2001f001c0600c0f2d80702c0071a8060480303c07001c060483203c4301c0070181203c1e12000059cdf048030301e0600070180303c1e7140b001c0600c6703c1e01c007
  | 7, 3, 7 => 0x187903c1e01c0b001c06048032c80706c0070181200c0f72c07001c0a0240303c4301c00706406048033300f01dc1200c0f10c0707c0070181200c0f0787a001c06124031d01e01c0070181200dbe10c07001c0600c2010c0702c0070181200c0f2e41c001c1200c0f3540707c0070194f00c0f07807001c060480f154070ac007019ca00c0f07807001c6a0180f01c2b02c007
  | 7, 3, 8 => 0x64064d00303c1e01dc060480303c1e738007018123ac0f3a818001c6a0181200cd901c007018121e40f07821001c0600c6803c1e01c0070181000c0f07818001c060480303d5201c0070181200c1e05c1b059c6a0184e00c0f01c007064060480303c1e105c060480303c1e7340070180303c1401c0b001c060480303c1e7300070181200c1e04c1b001c06048071f81b0ac007
  | 7, 3, 9 => 0x1a81200c0f0601f001c061600303c1e0d80070180303c1e05c0b059cdf1a81200c0c01c0071a8060480303c1c001c0600c0f0781302c0070180f01c7e0ac0b001c0600c0f2c80702c007000060481401c2b0018061240303c1e200007048570c80f07807001c190181200cd803c1e70181200c0f5fc18001c190181200c1e0601b70480303c1e239d0001c1200c0f0780773c007
  | 7, 3, 10 => 0x18c60480301c1b001c6a0185d1700f01c007018127580303c07001c190180303c1e0600b70181200d9410c07001c1200c0f3e40707c007018c60480303c0e001c06048030501e0600071a81200c0f3e818001c06048cb10c070ac0070181200c0f75407001c060480303c1e7500070181200c0f3a418001c060480303cb20840070181200c0f74c07001c0600c0f079d2744007
  | 7, 3, 11 => 0x181200c0f1548e001ddb018127680f078077018030780706c0b001c060480f078360004c71a8060480303c36001c060480301c1b2ac0070184900c0f07807001c1200ca310c0707c0070181200c0f0796a001c06049d903c1e01c007018123441e01c2b001c0600c0f078077600071a80600c0f01c54001c061240303dd701c00737c1200c0c0787a001c6a0185e00c0f004007
  | 7, 3, 12 => 0x18c600c0f01c0b001c2a0480303c1e7780070646a0181200c0706dc1200c0f0607e07c0070181200c0f0707e001c060480303ddd01c0070181200c0f41018001c06048030782106c0071a8060400303c07001c1200c0f01c1f310007018034e81e01c0b001ddc0480303c1e01c0070181200c142e407001c9a00c0f0780707c0070a80600c3d03c1e001c6f00c0f0780707c007
  | 7, 3, 13 => 0x181278c0305007001c060480900c1401c0070185e00c0f0047e001c061745c03c071f80070181200c0f079e2001c060480303c2901c0070180355c2007807001c060480303d0c0600070180303c0702cab001c1200de103c1e01c0070181200c6207818001c064bc1200c0f01c0070d0060480f07836001c0600de003c1e01c007034060480303c3b001c06049df00c0f01c007
  | 7, 3, 14 => 0x646a0180303c0702dc1200c0f01ca207c0071a8060480305007001c06048030081e2000070189400c0f0784124dc06048e40780779c0070181200c0f0d87e001c0600c0f0782102c0070480f078180ac1f001cdf0480c078070ac007438060480303c18001c06048a600c0f5780070181203c1e0702b001de60181200c0f01c007018127940f07807001c060480303de42e0007
  | 7, 3, 15 => 0x181200dec10c07001c6a0181000c0f070007064060480301c7e06dc127ac0303c1e01c0070181200c0f079ea001c060480303c431040070181230ce407836001c0d0480303c070008c71a80618c0303c07001c061780f078010ac0070189400c2010c07001c06048030782606c0070181200c0f079e9001c060480303de801c007064060480303c5501dc060400303c071f8007
  | 7, 4, 0 => 0x185e0480305007001c19018120780706c2b70180303c1e01c75001c060480303c1e7bc0070181200c0f10d37001c340486903c1e0600070181203c1e0c400131c6a0181200c0f0c40070181200c430601b001c060400f078070ac0070480303c1e7b81f001c0640c030801e0600070185e00c0f07882001c1200c0f7b40731000715c0303c2007807001c060480f078360ac007
  | 7, 4, 1 => 0x64060480332c4301dc190181200c0f0780770181200c0f07883001c340181203c1e0c40070181200c0f07886001c6a0181200c140700070181200c0f079f1001c6a0480f01c2b07c007018031702010c07001c190180303c071f80b70480303cb601c1f001c060480303c430ec007000190181200c1401d86a0181200c6201c0070a81200df003c1e001c0600c0f0782602c007
  | 7, 4, 2 => 0x181200c1405c07001c060480303c311f80070640603c1e01c2b02dc37048c303c1e01c00706406048033441e01dc06048037cc1e7c8007064060480333c0f079c6a0181200c076600070480303c1401c1f001c0604814078070ac0070487903c1e01c1f001c6a0480f3e8070ac0070180303c430600b001c060480303c1e01c857048030804301c1f001c06048030801e1e8007
  | 7, 4, 3 => 0x181200c0f07889001c060480f410070ac0070181200c0f2d018001c060480303caa01db970181203c1e01df7001c064780303c1e01c0070180303d3f01c0b001c062200303c1e01c0070181200c0f06129001c0600c0f41c0702c0070181200df605007001c060480303c1e6d00071a80640c0308007001c0600c0f7d40702c0070181200cf801c1b001c060480303c1e7d0007
  | 7, 4, 4 => 0x181200c0f07887001c060480303c1e7ec0077e8060480305007001c1200c0f0781707c1670185e00c0207801001c065a41000c0f01c0070480303c1e04c1f001c1203c071f82b07c0070480303cb201c1f001c0600c0c10c0702c0077e4062500303c1e01dc060480f078310ac0070d06a0486903c07001c067e00303c1e01c0071a8060400305007001c060484d00c1401c007
  | 7, 4, 5 => 0x438060480f01c2b001c34049fc03c1e01c0070641200c0f0781807dc1937c1200c0c0780770a81200c0f0788e001c190181200c0f0781c70181203d0c01c2b001c8d0480303c1e01c8c7018f300c0f07807001c2a0181203c1e120007034060480303c07001c0604862078070ac007018120c81e01c1b001c0600c3d03c1e060007018034100706c0b001c6a0181200c0f074007
  | 7, 4, 6 => 0x181200c0f07a00001c060480303c1e7fc0070181200c0f079fe059c340486903c071f8007048034e81e01c1f001c060400303c07001b97064061780303c1e005c190185d1700f0780770181200c1e01cd32b5c0a024030780706c00746406049ad03c07001c6a0186e00c0f01c007048030780706c1f001c060484d03c4301c4c7018127f40f07880001c060480303c1e088007
  | 7, 4, 7 => 0x6406048eb03cea01dc060480303d9701c007018123ac0f3a883001c0a3180900c0f01c0070181200c0f07a02001c190181000c0f0780770181200e0107807001cc60480303c0707c0070181200c0f0747e001c0600c0f0790802c007019030801e01c2b001c0604803050070009370180303caa01c0b44dc060c80f0780702c007064060480303c1e0d9c065a41200c1401c007
  | 7, 4, 8 => 0x18035541e0f00b001c060480f0781d0ac0071a80600c3d03c07001c0d0181200ca301c0070480303c1e0841f001c06049a303c1e01c0070480303cfa01cab001e070181200c0f818077048036501e01e05001c062500303c1e01c9370197703c1e01c0b001c0303c1e01c0b07c007810060480303c1e05dc1200c0f01c1f2ac0070181200c0f07a03001c060484301c1b0ac007
  | 7, 4, 9 => 0x6406048030501e01dc0603c4301c2b02c0070dc1200c0f07818001c191a81200c0f3e807701a0b00c0f07807001c061240303c1e074007064060480303ce901dc060480303c1e8280070181200c0f07a09059c060480303c550040070646a0480303c0707dc06048033001e0600070d00d0480303c07001c060480305007001b970189400cd10780724dc060480303c1e820007
  | 7, 4, 10 => 0x18121dc0f07818001c1200c0f0782607c007018030f40f01c7e001c190181200c0f4100770181200d3a84807001c060480f01d290ac0070189200c3d03c1e001c060480303c07844007018032c00f0780b001c0a00c0f078078400070181200ca30780783dc6a018121c40f01c0070180303c1e01e0e24dc0600c0f078078340070185800c0f07818001c121a40f07807830007
  | 7, 4, 11 => 0x181200c0f10c1c001c0600e1803c1e01c00706406048031881e01dc061e00303c1e0600070181200c0f07a17001c060480303e1601c0070181203c1e01e15001c0600c0f2e4b802c0070485700c0f07807001c0600c0f078078500070181200e130783c001c190480303c071f81f7064060480303c1e0c5c6a0181200c0f0600070181203cb401c2b001c0d0a81200c0f01c007
  | 7, 4, 12 => 0x186f00c0f07807001d0a0181200c0f01c00786c060480303c07001c190480f078070ac1f70181200c0f01e1a001c060483203d3f01c0070650e0181200c0f01dc0d0181200c1401c0070480303c1e3941f001c6a0181200cc001c0070181200ca310c07001c060f40f078070ac0070480303c430601f001c060480303c1e8640070485700cd107807001c190181200c0f430077
  | 7, 4, 13 => 0x181200c0f0607e001c060480f078480600070480303d3f01c1f001c060480f078808740070181200c0f10c36001c1200c0f41c0707c0070185803c1e01c00131c6a0185800c0f01c00737c060480305007001c061780303c430040070181200c1e1041b001c061745c03c4301c0071a8370480303c07001e1c0181203c1e2000070189a00c0f07807001c060480328c1e060ad7
  | 7, 4, 14 => 0x18033300f01c0b001c06048c33901e0600071a8060487703c07001c06048031881e21c0070181200c1e01e22001c060480303c1e4a00070340611c0303c07001c06048030500702c0070640640c030801e01dc1200c0c10c0707c0070181200c0f88407001c060400303c4301c007018128800f07807001c1203c1e01e1f07c0070181200c0f87807001c060480303c1e26c007
  | 7, 4, 15 => 0x1a8061e00303c07001c370480303c071f80070d0128940f07807001c06048030500707c0070480303e2401c1f001c000181200c070540060180303c1e1040b001c340185803c1e01c0070181203c1e0602b001c0604803300071f80075a40303ca501c1f001c190d0121a40f078077034060480308007001c060480303c1e88c007048034100706c1f001c190181200c4301c1b7
  | 7, 5, 0 => 0x1a8060480328c072b5c6a0181000c0f0600070480303c1807cc4001c063181200c0801c0070181200c0f01e28001cdf268030301e01c007018123001e01c2b001c1289c0f07807898007018033600f0780b001c0600cee10c0702c007018030781806c0b001c060480303c1e05c8f70185800c0f01c7e001c6a0181200c0f1e80070184900c0f07818001c190181200c0f0781d7
  | 7, 5, 1 => 0x1a8060480f01c48001c060480303c1e8ac0070181200c0f10d8c001c060480303c1e8a8007018121dc0f01c7e001c061600f078070ac0070184900d5503c1e001c1200c0f2a80707d1376e8060480305007001c0630c583901e01c0070483203c1e01c1f001c0600c200780704c0070181200c0f079ee001c060480303ca520c0070640600c0f10c0702dc6a0480303e2901c007
  | 7, 5, 2 => 0x184700c0f10c07001c190181200c0f2d00770181200c0f10c31001c061e00303c071f8007064060480303c074a5c125dc0f0780707c0070180303c1e01e348cdc06250032c00f0780070181200c4301e32001c6a04a3100c0f01c0078c22f0480303c1e01dc060480303c1e8b80070181200c0f079c5001c0900c0f078078b400701a2c00c0f07807001c06048037101e01c007
  | 7, 5, 3 => 0x60492003c1e01c007048035541e0f01f001c6a0181203c070ac0070181200e3507807001c0600c0f51c0702c0071a806048c339007001c060480303c7a1f8007
  | 8, 0, 0 => 0x18128e00303c1e01c0080181200c0f078074f40081a8060480303c1e0600080181200c0f7b41e01c0080180303c1e7480702c008000060480303c1401c007000060487903c1e01c0070181200cd803c1e01c0080181200c0f0780771c0080480303c1e3a80707c0080181200c0f078078dc0080181200c1e01c1806c00801a360480303c1e01c00800006048030804301c007018120240303c1e0600080181203c1e01c1b0ac008
  | 8, 0, 1 => 0x181200c0f078078e80080181200c3e03c1e01c0080185e0480303c1e060008000060480303c1e05c1670181200c0f6581e01c008000060480303c1e04c007000060480f01c7e0ac007000060480303cb201c0070180303c1e01c1802c0080181203c1e01cb80ac0080181200ca30784301c0081a8060480303cb901c0080181200c0f078078e40080181200d550780706c0080d01200c0f0780707c0080181200c0f078070008f8
  | 8, 0, 2 => 0x18128f40303c1e01c00800006048030780706c00701894048033441e01c0080480303c1e01c1f0011381a8060480900c0f01c0080180303c1e01c0b4d40080a81200c0f0780707c008019690480303ca501c0080181200c0f07a3c01c008018035540f0780702c008018940480303c1e01c008000190181200c0f0781870181200c0f078181f80080181200c0f8ec1e01c0080480303c1e01c2b07c0080181200c0f67c1e01c008
  | 8, 0, 3 => 0x1a3f0480303c4301c008000063181200c0f01c00737c06048030801e01c008048eb00c0f0780707c008284060480303c1e01c0080181200c0f078170600080180303c1e01c0b7440080181200ca303c1e01c008064060480303c4301c0080181200c0f078800001680181200c0f2e4071f80080181200c0f07a3e01c00800006048034e81e01c0070181200c0f6841e01c0080185e048035540f078008064060480303c1e01c018
  | 8, 0, 4 => 0x60480303c1e084007234060480303c1e2180080181200e1303c1e01c0080181200c0f07807000168064060480303c1e2940780181200c0f0788e2e000801812248030780706c008018120240303c071f8008018121340303c1e0600080000600c0f0780702c00701a400480303c1e01c0080181230c0303c1e01c008000060480303c072ac0070181203cb9078070ac00881c060480303c1e01c0080181200c0f07807838008
  | 8, 0, 5 => 0x181200c0f078078d00081a8060480f078070ac0080189200c0f0780702c0080180303c1e01c0b000ad80181200c0f07807000db8018120240f078070ac008064060480303c1e01c1b80181200c0f07807000a98000191a8060480303c0771a8060480303c071f80080181200c0f078076a40080480303c0c0780707c0081a8061781200c0f01c0080648d0181200c0f078078028120240303c1e01c0080181200c0f078074cc008
  | 8, 0, 6 => 0x181200c0f078180012480181200ccf03c1e01c0080181230c0328c1e01c008064060480303c1e01cb880181200c0f07818000938000060480303c1e0980070185e0480303c071f8008019690480303c1e060008018129040303c1e01c0081a8060480303c1701c0080181200c0f07807000c2840c1200c0f0780707c0080181200c0f078010f00080181200c0f078070008c8018033b80f0780702c0080181200c0f07807740008
  | 8, 0, 7 => 0x90c060480303c1e01c0080181200c0f078079080083d0060480303c1e01c008000190181203c1e01c2b70181203c1e01c7e0ac0080181200c0f2c81e01c0080181230c0303c1e0d8008000060480303c430600070181200c0f079b101c0087e86a0181200c0f01c0080185e0480f078070ac0080181200c0f078078c8008018121340f078070004c81a8060484d00c0f01c0080181200c0f0780779c008000190181200c0f01c7e7
  | 8, 0, 8 => 0x181200c0f07a4401c008064068bc1200c0f0780781a8065a41200c0f01c00800006048030304301c0070480303c1e01c1807c008018121340303c071f80080181200c0f0780707000802806048030780706c0080181200c1e01c8e06c008000060480303d3f01c007000060480303d0701c0070d0060484d03c1e01c0080181200c0f05c071f80080181203c1e05c07120008018122480303c1e05c0080181200c0f10c07004008
  | 8, 0, 9 => 0x180303c1e01c8e02c0080181200c0f91c1e01c0080197000c0f0780702c0080181200c0f078070d8008048035540f0780707c008018121340f078070ac008234060480303c4301c0080181200c0f9181e01c0080185e00c0f07807004008000065a40303ca501c00700006048034100706c007064060480303cb90780781a8060480303c070009380180900c0f078a501c00801a450480303c1e01c0080181203c1e05c070ac008
  | 8, 0, 10 => 0x60483203c1e01c007019690480303c071f8008064060480900c0f0780780185e0480303c1e238008018129300303c1e01c0081a8060480303c07001b9801a4b0480303c1e01c008644190181200c0f0780780181200c0f078072ac00801a4a0480303c1e01c0080185d0480303c1e01c0080480303c1e01c1f6c00080181200c0f9241e01c008920060480303c1e01c0080280600c0f0780702c008018c60480303c1e01c008
  | 8, 0, 11 => 0x19690480f078070ac0080000a0240303c1e01c007934060480303c1e01c008000060497703c1e01c0070001200c0f0780707c0070181230c030801e01c0080185e048030081e01c0080181200c0f2a81e01c00837c060480303c1e0600080646a0181200c0f0780780181200c0f01c7e0009380181200c0f078182b80088c0060480303c1e01c008000060480303caa01d1370181200df303c1e0600080181200ca303d0c01c008
  | 8, 0, 12 => 0x64060480303cd2078078000060480f10c070ac0070181200c0f07807944008064061781200c0f0780780181200c0f0781807c00837c06048030301e01c0080180332c0f0780702c0083f8190181200c0f078078018940480303c1e074008064060499000c0f07807800006048035541e0f00070181203c1e01c2b0009380181200c0f0781802c008018129400303c1e01c0080181200c0f0780793c0080181200c0f9381e01c008
  | 8, 0, 13 => 0x181200c0f0780700253837c6a0181200c0f01c00800006048032c00f0780070480303c1e01c1f4b4008018129480303c1e01c0080181200c0f0784306000806406048030780706c0080a8060480303c1e2000080181200c0f078075f00080489200c0f0780707c0080181200c0f078070c40080181200c0f0780734c0080d0060480303c1e01c0080181200c0f078fa0600080480303c1e01c1f000ad8064060480303c1e01c7e8
  | 8, 0, 14 => 0x28062500303c1e01c008018129600303c1e01c0080181295c0303c1e01c0080181200c0f078073f4008064060484d00c0f0780780181200c0f078070025680640600c0f0780702c0080a8060480303c1e01c0081a8060480303c0702c00837c060480303c1e1e80080181200c0f2e44301c008000060480303cb92e0007064060480303c1e05c07801a550480303c1e01c0080181200c0f078012e0008018129500303c1e01c008
  | 8, 0, 15 => 0x18125e40303c1e01c0080181200c6903c1e0600080181200c0f7901e01c008464060480303c1e01c0080181200c0f3881e01c0081a8060480303cfa01c00837c060480303c071f8008018120240303c4301c0080181200e5c03c1e01c0080181200c0f078075d40080181200c0f0780796c0080181200c0f07807494008968060480303c1e01c0080180303c1e01c3c02c0080181200c0f01c7e9640081a8060480303c0707c008
  | 8, 1, 0 => 0x64065a41200c0f078078000060480303c1e10400701a600480303c1e01c00897c060480303c1e01c0080181200c0f07a5e01c0080181263c0303c1e01c0080181200e5d03c1e01c00800006048033300f01c00737c060480f078070ac0080181200cc003c1e01c0086e86a0181200c0f01c0080181200c0f078070740080181200c0f01c7e02c0080181200c0f078070011a81a8060480303c4301c008018123ac0303c1e01c008
  | 8, 1, 1 => 0x181200c1e01c0106c0080181203c1e01c2b07c008018129840303c1e01c0080185e0480303c4301c00800006048033600f0780070181200c0f2bc1e01c00800006048030781806c0070181200c0f078170f00080281200c0f0780707c0080181203c1e01c2b02c0080480303c1e01c8e07c00876c060480303c1e01c008064060480303c1e01c938018940480303c1e0600080181200c0f01c7e07c0080181200c0f078078b4008
  | 8, 1, 2 => 0x181200c0f07818000168990060480303c1e01c0080181200c5c03c1e0600080181203c1e10c070ac0080000600c0f0781802c0070181230c0303c1e06000898c060480303c1e01c008019690480303c1e21c0080181200c0f078073c8008019030480303c1e01c0081a806048031a40f01c0080181203c1e3e8070ac0080180303c1e01c0b3b40080181200e6203c1e01c0080181200ca303c1e060008000190181200c0f10c077
  | 8, 1, 3 => 0x181200d5503c1e0001680181203c1e01c2b8dc0080006a0181200c0706c0070181200c0f079d201c008018121340303c4301c0080185e0480303c1e0040080185d0485c03c1e01c0080181200c0f0788006000823406048030780706c0080480332c0f0780707c0081a8062501200c0f01c0080d0060486903c1e01c0080180303cd70780702c0080181200dfc03c1e01c0080180303c1e01c0102c0080181200c0f10c1701c008
  | 8, 1, 4 => 0x18940480303c071f80080006a0180303c0702c0070181230c0f078070004c81a806048c300c0f01c0082340600c0f0780702c0080181200c0f078070600080180303c1e2940702c0082846a0181200c0f01c0080181200c0f078180008c81a8060480328c0f01c008018120400303c1e01c0080181200c0f078070003080181200c0f078070b0008018c31600303c1e01c0080181200e6503c1e01c0080181200c6903c071f8008
  | 8, 1, 5 => 0x181200c0f10c070009380641200c0f0780707c0080181200c0f078075600080181200c0f078074d40080181203c1e01c2b8e800801a660480303c1e01c0080181200d5503c1e01c008019690480303c4301c008000060480301c7e06c0071a8060480303c07000168064df0181200c0f0780780181200cc0078070008c80180303c1e01c1b02c0081a806048031700f01c008000060480303c5501c007000060484d03c1e01c4c7
  | 8, 1, 6 => 0x180303c1e01cb802c0080181200c0f07807744008540060480303c1e01c008380060480303c1e01c008000060481e01c1b0ac0070181200c0f0801e0600080d0060485c03c1e01c0080d006048c303c1e01c0080480303c1e01c3c07c008018129a00303c1e01c00899c060480303c1e01c0080181200ca303c071f8008064060480303c1e01c0b8018940480f078070ac0081a8060480303c072000080181200c0f078076c0008
  | 8, 1, 7 => 0x60480332c4301c007018127f40303c1e01c008000060480303c1e01c0071a8060480303c1401c0080181200c0f01c7e0001680d0060480f07807200008064060480303c1e3e80780181200c0f078077780080181228c0f078070ac0080181200c5c03c071f80081a8060480303c070008c80000600c0f01c7e02c0070181230c0303c071f80080181200c0f16c1e01c008000000181200c1401c006064060480303c1e01c1f8
  | 8, 1, 8 => 0x1a6c0480303c1e01c0080181200c0f078079ac0080181200c0f078070026a80185d0480303c1e0600080181203c1e01c2b0001680181200c0f078077240080181200cb90780706c0080181200c0f078071e80080480303c1e01c1f001c680000603c1e01c2b02c00700006048033441e01c0070181200c0f01c801f80080181230c0f078070ac008000060480333c0f078007064060480303c1e10c07801a690480303c1e01c008
  | 8, 1, 9 => 0x181200c0f078074b40080180303cb90780702c0080181200c0f2a81e060008018129bc0303c1e01c00801903048030801e01c0080181200c0f3901e0600080181200cee03c1e01c00801812024030780706c00801a6e0480303c1e01c008018122480303c1e01c0081a8060480303c2001c0080181200c0f078172e00080180303c1e01c0b5bc0080181200c0f01c7e0008c80181200c1e01c1b0026d80184900c0f07807000168
  | 8, 1, 10 => 0x2dc060480303c1e01c008018c60480900c0f01c0080181200c0f078180004c80181200df003c1e01c00806406048031a40f0780780001200c0f0781807c007034060480303c4301c0081a806048030780706c0080dc060480303c1e01c0080189400c0f078a501c008000df048030301e01c0070181200c0f07807002708000060480303c1e0700070181203c1e01c2b0008c81a8060480303c070700080181200c0f078076cc008
  | 8, 1, 11 => 0x181200c0f10c0702c0081a8060480303c072ac0080181200c0f07a7201c0081a8061741200c0f01c008000060480303c1e0d80070181200c0f078ea060008018129c40303c1e01c0080180900c0f0780702c008000061780303c1e0040070181200c0f01c7e908008000061745c03c1e01c00737c060480303c4301c008018128940303c1e01c008018125a00303c1e01c0080480303c1e01c0107c008018123ac0303ca501c008
  | 8, 1, 12 => 0x181200c0f078070018380181200c0f10c0707c0080181203c20078070ac008000190181200c1e01c1b7018129d00303c1e01c0080181200c0f07807002738019010480303c1e01c00800006048eb03cea01c0070185e048030780706c0080181200ca307807000ad80d0060480303c1e060008000060400303c1e01c007064062501200c0f0780780181200c0f0788e0001680181200c1e01c1b7080081a80600c0f0780702c008
  | 8, 1, 13 => 0x185d0480303c071f8008000060480303ce901c0070185e00c0f0780702c008870060480303c1e01c0081a8060480303c070004c80480303c1e01c1b07c0080006a0480303c0707c0070181200c0f07a2901c008064060480303c1e8180780181200c0f07807840008064060480328c0f0780782341200c0f0780707c0081a8060480303caa01c0089d4060480303c1e01c0080480303c1e2940707c0081a8060480303ce401c008
  | 8, 1, 14 => 0x18128c40303c1e01c008028060480303c1e01c00806406048031700f0780780181200c0f078078740080181200c3d03c1e01c0080181200c0f07807238008018125c00303c1e01c008000190180303c1e01c0b706406048c300c0f0780780180303c1e01c7e02c0080a8060480303c1e0600080181200c1e05c0706c00800006048030501e01c00781c190181200c0f0780780006a0480303cfa01c0070181200c0f078180ac008
  | 8, 1, 15 => 0x64060480303c1e01c808000060480303d0401c007368060480303c1e01c0080a806048035540f0780080d06a0181200c0f01c0080180303c20078070040080181200c0f2a8071f80080181200d5a03c1e01c0080185d0480f078070ac0080181200c0f5641e01c0080181200c0f0792506000801812134030780706c008064060480303c1e01c16837c062680303c1e01c0081a8060480303cea01c0080181200c0f07818001138
  | 8, 2, 0 => 0x184d00c0f0780702c008064060480303c1e01c8c80181200c0f01c1f3100080185e0480303c1e05c008000060480303d0c01c0070181203caa078070ac00800006048031881e01c0070181200c0f01c7e0004c80180303c1e01c0b3580080180303c1e05c0702c0080001200c0f01c7e07c007018a40480303c1e01c008018123ac0303c1e060008000060480303c1e0c40070480303c1e01cb807c00804a2700c0f0780707c008
  | 8, 2, 1 => 0x18121e40303c1e01c0080181200c0f2bc1e06000801a770480303c1e01c0080d0060480303c071f800801969048030780706c0081a82a0181200c0f01c0081a8060480303c070ac008550060480303c1e01c008018129d80303c1e01c0080181200c0f0301e0600080181200d5703c1e01c0080181200c0f0780720c0080001203c1e01c2b07c0070181200c0f078072180080010e0181200c0f01c0070181200c6903c4301c008
  | 8, 2, 2 => 0x340486903c1e01c0070480303cb90780707c008019030480303c1e060008000060480310c0706c007018121600303c1e01c0080d0060480f078070ac0083d0190181200c0f0780784646a0181200c0f01c00801a7a0480303c1e01c0080000640c030801e01c007018940480303c4301c00806406048037680f0780789e4060480303c1e01c0089e0060480303c1e01c0081a8060480303c070011380181200c1e01c1b000938
  | 8, 2, 3 => 0xa81200c0f078072380080a8060480303c071f800801a7e0480303c1e01c008000060480303c1e0740070181200ca303c4301c0080181200c0f01c7e0ac0080180303c1e01c0b0009380181200c0f078800f000801a7d0480303c1e01c0080181200c0f0780721c008018129f00303c1e01c0080196900c0f0780702c00837c060480303cb601c008064060480303c200780781a806048eb00c0f01c0080181200c0f9ec1e01c008
  | 8, 2, 4 => 0x181200c0f10c070001680a8060480f078070ac008018780480303c1e01c008018035543d03c1e01c0082501215c0303c1e01c0080181200c5c03c4301c0080181200c0f01c7e96c008324060480303c1e01c0080000600c0f10c0702c0070181230c0303c4301c008064060480303c1e01c0080181200c0f078078300080480900c0f0780707c0080181200c0f078074400080185e2500303c1e01c0081a8060480303c0c01c008
  | 8, 2, 5 => 0x8c0190181200c0f078078a00060480303c1e01c008018122480f07807200008018123ac0f078070ac0081a80640c1200c0f01c008000060480303cb401c007000060480303c074a40070181200c0f10c07200008064061741200c0f0780780181200c0f3a41e01c008018123ac0303c071f80080181203c1e01c2b00113801a3f0480303c1e01c0081a81200c0f0780707c0080181200c0f078070027f80181203c1e01c2b002568
  | 8, 2, 6 => 0x181200c0f07801000168064060480303c1e01c4c80181203c0c078070ac008378060480303c1e01c00837c06048030780706c008000190480303c1e01c1f701812a040303c1e01c0080480303c1e01c7e07c0080181200d5503c1e0600080181200c0f07807001c682341200c0f078070008c80000600c3d03c1e01c0071781200c0f0780707c008064060480303caa0780780181200c0f10c070008c8064060480303ce4078078
  | 8, 2, 7 => 0x181200c1e01c1b07c008064340181200c0f07807837c0600c0f0780702c0080480303c1e05c0707c0081a8060481000c0f01c0080180900c0f0801e01c0080181200c0f078070020f8018123380303c1e01c0080a8060480303c1e238008064060480303c1e3a80780480303c1e01c1f814008234060480303c1e01c8c80181200c1e01c1b02c008019030480303c071f8008018490480303c1e01c0080180303c1e01c0b002338
  | 8, 2, 8 => 0x180303c1e01c0b07c0080181200c0f078077f80080181200c0f07a8401c00800006048033001e01c0070181200c0f9104301c0081a806048035540f01c0080186f00c0f078070008c80181200c0f35c1e01c0080181200c0f0780700400801a830480303c1e01c0080189400c0f078070009380484d00c0f0780707c008019030480f078070ac008000060480303c1e06000701812a080303c1e01c0081a8060480303c07060008
  | 8, 2, 9 => 0x5406a0181200c0f01c0080185d0480303c4301c008064060480303c1e01d138064060480303c1e01cfd80193e0480303c1e01c0080181200c0f01c181f80080181200c0f91c4301c008018122480303c1e0600080180303c1e3e80702c008000061600303c1e01c007048036500f0780707c0080642a0181200c0f0780780181200c0f07818000ad8000370480303c1e01c007064060480303c1e01c2b80181200c0f07a8501c008
  | 8, 2, 10 => 0x18123ac0303c1e20c0080181200d5503c071f8008019460480303c1e01c0080181203c1e01c180ac0080006a0181200c0f01c00701812248035540f0780080181200c0f0780742c0080480303c1e01c1f000938000060487703c1e01c0070181200c0f07807a2000801a870480303c1e01c0085a41200c0f0780707c0080181200c0f07807002868234060480303c1e01c0080180303c1e10c0702c0084d80600c0f0780702c008
  | 8, 2, 11 => 0x181200c0f10c070004c8018125540f078070ac0080181200c0f078074180080001200c0f10c0707c007000060480303c1e1e80070181200c0f2d01e01c0080181200c0f07807a24008000061e00303c1e01c0070181200d3a03c1e01c0080181200c690780706c0080181200c0f078802e00080181200c0f2a84301c0080181200c0f07807824008018125a00303c1e0600080181200c0f2d00723800806406048eb00c0f078078
  | 8, 2, 12 => 0x4b81200c0f0780707c008000060480303c071f8007000060480f07807120007018031a40f0780702c00801a8b0480303c1e01c00801894048030780706c0081a8060489200c0f01c00801812a280303c1e01c0080181289c0303c1e01c0080480900c0f078070008c8019010480303c1e06000876c190181200c0f0780781a8060480303c07000ad80181215c0303c1e01c008000060480328c1e01cad7064060480303c0c078078
  | 8, 2, 13 => 0x28060480303c1e0600080181200c0f0788e0600080189400c0f0780702c00801a8c0480303c1e01c008000060480f078070ac007018121e40f078070008c80181200ca30780706c0080640640c1200c0f0780780181200c0f0780754c00800006048c33901e01c007018125dc0303c1e01c0080d08d0480303c1e01c0080006a0181200c0f0700070181200c0f078071940080181200c0f078074000080d0060480303c4301c008
  | 8, 2, 14 => 0x1a8d0480303c1e01c0080181203c1e01c2b000ad80181200c0f2c8070008c80180328c0f0780702c00801a2f0480303c1e01c0080181203c1e01c2b9ac0080a8060480303c4301c0080006a0181000c0f01c0070001200c0f01c1f3100070181200c1e01c1b0001680181200c0f10c070ac0080181200c5c0780706c0080000600c1e01c1b02c0070181230c030780706c008018122480303c071f8008000061240303c1e01c007
  | 8, 2, 15 => 0x644060480303c1e01c008064060480303c1e01c1880480303c1e01c0b07c0080180303c1e01c0b0001680181200c0f07841000938018123ac0303c4301c0080181200c0f078070026d8018031700f0780702c0080181200db503c1e01c008018c300c0f0780702c0080181200c0f0781701c1680181200c0f0780704c00837c1200c0f0780707c0080181200c1e01c8006c008018122480f078070ac0080181200c0f2e41e01c008
  | 8, 3, 0 => 0x6406048035540f0780781a8060480303c1e01c0080181200c0f01c7e002738a3c060480303c1e01c0080286a0181200c0f01c0080180303c1e01c8002c0081a8060480303c072380080480303c1e01c1f89800801a8e0480303c1e01c0080181200ccb03c1e0600080006a0181200c1401c007018120240303c1e01c008550060480303c1e0600080185e0480303c5501c008018940480303c1e01c9380181200c1e01c1b0008c8
  | 8, 3, 1 => 0x18126400303c1e01c0080181200c0f078210008c80181200c0f6fc1e01c0080181200c0f07807000c78018129840303c4301c0080480303c1e10c0707c0080180303c1e01c0b0008c800006048030081e01c0070181200c1e01c1b8c800801a910480303c1e01c0080180303c1e01e3402c0080181200c0f07807a400080480303c1e3e80707c0080185e0480303c1e20000800006048a600c0f01c0070a8060480303c1e004008
  | 8, 3, 2 => 0x480303c1e01dc707c008064060480303c1e060008000190181200c0f078077000060480303c1e20c007000060480303c1e218007019030480303c4301c0080185e0480303c1e01c008028060480303c071f80080181200c0f078077080080181200c0f01c8e1f80080181200c0f0782101c008018122480303c1e2380080181200c0f078170001683f8060480303c1e01c00801812a480303c1e01c008018940480303d3f01c008
  | 8, 3, 3 => 0x64060480303c1e01cad87e4060480303c1e01c0080181200c0f0781701c008048031a40f0780707c0080181230c0303d0701c008018122680303c1e01c0080186f0480303c1e01c0080181200dbe03c1e01c0080180303c200780702c008028060480f078070ac0080181200c0f0783c0600080181203c1e01c8e0ac0081a8060480303c1e0700080480303ded0780707c0080d0120240303c1e01c0081a8060480332c0f01c008
  | 8, 3, 4 => 0x7e8060480303c1e01c0080002a0480303c1e2380070181200c0f078187c80080181200c0f10c070600080008d0480303c1e01c8c70000d0181200c0f01c0071a8060400303c1e01c0080480303c1e01c1f310008018121340303c1e01c008019030480303cf901c008000060480303c1e21c007018940483203c1e01c008064060489200c0f0780780181200c0f0782601c0080185d048030780706c0080181200c0f0781859c008
  | 8, 3, 5 => 0x1812a540303c1e01c00869c060480303c1e01c0080181200d5503c4301c0080181200d9403c1e01c0081a8060480303c070f00080181200c1e01c1b93c0080181200c1e01c1b0004c80181200d5503cd501c0080181200c0f078070029480181232c0f078070ac0080001200c1e01c1b07c0070185d00c0f0780702c0080181203c1e01c2ba4c0080646a0181200c0f01c0080181200caa0780706c0082501200c0f0780707c008
  | 8, 3, 6 => 0x62500303c1e01c937000060489203c1e200007048031700f0780707c0080d006048030780706c008018122980303c1e01c0080000303c1e01c0b07c007048c300c0f0780707c0080181200c0f078070009380181200c0f0780708c008019690480303c1e01c0080181200c0fa5c1e01c0080180303caa0780702c0080180303ce40780702c0081a806048030501e01c0080480328c0f0780707c0080181203c1e01c2ba58008
  | 8, 3, 7 => 0x64060480303c1e01c8e80d00600c0f0780702c0080181200c1e01c1ba640080181200c0f07807001b98064060480f078070ac0080480303c1e01c8007c0081a806048036b40f01c0080180303c1e3a80702c008000060480303c4301c007000060480303cd501c0070181200c0f07807a600080480303c1e01c1f0001680181200c0f07801060008064060480303c071f80080180303c1e01c0b0004c80181200c0f07807001248
  | 8, 3, 8 => 0x1812a6c0303c1e01c0080006a0181200c0f060007018122480303c4301c0085b0060480303c1e01c008234060480303c1e0600080181200dec03c1e01c0080181200c0f078a50600080192e0480303c1e01c0080480303c1e01c1f0008c80a806048030780706c0080189400c0f0801e01c008018e80480303c1e01c0080181203c1e01c3c0ac0080181200c1e01c1b0ac0080181200c0f078070029a80640a0181200c0f078078
  | 8, 3, 9 => 0x181200c0f07807002338018031700f0801e01c0080180303c1e01c0b001138000060480328c4301c0070480303c1e6c40707c0080a80600c0f0780702c008018123ac030780706c0080180303c1e01c2b02c008000060480303cf901c0071a8060480303c07004008810060480303c1e01c0080001215c0303c1e01c0070181200d55078070f00080181200c0f0781806c00801812a700303c1e01c008018125700303c1e01c008
  | 8, 3, 10 => 0x181200cb003c1e01c008019030480303c1e04c0080181200c0f2a807001138000060480303c181f80070181200c0f078079640080181200df303c1e01c0080181200c0f078b8060008034060480303c1e01c0080181200c0fa741e01c0080480303c200780707c008064060480332c0f078078000060480303c07310007018124440303c1e01c008000062680303c1e01c007000061bc0303c1e01c0070185d2500303c1e01c008
  | 8, 3, 11 => 0xa84060480303c1e01c0080181200c0f0781854c0080181200c0f2e4072e0008a80060480303c1e01c0080181200c0f01c011f80081a88d0181200c0f01c008018122480303c1e0040080181200c0f0788e0f00080181200c0f078184000081a8060480303ca501c008234060487703c1e01c00837c060480303c1e01c008018121340303c1e0c400801812a7c0303c1e01c008018eb00c0f0780702c0080181200c0f07807a78008
  | 8, 3, 12 => 0x181200c0f07807208008028060240303c1e01c0080181200c0f0780707c0081741200c0f0780707c0080181203c1e01c010ac008000060480303c0728800701903048030780706c00801aa40480303c1e01c0080180303c0c0780702c0080a8060480303c1e05c0080181200c0f01c7ea8c0080181200c0f0780702c0080181200c0f07807a88008018123ac0303caa01c0081a8060480303c0706c008000060480f078180ac007
  | 8, 3, 13 => 0x181203c1e294070ac0086e8060480303c1e01c008a98060480303c1e01c00801969048031881e01c00837c060480328c1e01c0080480303caa0780707c0080190300c0f0780702c00801aa50480303c1e01c0080480303ce40780707c008064060480303c1e01c3c80181200c0f2e41e0600081a8060480303c072e00084d8060480303c1e01c008028060480303c4301c008234060480303c071f80080181200c0f10c07238008
  | 8, 3, 14 => 0x6a0181203c070ac0070480303c1e01c1f0004c8000060480303cb601c007234060480f078070ac0080181200c0f0784101c008
  | 9, 0, 0 => 0x181200c0f078070004c80001200c0f0780707c0070181200c0f2a81e01c0080181200c0f3901e01c0080185d0480303c1e01c0080181200c0f0801e01c0080181200c0f078070008c80181200c0f078072000080181200c0f078070001680181200c5c03c1e01c0080000600c0f0780702c0070181230c0303c1e01c0080181200ca303c1e01c00800006048030780706c007018940480303c1e01c0080181200c6903c1e01c008
  | 9, 0, 1 => 0x181200ccb03c1e01c008028060480303c1e01c0080181200c0f07807238008018122480303c1e01c0080181200c0f07807000ad8000060480303c1e01c0070181200d5503c1e01c0080181200c0f07807060008019030480303c1e01c0080181200c0f0301e01c008018123ac0303c1e01c0080181200c0f078070011380a8060480303c1e01c0080181200c0f078070ac0080d0060480303c1e01c0080181200c0f078ea01c008
  | 9, 0, 2 => 0x181200c0f078071f80080185e0480303c1e01c0081a8060480303c1e01c008018120240303c1e01c0080181200c0f2e41e01c008000060480f078070ac007000060480303c071f80070181200c0f078072e00080181200c0f0780706c0080006a0181200c0f01c007234060480303c1e01c0080181200c0f078a501c0080181200c0f07807004008000060480303c1e0600070181200c0f078070f0008064060480303c1e01c008
  | 9, 0, 3 => 0x181200c0f0784301c0080181200c0f078fa01c0080181200c0f0780707c0080181200c0f0780702c00837c060480303c1e01c008000060480303c4301c0070181200c0f07807000938019690480303c1e01c008018121340303c1e01c0080181200c0f0781701c008000190181200c0f078077
  | 10, 0, 0 => 0x60480303c1e01c007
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
  | 0, 0 => 0xe38c0e7300e73336ccae39b2cab000000001ffffffffff800000000000000000000cc033000000300c000000007fffffffffe00001806000000003f003fff000fffc0ffc7e000700000019806607e01e641b8e300000039c00000038e6c8001ffffffff8000000000000000000
  | 0, 1 => 0xfc00ff8000003fc0ff0fc03cfc381c000380073981860401c0161180003c000ffffffffffc00003c0e0000000000007f81fe0000000000000ffffc0003ffffff00000fffffff80001fffffffffffffff800000000000ffff0000000000000000001e00000007801e0000001e07
  | 0, 2 => 0xffffffffc0e73336ccae39b2cab71c6073980000000000000000003fffc3fffffff00fc03fffffc3f00001e00000007f81fe000001e07e38c0e0000e73300cc0e39b2c837fff80001fffe0000007ffff8003f03c3e0fe01ff0e03cc0f8f3cc007e000007fff800000007c06000
  | 0, 3 => 0xffffffffc0000000000ffffffff81f8783e1c7c1e1c78601f01f99f8e3039cc039c00000038e6c8000070000e001ce666d9940700584603ff007fffffc03f00f03fc303c0000783e00001ffffff80000799c00000000ffffffffffffffffffe38e7e319fe31999266a38c9a6a9
  | 0, 4 => 0xe000fe0000003fc0ff0e0030f83f1c607398073999b66571cd9655bfffffffffc00fffc000000fc00e070000e001ce666d995c73059560000000000e73336cca00000000700007000073998066070018641b8e3039cc039cccdb32b8e6cb2adf800000000000000001f8078000
  | 0, 5 => 0xf00000003fc0ff000000f03f1c600000073998066071cd9601800000000fc000000003fff0000038e7fffffe31ffffffe38c9bfffffffffffc0ffc000fff0003f003f1c607399fffffffffff1cd965580003c000039cfcdbf2800003c0ff801e00000007f81fe1f8079e07
  | 0, 6 => 0x3ffffffffff00000000700007000000199b66071cd8655b81cc3833fc63cc27317819c725c000000007fffffffffffff81ff80000f0003f003ffff0000000f03800000001f8000000007ffe000038e3039cc0000ccd80038e6032a0000000000000000000000000000
  | 0, 7 => 0x3f0f0003fffffc0ff003e03f03800000001f801fff800000000003fe300000039c0000003fe6f8001c0001c0000006601981c00619060000000000e73336cca00000c037fff800000001ffffff800007fff8e300000039c00000038e6c800038e7e3198031e66c66bc731b951
  | 0, 8 => 0x3fffc000000000000007e3fffc7ff8c666499afe3fe9ee40003c000fffff003c0000003c0e07fe00ff80007f81fe007f860780000f00000003c00f0000000f0381f800381ffff99b66501f01e11bfffc39cc039cccdb32b8e6cb2ac0001e00000007f81fe000001e07
  | 0, 9 => 0x3ff007fc0ffffc000ffc003fc071fe00001fffe00000071fd98003fffffffffc00fffc003fff03ff0000000000000000000000000000ff8f0ff3c0e73336ccaff9fecef7fff80001fffe00000001f018003fffc39ccffff0000003ffffc000000000000000666c001c7301950
  | 0, 10 => 0x3fffc000000000000000000780000001e0078000000781c0fc001c0e3e0c0c30200f80f08df81fffff80007fffffff83f9fff0000000000003000c0000000c030e39f8c66073999b6650e3269aa78e3039cc039cccdb3280e00b08dffffffffffffffffffe00000000
  | 0, 11 => 0xffff000000003fffffffffff0007fff87399ffff99b6657ffffe55bfffc0000fffffffc003fffffff0000000007e000000001fff800000000000000003fc0ff00000000001c000380073999b66501c0161180003c0000000ff03fc000003c0ff80000007e000000001ffff8000
  | 0, 12 => 0xfc00000000000000000ff9bc0000000780000001fe07f800000781ffffc0000039c00000038e6c80000701e0e001ce7fedff407005e47ffff0f83ffffc000000fffff0cc7e00780000001e007807e01e781c0fc03e0fe3e00f1c3cc0f80c331c0001c0000006601981c7361906
  | 0, 13 => 0xffff00003fffc000000fffff0007ff800001fffe0000007ff1f8003f00001ff000000fc03ff00f00f00001ffffffff800000000001fffe38c0e733f18ccc93351c64d35481f8783e1ffffffffff81f01f99c00000000fc00fffc00000000001f800000001ce0000001f8078000
  | 0, 14 => 0x3f003fff00000000000000000000000199b66071cc0655801cffffffc63ffffffc01907ffff8001c0000000000001f8078000e0000e0000003fc0cc0fc030fc371c607399f8c666499af1cd9655800000000fc00fffc0000f803cc038e61ce67e31e66d99438c9b956
  | 0, 15 => 0xe38c0e7300000000000000000007e0787c1e383e1e3879fe0fe0663fe3039cc039c0000003fe6f80000000000001ff8001ffe0007e00703f0f07c0707c3c70f3fc1fc0cc700007000073999b66570018641800000000fc00fffc003fff03ff1fffe00007fff8000001ffffe000
  | 1, 0 => 0xe38c007000e73030c08e39b2c2371c607398073999b6650000000000fc3c1f00000000000000000001f81e1f07f1f07871e19f83f81980380007000e03336c08e3982cab7fffffffe073800000071cd900007e0c07c31f83c3c70e47e13b19c000000000000666c001c7301950
  | 1, 1 => 0xe38c0e730000000000000000000000000000073999b665000000003ffffffffffffffffffc00000000000000000000000000000000000fc00ff803fffc03f00f03fc303c01f800381fffe00000001f01800001c3c030fc633324cd401804c4207e000007fff8000001fff86000
  | 1, 2 => 0xffff0fffc0000000000fffff0fc7000070000001fe07f87001864180000000000000000003ffffffffffffffffffff8000001ffffe000ffff0000000000000000000000071c607399ff39fffe657fff97ff871cfc7fffc6333fccfc71934df20001e00000007f81fe1f8001f87
  | 1, 3 => 0x3fff1ffffffccff33f03fc337c8000780000001fe07f800000781f8e3001c0039cccdb32b8e6cb08c0001ffffffff8000001ffffe000e3800e7000e73336ccae3832ca37e0000001fffe0000007e01e00000003fffffc000003ffffff0000e38e7e31981ce666d995c7365956
  | 1, 4 => 0x3f0f07c3ffffc3ff0f03e03f3381f8783e1ffc1ffff8601f01f99c0fc00000e3e000000000f80c000000000007ffff871e1800000000ffffffffc0003fc0ff0fc03cfc3ffff87ffffffe1ff87ffffff87e38ff3f9fcfffffffffff8fecfeefc719e31981ce199266bc73646a9
  | 1, 5 => 0x1ff3f1fcfff8fcf9f3d1fe4ff77803878061c0c0604182003009887f003fe000000000000000000001c7181ce601ce6061811c7365846fc0f0f83c0000000000fc1fc0cc7ffffffffc7c1e1c78601f01f99c0fc3c1f00000000000000000001ffffffff80000000001ffffffff
  | 1, 6 => 0xe38c0e733ffffffffff00000000000078001c7c1e1c78600000781f8ffc39ff039cccdb32b8ffcf2fc07e1e0f871fe7e7df9c07c07e6703f0f07c38f83ffff0c03e03fff81f8783e1c7c1e1c78601f01f99c00000000ffffffffffc00003fffff181ce601ce666d995ff37d956
  | 1, 7 => 0x3ffffffffff00000ffc7e007fc660001fe4ffafe01e7ebc0e0001c0039cccdb32b8e6cb2ac3801e3007e00199266038c986a903f0f07c3ffffffffff03e03f33f1c607398073999b6657fff97ffb8ff3f9fce3fcfcfbf3b8fecfeee070000e001c0606181007005846
  | 1, 8 => 0xfc00ff80000000000000000000001f8783e1ffffe1c78601f01f99ffffc39cc039cccdb32b8e6cb2ac07e1e0f80000000000007c07e67fc00ff803f003fffff0ffffcffff1c6073980000000000000000003f003fe000000fffffc3f00f3ffff801ff0000007f81fe1f8079f87
  | 1, 9 => 0xe38c0e7300e73ff6ccaff9b2feb71c607399f801fff8007ffe07fe38e3039cc039cccdb32b8e6cb2ac07e1e0f871f07ff1ff807c07e67fff0fffc38f83ff8ffcffe3fff381c000380073999b66500000000000000000ffffffffffff0003f0007e1e0f871fe7871e1807c07e67
  | 1, 10 => 0x3f0fffff8f83ffffff03e03fff8000783e00001e1c78600000799c0e03c1c00380f0c3c200e00bc8fc7181ce601ce7fff995c7365ffe000000003fffc03f00f03fc303c0000000000001fe07f87e01e7e1ff003fe0000000000003f00f0001ffffffff81ce000199400064006
  | 1, 11 => 0xfc00ff803fffffffffffc03cfc3fe0000001fffffffffffe01e0003f03ffe0f0000ff03fc3f00f3f0ffffe0019ffff801200bffffe028ffff0000000000000000000000001c000381ffffffffff81c01611bf03ffe0f0000ff03fc3f07f3f3fc7181ce601ce7fedff5c7365956
  | 1, 12 => 0xffff0e7300e73336ccaff9becab7ffff8c67f8c666499a8e3269aa78e3039cc0000ccd80038e6cb2ac0000000000007f80001f8001f80000000003fffffff000000000007fff8000000000000007e01e0003fe300000ffff0000003fe6f8001fffffffffffffffffffffffffff
  | 1, 13 => 0xf00038f83c38f0c03e03f33fe007fffe0001fffffffe01e7ffc0003fe000000ff03fc000003f0e38e7e319ffff9993ffe38cfe6af03f0f07c3ff83ffff0cfffc3fff800000001c001e1c00001f0079800fc3c1f0e3e0f0e3c300f80fccff801ff007fffff81fe1f8079f87
  | 1, 14 => 0xe0000e0000e73336ccae39b2cab71c607398000199b00000000000071cfc030fc633020c1071934c43f801ff007ffffffffffffffffffffff0f83ffffc000000fffff000003980067f8c60048028032080a3f003fe000000ff03fc3f00f3f0fffffffff80007f81fe000001e07
  | 1, 15 => 0x3ff007fffffc00000003fc300071c607399ffffffffffffffffffc00000000039cccdb32b8e6cb2adfffe00007e000000001ffff8000fc0f0f800707c3c00f0fc1fc0c0000000001c7c1e1c7860000000000fc3c000e3e0f003c000f80fc0e07ffe0fff1f07871e1807c07e67
  | 2, 0 => 0xf00038003c38f0003e00f338e0180c0638060608188e02602207003c600fc633324cd470030d0207ffe0fffffff87fe1e07f87e7fffffff803fffffc0ff0ffffffc38e39f8c67f8c60048028e3269aa7ffffc633ffff3324cd7ffffcd5238e600007e31800000038c9a000
  | 2, 1 => 0xffff0e7300fff336ccae39bfcab7e0787c1ffffffffffffe0fe06638e33ffff0000ffffffc00003ffe07e1e0f800007801e0000001e070000000000ffc000fff0003f00381f8783e1ffffffffff81f01f99ff03c3e0f00000f003c3f00f030000001ce60000666d995c7301956
  | 2, 2 => 0xfc00ff8000003fc0ff000000f03f1c607000073999b66071cd9655871cfc633fc00332400071900d51c7181ce601ffe66dfffc736595603f0f07c00000000000000000007fffffffe0001ffffffffffffffff0000000fc00fffc003ffff3ff00001e3198000199266a000006a9
  | 2, 3 => 0xf18cff18ccc93351c64d354fe0000001fffe0000007ffff80000fc3c1f0e3e0ffffffc0f80fffe38e7e319fe31999266a38c9a6a91c73f18cff18ffc9ff51c64d354ffff8739800000000000000000000fc3c1f0ffffffffffffff0fffe000000007e007ffffe1ffff9fff
  | 2, 4 => 0xffff007fffffc000000fffff03c01ff803fffffe01f80781fe181e3fffffffffc633324cd471934d5238e7e3198000000000000000000000000003f000000000fffc0ffc7fffffffe00000000007ffff80000ffc01f0ffff00e00300ff0c0c0000000007e31fffe66bfff81ff8
  | 2, 5 => 0x3f0f07c3ffffc38f0c03e03f33ffffffffffffe0000007fffffffffffc000000000000003ffffc0000001e00000007801e0000001e07e38c007000e73336c08e39b2cab71c60739807ff99b7fff1cdfe55ff0003e0000000f003c3f00f0301ff1e1fe781ce666d995c7365956
  | 2, 6 => 0x3336c00e3980cab00007ffffffffffffff800007ffc000000000000ffffffc0000000007e000007fff8000001ffffe000000000003f18ccc93351c64d354fe0000001fffe0000007fffe00000fc3c1ffe3e0f0ffc3c0f80fcfe07e1e0f87ffffff1ff807c07e67
  | 2, 7 => 0x3f0f07c38f8000000003e030007fff87001ffff9806607ffffe41800003e0f00000f1c3cc0000033038e7e319fe31999266a38c9a6a90000ffffc0003ffffff00000ffffe007fc000001fe07f87e01e7e1c0e03c1c0ffffffffffc0e00bc8e0001e0007e007ffffe007c01e67
  | 2, 8 => 0x3f0f07c38f83ffffff03e03f33ffff80381ffff8186047ffffe1180fc3c1f0fffffcfbf380f80fcce000000007e31fffe66bfff9bff90000fff300003ff6ffa00000febffff80001fffe0000007e01e0003ffffffff03ff0003ffc000fc00fc7181ce601ce7fedff5c7365956
  | 2, 9 => 0xffff007fffffc000000fffff00071ff873fe073999b66571cd965580fc3c1f0e3fff0e3ffc0f80fccfc7181cff81ce667f99fc736597efff000003ff80000000fffff0000e39ffc7ff8c67e79fb8e3269ee7ffffc000ffffff03fc3fffffc0ffffe00007fff8000001ffffe000
  | 2, 10 => 0xff8cff8000e73fc0ff0ff9befc381ff803fffffe01f80781fe181e3fe33ffcc039cffdbfebfe6fbfae38e7e319ffffffffffe38c9a6a9000000003f18ccc93350000000001fff83e1ffffe1c78601fe1f99ffffc39ccffff0000003ffffc001ffffe0f87fffffffffffffffe67
  | 2, 11 => 0xe0000e0000e73336cca0000000001c000380070199b60401c01611871cfc633fc633324cd471934d53c0001c007e007fff981fffe1ffe03f3f07cfff8fc39f0d03e43f37fffffffffc7c1ffc7fe7ff1fff9fffffffff00000000003f00f0000000000000e0f878e1e7f83f8198
  | 2, 12 => 0x3f000cc90001c64035471c607398073999b66571cd9655b8e3039cc039ccc033038e6cb20c0001ffff80007fffffe00001ffffc7fff8fff1fccc93f71c67d35481f8783e1ffffffffff81f018003f003fe000000ff03fc3f00f3f0e000000007e007ffe001fff81ff8
  | 2, 13 => 0x3fff00000000ffc01f8783e1c001e1c00001f01f99c0fc3c1f0e3e000000000f80fccfc0001c007ffffffffffc0061906e38c0e7300e7000000000000000000007398073999b66500000655bffffc1f0fffff0e3c33fffffcce38e7e319fe31fffe66bfff9bff9
  | 2, 14 => 0x3f003fffff0fffc0ffc7e007fc000001fe07f87e01e7e1c0000000000000000003fffffffe07e1e0f80000000000007c07e67e38c0e0000e70000000e39b2000000078000000000000000000781c0003c0000000ff03fc3f00f3f0e0001fffffe007fffffffff81fff
  | 2, 15 => 0x3f0f07c3ff8fcf9f3d03e03f33800000001ffff99b6650000000000fc3c1f0ffe0ffffc300f80fcce000000ff8000007e01e00000078000000003f003fffff0fffc0ffc01f8783e1ffffffffff80000781fffffffffffff000000000000001c7181ce601ce7ffffffc7365fff
  | 3, 0 => 0xff8000003ffffff00000fc3fe0787c1e003e000079fe0fe0663f03c3e0f00000f1c3cff07f033038e7e319fe31ff9266bf8c9bfa9ffff00000000000000000000000000078001ffffffffff81f00799ff03c3e0f1c1f0000003f07f000007e1e0f801c0606181007c07e67
  | 3, 1 => 0xfc00ff803f003fc0ff0ffffcfc3fe0787c1e3806060818fe0fe066071cfc633fc633324cd471934d53c718000001ce6001801c736580603f0f0003ffffffffff03e03f038ffff8ffff8c666499a8ffe79be7f03c380c1c1f0c1830bf07f02200001ff0000007ffffe000001fff
  | 3, 2 => 0x3fcf07f38ff3c3ef0e03f83f3b81f8783e1c7c1f9f78671fc1fddc0fc3c1f0ffffffffc300f80fccfffffffff80007f81fe1ffffffffe3800e7000e03336cc8e39b2cab7e0787c1e383e1e3879fe0fe0663fffc0000ffffffffffffffffffe000000007fff8000001ffffe000
  | 3, 3 => 0x38ff3f3efce0000000071c607398073999b66571cd90003f003fe0000000000003f00f3f0fc7181ce601ce666c001c736595003f0f07c38f83ff8ffc03e03f33f1ff873fe07ff99b667f1cd9e5580fc3c1f0ffe0f0ffc300ff0fcfe07e000f87fff807e01e07c06060
  | 3, 4 => 0x3f000003ffffffffff03e0300001f8783e1c7f9fff7ff01f01f99f8e3039cc039cffdbfebfe6fbfae38e7e319fe31ffffffe38c9bfff000000003f003fffffffffc0ffc003878061c0c1e0478200300f89f8ff3c1f0e3fcf0e3c338fecfccff8e7e319fe31999266bf8cfa6a9
  | 3, 5 => 0xe38c007000e70000000e39b20007e007fc00000000000000000000000000000fc00fffc0000f803cc00001ffff80007fffffe00001fffe38c0e7000e73330cc8e39b2ca37fc600001ff380000007ffff00000ffc01ff000000000000ff0c0f1f80000007e000000001f8078000
  | 3, 6 => 0x3f0f07c38ff3f3efce03e03f33f00007000073999b66571cd8655bfe33ffcc0000ff03fc3f00f3f0ffffe1ce601ce666d995fffff956fc0f0f83c007c0000f30003c00071c607398000199b66071cd8655bffffffff039cccdb32bffffffffc7181ce600000000001c7365956
  | 3, 7 => 0xffffffffc0003fc0ff0000000007e007fc000001ffb7f87fcde7f5c0fffc1ffe3e0f0e3c300ff0fcfe000000007fffff81fe000000000fc0c0f83000703c60f2fc1bc0c87ffffffffffffffffff81f01f99c0fc3c1f00000000000000000001ffffffff81ff800001e0007e007
  | 3, 8 => 0xffffffffc0000000000ffffffffffffffffe00000000000000000038e3039cc039cfffffff8e6cb2adf801ff0000007fffffff8079f87ffff007fffffc00000ffffff00001ff80001fffe00000001fe180000003c6330000ffffffc00003ffe0001e00000007801e0000001e07
  | 3, 9 => 0xffffffffc0000000000ffffffff8e39f8c67f8c666499affffffffc0e0001c00000ccd80038e6032a000e1e0187e30199260838c826a903f0f1fcf8f83cf9f3d03e03f778e3980001fffe0000007ffff80000003ffff00000003ffc0000000e07e1e0f87ffe7ffff9c07c07e67
  | 3, 10 => 0x3f0007038f8000000003e0300001f8783e1ffc1fffffe01f01f99c0fc3c1f0e3e0f0e3c300f80fccfc7181ce601c0666d811c730595603f0f07c3ffffc3ff0f03fc3f3ff1c67fffe0739fffffff1cd97ffc000039cc0000ccdb328000032ac38e7e3198000000000038c9a6a9
  | 3, 11 => 0x3f0f07c3fffc00000003e030007fffffffff8c666499affffffffc0fc3c1f0e3e0f0e3c300f80fcce000000007ffff871e1800000000000000003ffffffffffffffffff800000001f801fff8007ffe07fe000000000fc00ffffffffff03ffe0001ffff80007fffffe00001fff
  | 3, 12 => 0x3ff007fc0ffc00000f0000300001f800381ffffffffff81f01e11800000000fc00fffc003ffffffffc7f8000071fe0000001c7f660000000f0003f003fffff0fffc0ffff1c607398073999b66570018641800000000039cffdbfe800000001fff8000071fe0000001fff7e000
  | 3, 13 => 0x73f18cff18ccc933500641354f1c607398073800000071cd9655bffffffffe3e0f0e3c33ffffffffffffff0000007f81fe1f8079f87000000003f003fffff00000000071c607398073999b66571cd9655871cfc633fc630024cd40193405207e1e0f800007f81fe000001e07
  | 3, 14 => 0xffffffffc0ffc0000000003f00071c67f3980739ffb7fd71cd97d5c0003c1f00000f0e3c3000003ccfff1e1fe781cfe66d9f7c737d956fc73ff8cff18ffc9ff5fc67dfd78e0078c0000006601980e0061a0471cfc633fc633324cd4000000000000000001ce7fedff400000000
  | 3, 15 => 0xe38c0e7300e73336ccae3980ca87fffffffe073999b6650000000000e0001c0ff80ffff023fff0bffdfffffffffe007ffe00000000000e38c0e7300000000000e39800007ff87ffe1fffffffffffff1fff9c0003ffffffffffffffffffffffffffe00007fff8000001ffffe000
  | 4, 0 => 0x3f0f07c3ffffffffffffffffff800000001c7c1e1c78601f01f99ff003fe0000000000003f00f3f0e38e7e319fffffffffffffffffffe38c0e7300e73336ccaffffffff8e39f8c01f8c66601980e3269a07f003fe000000ffffffff00f3ffffffe1ce601ce666d995c7365956
  | 4, 1 => 0xfc00ff8000000000000000000000000000000001ffffff800007ffc0fffffff03ffffffffc0000ffffffffffff800000000000007e007ffff0e733fffc000000fffff0000ffff8ffffffe66499f8e3279aa7ffffffff0000ccd80038e6032a0070000e001c06061811c7305846
  | 4, 2 => 0xe38c0e0000e73336ccae39b2c830000780000001e0078000000781fffffffff03ff0003ffc0000000007ffffff80007fffffe07f87ffffc00ff8000e73ff6ffafc03cfc38000780000001e0078000000781ff03c3e0f1c1f0f1c3cff07f0331ffffffff80007ffffffffffffff
  | 4, 3 => 0x3336000fffc0ffc01fff83ffc7ffe1c78781f01f99c71cfc63300630000cd400034003c7181ce67fffffffffffffe5ffefc000f803fffffffffffc03c0c07e0007c0038001e38787e0fe0663800038000000ccd80038e6032a1fffe000001ce0000001ff37c000
  | 4, 4 => 0xffffffffff003fff000ffffffff80000000000000000007ffe07fe000000000fc00fffffc00000000007e1e0f800007801e0007c07e6700000e7300e73336ccae39b2cab01ff80399fffe01b00501fe181400fc3c1f0e3e0f0e3c300f80fcce000000007e007ffe001fff81ff8
  | 4, 5 => 0x3ffffffffff0000000071c607f9e07399fbe7df1cd967780003ffff0000000000000003ffffffe00007fff8000001ffffe0001c73f18cff18c0000001c64d000700007000000199b66070018641800000000e3e0f0e3c3000000001f8001f000e0f878e1e7f8078180
  | 4, 6 => 0xe38c0e7300e70000cca000320037fff80001ffff99b0007ffffe543f003fe0f0000ff1ffcff00f3f3fffffffff80007fffffe00001fff0000ffffc000000000000000000000000001fffe01f80780000000000000000ffe0ffffc3000000000000000007ffffffffffffffffff
  | 4, 7 => 0xfffff0003ffffc00f00ffffff03fffffffffc7c1e1c786000000003ffc3fff0ffe0ffffff3fffffffffffe000071f0000000007c06000e38c0e7338ff3f3efcee39b2cab00000000007fe0007ff8000000038e3039cc0380c0c30200e00b08dc7181ce67fce666d995fffe5956
  | 4, 8 => 0xe38cfe7300e73f36fcae39b2fabfffff83e1c7c1e1c78601f01f99ffffc0000ffffff00003ffffff01ffffffff80007801e0000001e07000000003fffffffffffffc0000000000000383e1e387980000000000000000ffe0ffffc33fff03ff1ffffe0f87fffffffe19ffffffff
  | 4, 9 => 0x38c007300e7003600a0398202871fe07399c7f999b66571fd9e5580fc3c1f0ffffffffffc0000000007e1e0f87ff07871e19fff87e67ffff0e733fffffffccaffffffff7ffffffffffff99b6657ffffe55bffffffffe3fcfcfbf3b8fecfeeffffe00007fffffffffe00000000
  | 4, 10 => 0x3fffc000000fffc00007fffffffe0000000000000000003fffc0000fffffffc003ffffc001c7f9fcfe7ffe7ffff9dfffe7ffffffff07c00000000000000000007e007fc01f801fffff87e01e7e1f8e300000039cccd80038e6cb2a1c71800007fce0000001fffe4000
  | 4, 11 => 0x3ffffffffffe3980ca871fe7f3f8073999b66571cd9655bffffffff039cffdbfebfe6fbfaffffe00007e000000001fff80000e00c0e03000703060c2e01b00887e007fc01ffffffffffffffe7ffff03c00001c1f0000003f07f0001f801ff007e007ffe001fff81ff8
  | 4, 12 => 0xffff0e733fffffffffffffffcab71c607399ffff99b66571cd9655bfffffffffc000000003fff00001ffffffffffffffffffff8079f87ffffffffffffffffffffffc0ffc7ffe7fff9c7f9fff7ff7ffdfffdc0003c000fc00ffffc03fff03fffffffe0f87fff8000001ffffe000
  | 4, 13 => 0xe38c0e733fe73fffccae39b2cab7ffffffe1ffffffc7fe7ffffff9c0ffc01ff0000000000000000000000000007fffe66d99400000000ffff000000ffc0000000003f0000000000000000000000000000003fffc0000ffffff03fc3ffffc001fffe00007e007ffe001fff81ff8
  | 4, 14 => 0xfffffffffffffc38f0cffffff3381f8783e1f801fff8007ffe07fe3fe33ffccffffffffffffe6fbfafffffffffffce7fff995fffe5ffefc0f0f83c0000000000000000007ffffffffc7c000000001f018003fffc0000ffff000000000000001c7f9fcfe0000000000000000000
  | 4, 15 => 0xff8cfff300000000000000000007fff80001ffff99b6657ffff800000000000ffffff03fc000000001c71800007fff8000001c7364000e38c0e7338e73f3eccae3fb2fbb7ffffff99ffffffb7fd7ffffff5c00000000ffffffffffc0f803cc1fffffffffffffffffffc7365956
  | 5, 0 => 0xffff00003ffffc38f0cfffff0000000000000000000000000000003fe33ffcc039cccdb32b8e6cb2adfffffffff000787000007c01e60ffffff803fffffffff0ffffffff81f800001ffc1fff8007ffe1ffe3ffffffffffe0ffffc33fff0fffffffe00007fffffffffffffffff8
  | 5, 1 => 0xffffffffffffffffffffffff0007fffff3f9fffff9f7e77fffffddffffc0000fffff0e0003fffffcc1ffffffffffffff81fe1ffffff87000000003fffffff000fffc0ffc000000001ff39fffe657ffe07fe000000000039c000000000000001ffffffff81c0606181007005846
  | 5, 2 => 0xffffffffc0003fc0000fc000fc001f8783e007c000078600001801f8e300000ff9cfffc003fffcbff1c71800000000000000000000000fc00ff8000000000ff00003c003ffffffffff801fffff87fffe7ffc00000000fffffffc00000000001c7181ce600006601981c0061906
  | 5, 3 => 0x3fe73fffcca00000000000000000073999b66571cc065438ff3f9fce3e0f0e3c300f80fcce07e000007ff00000001fff86000ff8cfff33fe73fffffaffffefffffffffc00000000000000000000000000000fc0000fc0000ff000f1ffffffff80006601981c0061906
  | 5, 4 => 0x71c600001fffffffffff1cd90003fffffe00ffff0000003ffffc001fffffffffffffffe001fffffff800000000070003c7000fc1c00cc71c600000073999b66571cd90003f003fe00ffffffffffc00000001ffffff007ffffffffffffffff87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38c1e7309e73336ccae39b2cab492544a55ffffffffffa48540002d241684048a5dd03741b28ff40f6db5b6b57fffffffffedb57fa07492524a57f423fff000fffc0ffc7e482f080914bba06e87e51fec1f8e300000279c44491038e6c9005ffffffffc929555b55f24a815fc
  | 0, 1 => 0xfc90ff9012297fc0ff0fca3ffc3d1c4093804f3989962431c59611adb6bed6affffffffffdb6affc0f200112002452ff81fe0900500000000bfffc0002aadaaf00000afe7fffe4a55fffffffffffffffa80e49280000ffff5549541242a00016921e4202452fa81ea0d947fe07
  | 0, 2 => 0xffffffffedf7bbbfeeff3df2eff71c60f39804211124454108045512dbc13bfb75a00fc03e4d7003f16921f6202452ff81fe0d947fe07e38c1e1009e73312cc0e39b2c837fffa0001fffeaa92a87ffffa80e44a8a49ae117f0e03cc9f8a3cc16ff480007fffaaa4aa0dfd7ea03
  | 0, 3 => 0x6db576b540000000000b6f57fff93f8793e1c7c1e1c78613f0bf99f8e3079cc279cccdb32b8e6cb2ad471034e413ce666d994c7165846036f006fedd6803f00f035c003c00005dbf40001556d57800005190000000006dad5549541b6afd40638e7c319ec31999266a38c9a6a9
  | 0, 4 => 0xf490ff1012297fc0ff0eca3ff83f5d69f7bb6f39ddfe6579ef977f892414840fd08fffc0012425c00fc7183ce613ce666d995c7365956924a894aadf7bbbfeef410a000071440f0804f3998966070c59641bcf3a7deeb7deeeffbbf8e6cb2adf92080002452aa80aa1f947ea03
  | 0, 5 => 0xb5b0fb3436297fedff06ee3ff33f1c60d0804f3998966071cd9601bf6d50000fdad5549543ffffd40638e7ffffec31dddb77e38c9b7fdb6dadb5a80bdc000fff0003f003f9e74fbddfffffffffff5cdd655a9a63e94867bcfcdbf2996adfc0ff921f6202452ff81fe1f947fe07
  | 0, 6 => 0xdb6fadeffffffffffffdb5e8afc70c20f1884b1999b66071cd9655b838c787390c6cc27317831cb25db6df5bdfffffffffffffffd1ff82490f2103f6a3ffff006da97f03a4929252bfa11fff8007ffe07fe38e3079cc2718ccda22b8e6032a9b6df5bdfc929555b55f24a815f8
  | 0, 7 => 0xb7fafb103fffffd2ff06febff03c92544a55feb5fffd57a48400003fe7100006fbd5549543feefd407c1003c2000426601981c1065906a2881a5209e73336cca618b2c037fffa000124a4000000492a00003de7100006fbd5549543beefd406aaad8a5312b5e66c66bc731b951
  | 0, 8 => 0xb6da40003fffd5525506dabf501ae3bf2c6fb0c666499ace3a69ee6db6bc840fffff54bd41b6affc0f224b124aa452ff81fe094ad00782490f21010283c00f0024a17f03dbfd2d391ffffbbb6ed37f5fe91ffffd79ccb7deccdb32bcf7cb2adf921ff202452ff81fe1f947ff87
  | 0, 9 => 0x4a4a24ca9294bfc000ffca00fc07bff20001fffeaa92a877fdfa80fffffffffff5afffeabffff03ff8924a494ac800555a00124a815f8eb8d1ef349e73336ccaf39f2cef7fffa0001fffeaa92a87ffffa80ffffd79ccffffdddb76bfffff6ae924a494ada84777e001e7b81df8
  | 0, 10 => 0x924a894abffffffffff490a80005a487d880914bfe07f83651ff81c9fc149c0e3e0d0c34209f85f48e900b7fff8000555b55f202815fc2490521010283400d0024a17d03c71cb46324f3999b6652ab729aa78e3079cc279cccdb32b8e6cb2acdb6aed6ab6d6aaa4aa1b6bd15fc
  | 0, 11 => 0x6db5c94a80002aadaafb6f57501ffffaf399ffffbbb6ed7ffffed5ffffd9295fffffffd543fffffff6924a00007e842aa4001fff80a00924a894ab6bdffedfff480280005bcc2d390df7bbbb6ed37d5fe91c9243c84048a5f503d41b28ffc0ffb6a80007ed6aaa4aa1ffffea03
  | 0, 12 => 0xfd9440001b6b5552550ffbbf501fedaffdabb14bff6ff87f7bffffffffd0000b7de4449103cf7c90056f31f6e437deffedff4df57fe47ffff44817fffd552550fffff5cdfe4879080914bea07a87e51ff81c9fc1360fe3e05a5568c9f85d737c3083c2012c66625981c7365906
  | 0, 13 => 0xffffc94abfffffffffffffff501fffd20001fffeaa92a87ff5fa80ff24101bf48a555b557ff28fd4f724946d6affffaaa4aa0921515fce38c1e73128c666499a8e30d9aadbfd7dbf5ffffffffffb7f5ff99c00000000fd08fffc00124200001fd30800037deaaa4aa1fb57ea03
  | 0, 14 => 0x492524a57f423fff000db5c0afc70c20f1884b1999b66071cd96558018effff9042aab6abc01102bf9f920bc202452ee81ba1f947fb07e8803e9012213fc0cc0fca32fc338e34b9cdb0c666499ad548d655924949295fd08fffc003fff03ff038e6bce66c31ccc933438c9b355
  | 0, 15 => 0xfbefbfffe494aaadaaf92540afe6c0786c1e383e1e3879ec0f40663fe7179cc6fbddddb76bfeeff6ae924a494ac852d55aaa124aff5fb27f0f27c2393696aa5c4a4a8a3271440f2904f3999b66570c59641b6dbeb7bfff5afffeabffff03ff1fffec94afffffffeaa1fffffffb
  | 1, 0 => 0xe38c127009e73132c48e39b2c2371c60f3984f3999b665618d04553ffffffff9252aab6abe49502bf8948b0992f1f07871e19222801986384167109e23336c08e3992cab7ffffffff6fbdddff77f9ef977f8ee0c4fc33b83c3c70e4ee16b19c820808421284666c001c7301950
  | 1, 1 => 0xf3ce9f7ba494aaadaaf821008aa4104042104f3999b665208500003fffffffffffffffffff6d7a2bf9249512954929555b55e00000000fc90ff9009422a92aa091080ac25bfd2d391ffffbbb6ed37f5fe91c51cb8432d8633324cd431834c43fffe80007fffaaa4aa1ffffea03
  | 1, 2 => 0x492504a540000000000925400fc78404f880914bfe07f87441d641a492a252a9252aab6abc9285d407fffffffffffffffffffffffffffffff4000249480000009254000075d69f7bbff39fffe657fff97ff871cf87bfd86333b4cfc71934df3f921ff202452ff81fe1f947ff87
  | 1, 3 => 0x36fa1efedd688bf22f035c027c5b6d7dad5b5efff6fffb651ff81f8e3069c8279cccdb32b8e6cb08c00017fffb6d6ffffffedb57ffffe3881e7209e73336ccae38b2ca37f6d20001fffeaa92a87ed5fa80d24966d6afd08554aabffff0140838e7c319dae73336ccae39e4caa
  | 1, 4 => 0x27faf27ebdfebc3ff0f27e97f3393f8793e1ffd1ffff8637f4bf99c9fc10000e3e050414009f85d407249500907ffffaf5eb892150000fffffffff6bdffedffffef7ffffedb786f7f7ebe1ff87fedaf407e3dffbfdfefffffffffffbfeffeefc719431993ce3336ccbc7364caa
  | 1, 5 => 0x3ff3f3fcfef8fcf9f3d3fe5ff7782387006180c0604182023029887f243fe400000aa02a8240002b09c7183ce613ce666d995c73659564805048140000000000901400cc7ffffffffe7e5f5efd7dbfabfffdbfd7dbf59240aab683249502bf8db6aed6ac800555a0016deaffff
  | 1, 6 => 0xf3ce9f7bbffffffffffcb1a88aa1368792c1c7c1e1c78612d0bf81f8eb479dd279cccdb32b8f7cb2fd4ff1f4fc73fe7e7df9ccfd6fe6727f0f6fd78f83ebdf0c27e17fffdbfd7dbf5e7e5f5efd793f0bf99e492a252affffffffffd242a0001ff38bce637deeeedbb5ff77fb57
  | 1, 7 => 0x924aadeffffffffffff490a8afc7e487fce6914bfe4ffafe51ffebc8e0049c0278cc4cb1218e2cb08c3863c308ec10999266038c9a6a927f0f27c3bfb7d7af5c6febff33f5d69f7ba4f3999b6657bff97ffb9ff3f9fce7fcfcfbf3b9fedfeee470024e011c0606181047025846
  | 1, 8 => 0xfedaffdaa494aaadaaf90000ac25bfd793e1ffffebd7ae37f5ff99ffffdfbddb7deeeff32bcf7cbbfc4b60e468000000000004dc2fe67fdb5ffb57f6b7fffff0fffffffff5d69f7bb2421556c45492a057f3f243fed548a5ffb7fc3f28ffffffdb5ffb56d7bffdbffff947ff87
  | 1, 9 => 0xeb8c3ef31be73ff6ccaffbb2feb75d69f7bbfe31fffc457ffe07ff1861058c4258c44491038e6cb2ad6fe1f6f875f2fff1ff8dfc7fe67fff0fffc3af97ff8ffcffe3fff3d1c40d3904f3999b665218504113692ab72affffffffffff6aa3f014ff1e4f873fe7a75e98cfd6fe67
  | 1, 10 => 0x27f0fffff8f83ebdfaf27e17fff8000593e000014145060000051909e43c9c063a0f0c3c209e85fc8fc7187dee93ce777f995c7365dfe000000000942001200001080000000000000914aaa02a83651fa80ff243fe4048a5ff03fc3f28fff0f6db5b6b5016b0001dde00064006
  | 1, 11 => 0xfedaffdabfffffffffffdabffc3ff6d64a55fffffffffffed5fa80ff27ffe4f58b7ff17fcff2dfff3ffffe8019ffffaab6aabffffea2bffffc94aa494aaadaaf9254000059e54dbd5ffffffffffb5c5d611bf257fe4548a5ff03fc3f2dfff3fe7193ee637deffedff5d7375956
  | 1, 12 => 0xffff5e733ffff776ddafffffdabfffff0c67b4e666499acf3a69aa5861058c42508ccd80038e64b2ac9000490024007f80001f9401f80924a894abffffffffff490a80007fffa0001b5eeaa02a87f7bfa80fff790000ffff5549543feefd406db6aed6ab6d6aaa4aa1ffffffff
  | 1, 13 => 0x2490f21018683c10f0025a17f03fe487fffe914bff6ffffe51ffffc0002fe400000aa02a8000002b0838e7c319ec739992eea38cfe6ab6ff5f6fd7ffa3ffff0cfffd7fff809010121c201e1c00013f007981bfd7dbf5f3e0faf7c32dfd5fffffdb5ff207fffffa5fe1fb57ff87
  | 1, 14 => 0xe0801e1009633312cc0e18b2c8371c60f3984e3199b445618c0455071cf8030d8633120c5071934c43f921ff2036d6ffa5fe1fb57ff87ffff4d83ffffd7d75f3fffff5cd80318006720840048028022000a3ffffffffdaf7ffb7ffffbdfffffffffffffed7bffdbffffdefffff
  | 1, 15 => 0x36f006fedd6803f00f035c003c71c60f398df7bbbb6ed77ddfed5c00000000258c4449101862c9005fffe80007fffaaa4aa1ffffea03d80f0d800707c3c20f0d81e80c0012040241c7c1e1c7860080000009fc3c840e3e0f043c009f85fc0e4fffe4fff9f9787be1e4feafe7f
  | 2, 0 => 0x25b0f23438683c38f0027e17f338c0180c0630060608188c0240220714b8622d8633324cd470834d024fffe4fffbfd787fe1e4ffafe7fffffff903fffffd2ff0ffffffc38639b046720840048028a3229aa7ffff8633ffff776ddd7ffffdd5638e680006c31888022038c9a201
  | 2, 1 => 0xf7de5e7309fff336ddae39bfcabed27c6e5fffffffffffec8f406638e32ffff0210aab6abe08402bf84fe1e4f861707851e184dc2fe6700000000002940005500003f001ffffffffffffffffffffffffffff603c360f18170f143cf605a033082083ce61284666d115c7301954
  | 2, 2 => 0xfc90ff9012297fc0ff0fca3ffc3f1c60f1884f3999b66071cd9655871cf8633d842332489471900d51e79d3ef713ffe66dfffc737595627f0f27c20902828a0c02400a3236dabb5aa00000000005b7abfffff6d59295fdadfffd543fffffff6000143198000111244a000004a8
  | 2, 3 => 0xa18cd2084cc93350c20d354fe4820000db5aaa92a87ed5fa80c9fc3c9f0e3e0f0e3c309f85fcce28a582112431888066a1841a2019c73e98cf639ffc9ff55c66d354ffffaf39924a5112445492a04553ffffffffffffffffffffffffffe924a494afed6fffeaa1fffffffb
  | 2, 4 => 0xffff40257fffd552550fffff53d80928012a4a1000900001ae001e3ffffffffda73bbb6efe79d36ffa38e7c319c821111244a208804a8492524a57f421552000fffc0ffc36dabb5aa00000000005b7abfffc0dbc01b0b75a00e80300d7000c0b2cf4b5bfeb5fffe66bfff91ff8
  | 2, 5 => 0xb7fafb7ebffffffffff6febff33ffffbb5abfffeaa92a87fffffffdb6d5000000000000002dbd5d4076db5f6b569797d5bf5e4942fe07e38c167109e73336c48e39b2cab71c60f3984f7b99b6ed71cdfe55f6000360008050f003c3600a0301f71e3fe79bcf676f9d7e73e59de
  | 2, 6 => 0x6184163109623336c00e3992cab49255ffffffffffffffa485457f00002252a0000aab6abc000000004fe0800077f6aaa4aa0dfd7ea0300000000120844401100c20d100ffffa0001fffeaa92a87ffffa80c9fc3c9ffe3e0f0f7c3c9f85fcff6ff5f6f87ffffff5ff8dfd7fe67
  | 2, 7 => 0x27f0f27c38f83c38f0c27e17f33ffffaf081ffffba96e87ffffec1c0000360f00000a1428c000003301862c108a410888022038c9a6a9000036b54000000000000000afe7edaffdabb14bff6ff87f7bffffedf6bedeaffffffffffdbeaffc8f6b61f6687ed6fffffe0dfd7fe67
  | 2, 8 => 0x27f0fb7eb8f83ebdfaf27e17f33ffffa9381ffffab96ac7ffffe91edfebe9f8fffffdfbf79bfaffcce924a494afe94fffe221fff9bff90000bff300002aa4aaa00000aea7fffa0001fffeaa92a87ffffa80c9241484000a50001540000fc00fe79d3ef77ffffffffffd7375956
  | 2, 9 => 0xffff406fffffd57f55ffffff53df1f78f3ff6fbd99fe67f1ef965fadfebedfae3f7f0e3ffc9f8ffccfc7183cff93ce667f99fc736597efff540003ffb5552550fffff5018e39f6c7fb0c67669db8e3269ee7ffffec40ffffff4bfc3fffffc0edb6a800036d6aaa4aa1ffffea03
  | 2, 10 => 0xff9cff901bef7fd2ff0ffbbffc38125002544eb4009007808400003fe73ffcc6fbdffdbfebfeefffaf3cf7d39dffffffffffebadda6a910428108b618ccc93350800800013fff93e1eff5e1d78613febf99fffff7deeffffffffffffffff6affffff6fd7fffffffffffffffe67
  | 2, 11 => 0xe2881e5209e73336ccac10a088211c0093804f1199b60431c49611975df96b7d863bbb4cd679d36ff3d34a7d6afec67fff981fffe5ffe27f3f27cfcf8bc39f0d27e57f37ffffffffff7efffeffffffbfffffffffffffdaf7ffb7ffffbdffffe00000000060682840a090150000
  | 2, 12 => 0x821208476000cc90001c6403547df7dffff6fbdddff77f9ef977fb8e3079cc279cccdb32b8e6cb2ad24957fffc929555b55e000015fc9c7be98ef61dccc93f71c66d354dbfd7dbf5ffffffffffb7f5ff99ffa63ff484ab5ff93febf28fff0f965a59ceff8c7fff115fff81ff8
  | 2, 13 => 0x24a540002aad00000000afc12d8391a1c201e1c00013f0bf99c9fc1c8d0e3e050414009f85fccfe5953eb57ffffffffffd3175906e38c1e7309e73336ccac31a08aa41040f3984f3999b665208504553ffffc9f0fffff5ebd73fffffccebaefcb5bfeb5fffe66bfff9bff9
  | 2, 14 => 0xd925ada57f6b7fffff0fffe8ffc7f6d7fc81b5effe07f87e51ffe1c00000000000000000009285d4064fe1e4f8412050514184dc2fe67e38c1e1009e73312cc0e39b2c8312483908000000000001250bf81c9243c84048a5f503d41b28ffc0e924b7ffffe847fff55ffff81ffc
  | 2, 15 => 0x37f2f37cbef8fcf9f3d2fe1ff33c92544a55ffffffffffa48540002dfebedfafffaffffebdbfa5fcce000000df8000005a01e00000078db6fadefffffffffffffffe8ffc5bfd7dbf5ffffffffffb7f5ff99ffffffffffffffffffff6d7a2bf9c7183ce613ce666d995c7365956
  | 3, 0 => 0xbfda80002aadaaf00000ac26c0786c1e002e000079c80b406612014360f00000a1428e40500330b8e7cb19ec31ff9266bf9c9bfa9ffff64a56494aaad00092540afc5bfd7dbf5ffffffffffb7f5ff99f603c360f1c1f0f1c3cf607a03304f60e4e811c060618104fc2fe67
  | 3, 1 => 0xfdb5ff903f6b7fd2ff0ffffffc3ac0382c0e3006060818cc0a4066279efa73bda73bbb6efc71934d53c718242013ce6225881c7365806b7fafb5abffffffffff6febff038ebbf0d6fb0c666499a8f3a69be7603c300c1c1f0d1834b607a022000017f6a8000555b540000015fc
  | 3, 2 => 0x27fcf27f39fe3c3ef0e27f97f3bb3fa7b3e9cfd1f9f78673fcbfddedfebc9f0ffffffffd71bfaffccffb6bff6aa452ff81fe1fdefffffe3841e7109e33336cc8e39b2cab480504814183e0a1079a40540003fffd0000ffff5549543ffffd4060000000036d6aaa4aa0db57ea03
  | 3, 3 => 0x8248884a39ff3f3efce410a000071c60f3984f3999b66571cd9655bf241da4048a55501543f28fff0fc7183ce613ce666d995c7365956b7fafb7ebefdfffdfff6fe3ff33f1e70f3dc4fbd99b667f1cd965589fd7c9f5f7e8f0ffc309ff5fcfe06d400dd5bad007e01e06900060
  | 3, 4 => 0xb7fac94abffffffffff6febf501dbfc7dbf1dffbfff7ff37f5ff99f8e3079cc6fbddddb76bbeeff6ae38e7c319ec31999266a38c9a6a94925adefff423fffaaffffc0ffc1278790e181c1e047821270bf89f9ff3c9f0e7fcf4ebd339fedfccff9e7c319ec73bb92eebf9cfeeab
  | 3, 5 => 0xe38c127009e73132c48e39b2c237ffffffff24a5556d57c92a057f004808090fd08fffc001bfa03cc0924b7fffc800555b55f24a815fce38c1e7009e73332cc8e39b2ca37fdea0001ff7aaa92a87ffffa80c0494009500000000000095000f1f92080007ed6aaa4aa1fb57ea03
  | 3, 6 => 0xb7fafb7ebdffbfbffef67eb7f33f1c60f3984f3999b66571cd9655bfe73ffcc4ab5ff93febfacfffafdf7abce613ce666d995effefb57900a09028005c0000f30002800071c60f3984f3999b66571cd9655bbef5fbdd279cccdb32bdffdfffec3082c620000000000145225956
  | 3, 7 => 0xfffffffff6bdffedfffda568afe7eca7fd88db5bffb7f87fddfff5c9fd7c9f5e3e0f0e3c309fd5fcff249512957fffffffffe92150000d80c0d83030743c60f2d81a80c87ffffffffffffffffffffffffffedfebedfa9252aab6abc090028c84db4a4b50129000001e0002e007
  | 3, 8 => 0xffffffffe494aaadaafb6f57fffb6dabb5aa0000000000492a057f38e327dee279ceeffbbf8e6cb2adf921ffb52452ffdbffff947ff87ffff404abfffd55255ffffff50181b7800016eb400900001ae000000002863300002224894000009504da1e4b061707851e184942fe07
  | 3, 9 => 0x249052100000000000024a175038e39f0c67b0c666499a9e72fbaad8e1059c42708ccda0238e6032a818e3c118ec30199260838c8a6a927f0f3fcf8f83cb9f2d27e17f778e39a0001fbdeaa92a83ef7fa80c00026d6a00000002abc000000094ff1f4fc7ffe7ffff9cdfd6fe67
  | 3, 10 => 0x27f0527038f83430d0827e17d23dbf87dbe1ffdbfffffe37f5ff99ffffffffff3f2faf7ebedfd5ffffc7183ce613cc666d915c732595627f0f27c39fa3c3af0c27e97f33f1c65fffe4f39ddff77f1cd977f8000079cc00008892228000022a81862c1088000000000028c8a6a9
  | 3, 11 => 0xb7fafb7ebffffffffff6febff33befbfbdefb0c666499adf7affffe9fe3e9f8e3f0f8f3e389f85fccf249512957fffffffffe92150000492524a57f6b7fff550fffffffd800000000da10aa900036d40280124949295fd08fffc003fff03ff0000136b50000000155e00000004
  | 3, 12 => 0x24a004a8094800000f000000005bfd6dbd5ffffffffffb7f5fe91d24949295fd08fffc003fff5fff7cff8800073fe2a24a81cff6ea03fdb5ffb57f6b7fffff0fffffffff1c60f3984f3999b66571cd9655a492a252affffffffffd242a0001fff8800077feaaa4aa1fff7ea03
  | 3, 13 => 0x63a18ce41088892250044025471c60b1884f3888922071cd96559bfd7dbf5e3e0f0e3c32dfd5ffffffffff206d7bff81fe1fdefff87924a894abffffffffff490a800079e70f3996fbd99b66571cd9655851cf043390630024cd4011340536ff5f6fd6d7bffdbffeddc7fe67
  | 3, 14 => 0xb6dadb5a80bdc000fff0003f003fbce7fb98df7bffb7fd77ddffd5c9243c9f040a0f0a3c309285fccfe71c3ee713cfe66d9f7c7375956fcf3ff9cf639ffc9ff5fce7ffd78e0870c0090426601980e1069a0471cf8633d8633324cd4611209512411128437deffedff492150000
  | 3, 15 => 0xe38c1e7309e73336ccae39a0caa7ffffffff6fbdddff77e9af057f1ae94dbd5ff88ffff023fff4bffdffffffffffad7fff55fb6b815fce38c1e7309c6333688ae3980caa7ffd7fff5fffffffffffff5fff9c0002ffff6dadffffffdb6afffffffffdbdfffffffffffffffffffb
  | 4, 0 => 0x27f0f27c3bfb7d7af5c6febff33800000000c340a0828012d0ba80db241da4000000000002d285ff0e38e7c319fef7bbb6eeafbdfeeabe38c1e7309e73336ccae7bb7dab8e39f0c01b0c66601980e3269a07f243fe4048a5ff03fc3f28fff0fffffbef75bef777fddfe7be5956
  | 4, 1 => 0xfdb5ffb564002aadaa092540afe0000000000000000000000000000092affff0252aab6abc00002bf84920a420000000000000002e007ffff7ef77fffffffddaffffffff8f3df0e77b4e666499f8e3269aa7ffffffffb75aeefeabfcf703bf8c70824e013c46265811c7325846
  | 4, 2 => 0xe38c1e5209e73336ccae39b2c8336dafb5aba141f56f805b7abfffedb6b6d6a02f70003ffc000a0008024b7fff8000555b55e04a815fcfe98ffd21bef7ff6ffafdabffc392d8791a18141e147801370bf99d201412050c0d0508143607a0330db6bffff8000555b55f6deaffff
  | 4, 3 => 0x492524a549423336000f7fc0ffc13fd793f5c7e5e1c78793f0bf99c514b042200630000cd400034003f7df7ffffffffffffffffff5ffeda4a8dcabffffffffffd90a80c06c0286c0a381a1e38786c0f40663861078c42508ccda2038e6032a9fffe80007fffaaa4aa1ffffea03
  | 4, 4 => 0x6db576b57f423fff000fffd7fffa4929252a00000000005b7a07fe240022400fdadfffffc1242a00004b61e46820507801e004dc2fe6700001e7309633336cca618b2cab01b7803196eb401b00501ae00142dfebc9f0f3f2f0e3c309f85fccfb6de494affad7ffe001fff81ff8
  | 4, 5 => 0x1b6b5552550490a800071c60ff9e4f399dbe75f1cd967780000dad50000000000000002bf9fffe90847fffeeedbb5ffffea031c73e18cf618ccc93351c64d354f0400f0804b1999b66070c59641a492a252af3f2faf7ebc04000001b0141b050e0f878e1e7b0150180
  | 4, 6 => 0xa2881a5200a50000cca000320037fffa2109ffffbbb2a87ffffed4ff243fe4f48a5ff17fcff28fff3fffffffffc929555b55f24a815fc0000bfffc0002aadaaf00000afe0125002556eb401f80780840000009020120ffe8ffffc3124200001249512957fffffffffedb57ea03
  | 4, 7 => 0xfffff2103ffffd52f50ffffff03fffffffffe7e5f5efd7c9aa057f3ffd7fff5ffedffffff3fffffffffffe800079f92820a016feaea03e3cc9e7b39ff3f3efcee39b2cab492544a5405ee0007ff8001400038e3079cc2390c8d322a8e44b2add75a3ce67fce6eed995fffe5b56
  | 4, 8 => 0xe79cfe7319ef3f36fcae7bb7fabfffff93e1e7e5e1c7865bfabf99ffffd9200ffffff49543ffffff07ffffffffe9797d5bf5f6deaffffdb6f894abfffffffffffffe8500480504814383e1e3879a405400012d9693b5ffe8ffffc33fff03ff1ffffedfaffffffffeb9ffffffff
  | 4, 9 => 0x30c006309c6003600a0318002873fe2f399cff9b9b6e573fdbed5edfebedfaffffffffffd2d2a28c8dfebe4f87ff47af5e19fffafe67ffff7ef77fffffffddafffffffffffffffffffffffffffffffffffffffffffff7fefefffbfdffdffffffff92957ffffffffffb6bd0000
  | 4, 10 => 0xdb6f00003fffd552550fffe85005b6d6dad404a4000557800000013fffd0000fffffffd543ffffd407dffbfdfefffe7ffff9dfffefffffffff27c2494a828a0c92540a327e487fc81fb5bfffff87ed5ffe1f8e301084279cccd91038e6cb2a5d75a00007fce2aa4881fffe4a02
  | 4, 11 => 0xd34e8d6bbffffffffffeb9a8ca873fe7f3f94fb9d9f76771ed975dbffffffffffffffffffffffffffffffe80007fad2aa4001fff80a00c00c0c03010703060c2c01a00887fffffffffffffffffffffffffff603c00001c1f0508143607a0001fb6bff6afe847fff541fff81ffc
  | 4, 12 => 0xffffdf7bbfffffffffffffffdabf9e70f399ffffbbb6ed75cdd655bffffffffff5afffeabffff03ff9fffffffffffffffffffffffffffffffffffffffffffffffffe8ffe7ffe7fff9dffbfff7ff7ffdfffddb6d7dad5fda8ffffc03fff5ffffffffe4f87ffffaf5eb9fffffe67
  | 4, 13 => 0xe38c1e733fe73fffccaeb9b2cab7ffffffe1ffffffd7fe7ffffff9c0dbc01bf925200b403c095000f1249410847fffeeedbb492150000b6da400000bdc0005500003f001c104042100421112445000000003ffff2400ffffff4bfc3ffffd407fffec94affad7ffe001fff81ff8
  | 4, 14 => 0xfffffffffffffffffffffffffffb7fafb7ebfe91fffd067ffe07ff3ff7bffeeffffffffffffeefffafffffffffffef7fffddffffe5ffed80f0d83c40482850a3901400cc7ffffffffe7e5f5efd7dbfabfffffffd0000ffff55495436d7a0001cff9fcfe4128545951d04a01574
  | 4, 15 => 0xff9cfff300842aa4aaa92100aea7fffa4211ffffbbb6ed7ffffa80e492a2400ffffff4bfc1242a0001e79c00007fffaaa4aa1d7374802e3ac3e7739e73f3eccae7fb2fbb7ffffff99ffffffb7fd7ffffff5e4daaa5baffffffffffdbfaa3cc1ffffffffffffffffffff7bf5dfe
  | 5, 0 => 0xffffc0483ffffd7af5cfffff501c9250000124a4000000000000003fe73ffcc279ceedbbabce6cbbadfffffffff9a97d7b55f6fe81ffcffffffb57fffffffff0ffffffffb7fab252bffd1fffa807ffebffeffffffffffffaffffebffff5ffffffffdbdfffffffffffffffffffb
  | 5, 1 => 0xfffffffffffffffffffffffffffffffff3f9fffffbf7ef7fffffddffffd8090fffff5e9543fffffcc7fffffffffffffffffffffffffffdb6f24a57fffffff550fffe8ffc65969673bff39fffe657fff07fe208200000279c444910104280001ffffffffd9e9757bd5f67aa5dfe
  | 5, 2 => 0xfffffffff694bfedaaffef40ffe1368692c005c00007860000b801faeb49295ff9cfffd103fffcbff5c71800000108000000104200000b490db1000294000ff00003f003fffffffffffffffffffffffffffe49280000fffffffd541242a0001c7183ce6014a6649995c5265956
  | 5, 3 => 0x820808423fe73fffcca490a00006186063184f3999b66571cd065439ff3f9fce3f0f8f3e3a9fc5feeedfea80007ff42aa4a01fffaea03ffbdfff77fef7fffffaffffffffffffffc8124a5540550492a0561004940095b50800fc0000d7000f1ffffffffc96b775bddfe5ae5dfe
  | 5, 4 => 0x79e744a55fffffffffff5cdd200bfffffe40ffffff4bfc3ffffff0ffffffffffffffffffffffffffff48050481470203c7000d81c00cc71c6042104f3999b66571cd9200bfb6bff6afffffffffff642a2b09ffffffb57ffffffffffffffff87
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 679 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 679 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 679 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 679 then wireAt i else 0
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
  | 5 => 2
  | 6 => 50
  | 7 => 378
  | 8 => 270
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe5967bbaa9f2a25
  | 6, 0 => 0xfea6980ffc85424afb8a5074f5448081f3afcb6fee6e1c02edcc34e3ecf4d4e2eb61ea16dcfbe8a7d245fe88d131a578ca549a3bc864a081c7275fd7c34b7719c12bf042bf2435efb8b37db8ad2fa742aa3df779a853ad5f9c2726529283f14e7abacebf6f6c7b246cc0946c6923f42462ef6bb36175703f5bcd175f59cf68d0586d5097523555fe4f8fffff4b7ccac04a7b262d4765e05845472b4142cc36833d6d9c853825c6173736c76f37133777330b39712eebc6c22e778e541f3774131e81b0c20e8f5069
  | 7, 0 => 0x254affd424e08d722465667b23f4142323d66c01237cdf752372d72e22ee679722e324e62095c4822086e9f0200ded931fc9a97a1e7de7211d3f06c81cbc460c1cb72b1e1c9b82401c8014c21bcad37019f69888199b8946195744361931313f18fa93691776e90c16d9da4615e7beba14ea121414b6dbab146ac20b13a9910b124f981e122445001164664f1090d4930faae4700eb4685e0e657e930dcbec5d0dac57240d69f8b30c51f0e90b6f7c7409c3526308d25643080ed28007682a9a06ea8bbd06702c4b05adbcb604311bd2035deb4a02f837d302f6ee5302dd72760285c8da01f65bcb01dfc60501c0a2e701b3d98b00e3454100c98b41009aa86a
  | 7, 1 => 0x5476faa353ba1c82508cb8124fbbe0534f81ceb84f29e0d14e04851c4c7b214e4c3be6884a1e2fb049d14abc48f656a547f53279466083eb46401453461ee80045d30e8d44f2518443c02be142d1484941d6f37d416478b33e87bd2c3e06d4c33d1524cf3cb5178d3c5a87423c1464d73c0ba7ee3acbca7e39a231d3399b3f9c37235dc336d57e9336523b4d35182b3f34fe19b3335a973e32f7a626328ee98532607e9c32574ada31d1f65630e2f8b8307b14fa30166e862f8b44352f3b37e52dc2dfc42d8fa4172d3c4e342c89e7172c43a7dc2ba14e5f2b2ee6b12a97ccdf29d8b8d129689b07287f38ec27b71d74278bc274276fbca3259602d1257f0c5b
  | 7, 2 => 0x83b5fb2483b3d109837e504a82bdd06b82af60f18269d182809ab383809a22397f1aac2e7f0181c57d87add67d6d98b07b873a9a7b6057077ae5581c7a7d515179fe75a079f6d08478273e62780e3b1376abe47e76547652753cd87c74c31e33746f70fc744b2fc671b92228709007b370833a4e6f61bd9c6df22b9e6dc9ac696d9e99316cf2dada6ba53ddb6b91a0936b78404b69cebe9e679e922067274c9366dbb40165a07173655ad61763e67dd563e0daa362feb19d614341505fd8f5d75ec9c80b5d81b6995cd78c065ca815a85c75eba05c09abb45b9340275aa9b1995a85d80d5a659f5159b2f5d3596ccb5f5908c12d57b394f057aac49c557e61a3
  | 7, 3 => 0xac013418ab8d39dcaacff15eaa7b3ef3aa24efd1a95aa311a890d603a84c7657a80442f3a7ac2d15a6b6a45ca6971700a5b7b460a4e4364da49e2640a48c7509a454e127a3b624f0a20951b7a0d8e4b1a0517a1aa00a0aa49ecddde99ecb03679dbfc3e49d8085719d3b690a9d2c109c9cb6c4159b99000f9b69b2ca9989058798b8596998b731ef9791c1349730e20896952d769582e9cd94c45f1a94a40e8993da54a19181ceca90ab79299066cae38fcb74758fb77d0c8eebe2598df3f5888deb1aab8c5bedf68b313f378ab5742a8ab1aaa889e1cbbf89da4aa78985c13e8959ec9e890870db87fa66178698f625857a9b80848e986f8418d0d183d55b4e
  | 7, 4 => 0xd7eff94dd7b78622d739dc77d6cee20ad65bff9ad633f60ad53a5323d353a125d349a2bdd3407cefd3162454d2e10365d2218c4dd02833bad008803ecf910f34cf1008b0cdf4cdc0cddc2cc9cdb5eb8acd955fcccd88a925cc478247cbedf5bbcabd3711ca9d12e7c952a32ec831047bc7bf2e41c7a5d554c5c05a0ac24e5a2fc11c134cbe642babbe1ecd1cbd816734bd57b953bb89183aba1b9cc9b8f1c043b8326cf4b805080eb801eb92b78e6097b777c4cfb745e89db73af671b6b87180b5a4d64fb5a40fa5b5582c3eb51290e2b398956eb38e477eb1575fe5b12b8a76b087ad96b07fffe4b01f7f16aff01394af42b277af30a67bae5f719fac876746
  | 7, 5 => 0xfffc5d93fe2600bafca4eae2fa4d8e88f9ff19d6f94511dbf905cab7f72cb833f71cb87af65cc7a3f5edb246f5aa601df55246cef47d578cf2812a70f273bf4af2426102ef20aaeeeefdf988ee9f484bee630395ee587d50ee4424d3ee232b98ed10be9eec296628eb693e5beb1bcae4eab87239ea04f79ae83190e8e53031e4e4cb9d88e4002b32e3cd5a8ae3ba8fd6e30a9fcfe2e25028e289d966e2409462e2134819e1d906c6e1693461e13cfe9ddf752a01df5e8ecfdf4694d9dedfcd84dd375138dc48edbadb57c61ada7d8061da706628d9c403e7d9540efed8c49050d8c02ba6d81cba07
  | 8, 0 => 0x373921053674907335d682b2353ad8eb343d60ba31caa44b315793513152d1b930290db42eaf12402e5ad0f42d4e2c012b6edaf12af013f4294fefd22946da2728c93b4a2877513823c8f7f12337f35b22a83ace227957f71f233dd11dedaf2f1c429a3b1b5837d81b23c1681aea0a4d1a0a9047194af0fa1795e897166637bb165c071915d59321145fd9fd12859ef01203cd3d11f56dd811a74fbc1148f4dd1133706110fb98ac1082a12f0fccaf800f3fa5900ebc67fb0e0815b50dd52f760d82bce40c0d30c809de22d109d68ccf089092cb0833f08107db97c8074f616d05dedabf0542e9eb04d926380449746d03b7b65302aad2c502364b0c00e490f2
  | 8, 1 => 0x6fe334a96fdeeb236ce1db266c6fb5386be756ea6992b6f7696c7d4d686b79bd67fd978d67226952661c891c65a9e554657e3cb1653f837664fe0ced61ea5a3f615fcb715f42f66a5dfdfb1f5df503545df314645b642e405ab1743c5aa50f2358d9d41757071c3856f6dacc56be7b5a55ca6f1f52d9dbb35288adbf5169f3c24f8c4ec84d654bd94d625a1e4b68370a493fdda947e83f48475dbbe84732c7a14719203d46710d20455186bb4518904744fac76443007ac44127055140fbaa5140e84f8e3ff68f7c3f2081f13eeef4383e95daab3d5b38783d4653de3d421e443cecc7523c82caf53c1a0eb13b7a38d33a93fdb63a5d6d8d3958a0f3378e462f
  | 8, 2 => 0xb5f3d32ab359fd8cb2f317fab29d1a79b07cfb78ae13f666ad0ecbffac905a35ab8343f3aa179779a787170ba54897d8a4219285a390573ea1f93924a0d911b6a02f27be9f665d639ea809f79e6b37349ddc40279d88b8ae9c2db8489a6fb15599a889eb988a940b971576b395f6170295cf9faa95beaa3695a5e4029575775e93ed392e92e93b1e9222e7708ed83cbc8e2c693f8dbb17a38d70502087eccaff87d44ae6878bfb7785e9baae85618e7785096e7583f51b858245fc6c81a96b4a7e66cd0b7d7af2fe7c493b477b560a617a73dcc577e7dc9d775fe21d769239d875835276757c98e9757993917506df3b74b531aa74a06e0473f5bfea723112c2
  | 8, 3 => 0xf65a6128f4063ffcf4062968f3481209f11ca230f0cb414aefced22eed407379eb937f53e9b49d18e98d012ee90c618ae7f270b6e7919837e682d354e39c45fae1daa23be1b418c1e02ff8c6dfdc66f4dfb9ecf3def13f23dd4e61d9dcae7700db9620ccd8a178c2d85ec19bd7202886d5a17579d5785759d4950c5cd46d5c29d3803890d3360f72d2cc32a8d12c9509d0a04b2cce88a557cd087d4bccaea0ebcbf8a2e1caea6e3dcad798a1c7ca2bc0c7b2b977c5d12534c5bd75a7c3c94e1ec28895cfc23db30dbffa6377bf932072bf043721be33af47bd803bb0bc493651bbec2fc5bb73ec4ebac7e909b94a71c2b91526ddb8d96746b87c35b6b873dd03
  | 8, 4 => 0xff4ee851ff42f187ff1600c5fdcbb131fc481500fbb07c3ffad91c3efa8ae9a3fa15893bf9cf5244f98822def9305a69f83aaf27f6ba45b7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000020000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1444151545014555
  | 6, 1 => 0x550015150
  | 7, 0 => 0x991595555ee7e655
  | 7, 1 => 0xb9f5d97576995edb
  | 7, 2 => 0x55d5e537ed77df55
  | 7, 3 => 0x9df565955e5f5d55
  | 7, 4 => 0xe5a5dbf966d7e57c
  | 7, 5 => 0xe7567777be5abea5
  | 7, 6 => 0xf759575d79775ebd
  | 7, 7 => 0xe77bd9ad57f79bd5
  | 7, 8 => 0xdd5ea6a6b5e55f59
  | 7, 9 => 0xfa5e66567795555a
  | 7, 10 => 0xfd6551f5db57ab65
  | 7, 11 => 0xf6577f9576a79
  | 8, 0 => 0x6677e7f775f76d7e
  | 8, 1 => 0xd5eba5957b59566d
  | 8, 2 => 0xebe7776ded5ee95b
  | 8, 3 => 0x59d96aa79a5ab7e5
  | 8, 4 => 0xf7f5b67a79bb96ed
  | 8, 5 => 0x6f55b6759d7e56ee
  | 8, 6 => 0xdf6dddd5f75da9bd
  | 8, 7 => 0x9fd7ea5e6aedad65
  | 8, 8 => 0xe57fbe6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 214 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 214 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1335 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1328 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1335 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232))) (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328)))))))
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
private theorem z8_992 : ∀ i, 992 ≤ i → i < 997 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 992 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 997 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608))) (range_split (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736)))) (range_split (range_split (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))) (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 z8_992))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 59 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 59 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920862298793637596866065465344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103110__k11_aux

theorem PEqualNP.Outside.V_meta_103110__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862298793637596866065465344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862298793637596866065465344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103110__k11_aux.upper, PEqualNP.Outside.V_meta_103110__k11_aux.lower⟩
