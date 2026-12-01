import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103227__k11_aux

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

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xff880000ff880000cc000000cc000000ff880000ff880000cc000000cc000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000f000f00000000000fffffffffff00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff80000fff80000cc000000cc000000fff80000fff80000cc000000cc000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff880000cc000000cc000000ffffffffff880000cc000000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff00000fc00f000cc000000fffffffffff00000fc00f000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff80000fc00f000cc000000fffffffffff80000fc00f000cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_91
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (18, 26), (19, 27), (19, 83), (24, 26), (24, 88), (25, 27), (25, 89), (67, 83), (72, 88), (73, 89), (74, 90), (75, 91), (80, 88), (81, 83), (81, 89), (82, 83), (82, 90)]
def r1sG : List Nat := [10, 11, 18, 19, 19, 24, 24, 25, 25, 67, 72, 73, 74, 75, 80, 81, 81, 82, 82]
def r2sG : List Nat := [26, 27, 26, 27, 83, 26, 88, 27, 89, 83, 88, 89, 90, 91, 88, 83, 89, 83, 90]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [27570759489562, 89168140245592]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7c1fc07bc78c87cd5cd7fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffafbdfacafdd5cd7ff50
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (20, 84), (24, 88), (28, 60), (28, 92), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (64, 96), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 32, 36, 36, 40, 40, 48, 52, 52, 56, 56, 64, 68, 68, 72, 72, 76, 76, 80, 80, 80]
def r2sG : List Nat := [44, 84, 88, 60, 92, 96, 44, 100, 44, 104, 112, 60, 116, 60, 120, 96, 84, 100, 88, 104, 92, 108, 84, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [61694257946668]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe0e03e0f0f18c746631b7ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x12affe9eabe0f2f1ad74e673b7ffd6b6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f0, 80, 84)] (by decide +kernel) (by decide +kernel) low_91

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (18, 26), (19, 27), (19, 83), (24, 26), (24, 88), (25, 27), (25, 89), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114)]
def r1sG : List Nat := [10, 11, 18, 19, 19, 24, 24, 25, 25, 32, 33, 34, 35, 40, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 64, 65, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [26, 27, 26, 27, 83, 26, 88, 27, 89, 96, 97, 98, 99, 104, 105, 58, 106, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 96, 97, 98, 83, 99, 88, 104, 89, 105, 90, 106, 91, 107, 88, 112, 83, 89, 113, 83, 90, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [27570759489562, 82708908367960, 89306116069976, 89280443211859, 82683138564179, 61788764328730]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 4
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc50f604b86d829fa43ac40673a117fb7
  | 6, 0 => 0xdf0605d7d717d1f4cd1a0691bfe114eeb25c8577a8c1c4c77dacd9be599af9dd41e4e9c037f61ac420203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a00000a0a00000a0a00000a0a0000f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0x8080808080808080808080808080808505050505050505050505050505050500f000f000f000f000f000f000f000ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a3030303030303030303030303030303f0f00000f0f00000f0f00000f0f0000c080c080c080c080c080c080c080c08f0a00000f0a00000f0a00000f0a0000
  | 0, 2 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x228e90291073014833140a4188205
  | 6, 0, 0 => 0x8a39812689147305887306006228e678188a398a06228e208188a399c062286608188a305a062298730188a385606
  | 7, 0, 0 => 0x8a398206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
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
  | 0, 0 => 0xff0781f878f83c381e7981f1c0006640066000001ffffe000000078000783800001e0001c1cccd6659566bffffe0000000
  | 0, 1 => 0xc0c0618406b8ccca669aa65ff00f87e0787073ff5f97f5fb1f0f1f8619f83fc001ff801fc00f0c061e406c70001f9001f8
  | 0, 2 => 0x733340000000000007ffffffc03ffe007fe03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49ff07a9f87bf93c38be798bf3c4446648066a4aaafffffe00495507a8a07bf91410be280bf3cccd6659566bfffff55d7f50
  | 0, 1 => 0x24c0c2618426b0ccca669aa65b600f85607841f7ff5fb7f5ff1b0f1d0619d03fd551ffa81ff64f0c2e9e42fdf5551fb281ff
  | 0, 2 => 0xf33351145510000002a8a02bc02aae0057e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc2118c5a739f5dad60d528e8569c0c2d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 26), (12, 44), (14, 30), (14, 46), (18, 26), (20, 84), (22, 30), (22, 86), (24, 26), (24, 88), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (64, 96), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [10, 12, 14, 14, 18, 20, 22, 22, 24, 24, 28, 28, 28, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 42, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 64, 66, 68, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [26, 44, 30, 46, 26, 84, 30, 86, 26, 88, 30, 60, 92, 96, 98, 44, 100, 46, 102, 44, 104, 46, 58, 106, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 96, 98, 84, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [46515877077036, 90281124043352, 85994541572180, 74990604528736, 57296245889580, 46412798121004, 46514971094112, 86097285225056, 90281120260184, 46301128712236, 46344078367276, 85995212660780]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 12
  | 6 => 87
  | 7 => 40
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeb5e0004d3661617b73daa5db3084a2b9d5f6d07930c76176eda01276c39fe0a67e164d84b8567d32209d1c41a24ab24
  | 6, 0 => 0xbecd9765b9965a73b8114d91b73daa5db6213bcdb21df2a0b07a5041affe837bae5a0ed7adb1ba19ac4fa8aaabe7c392a84e27e7a44baa91a419e321a408a5609fe2d8ea9cefd9f0941b813093a27af190e8d0e190c14e078870eb768329b9df812f92d38091dd527829dace77c76deb7541fa407220ee19721a0e6b70baa95f6a12ba9469a9113f6806fd8b67d0031b66e4770a6554d61060b214fe5e2e1a3a5de930955a484c8b5204903b4900c2cb47d0e34d447971ea4121a4993bcdf8e038ed4b97365b98902f2285752cc3c1982863fb7d27436743233de51b20b6c2f51f376cbd1e7f40b41b5ec6e9175643130b71a2b9089e33210794ed700114de3f
  | 6, 1 => 0xff4916c4fdfd1678fb022fcef8bc6304f77c9c79f76ec4ddf61df846f1baf8f2ef1d8f74eb478e99e6d7f8b1e630d416e42f692ee399ed5fdf59dcfad7dcbb9cd53f521ed2f2f7e6cf097fc5c9dcc0d1c5920f95c47512ebc0e5ddb8
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e202883f0f7ea7d93125077c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c484121a499407e18383b20f4e134e3af23313480692cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa0000000000000000000155555554000000015555555400000002aaa80002aaa8000220000002200000055005500550055005500550055005500a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a15554000155540001111000011110000000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 1 => 0xaa00a000aa00a000aa00a000aa00a00141400001414000014140000141400002222222222222222222222222222222255555555555555554444000044440000aaaa0000aaaa00000000000000000000141414141414141414141414141414140002aaa80002aaa8888aaaa8888aaaac4440000444400004444000044440000
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaaa0001555555540000000000000000000000000000000000000002aaaaaaaaaaaaaaad5500000555000005550000055500000a000a000a000a000a000a000a000a00154000001540000015400000154000002828280028282800282828002828280000550055005500550055005500550055
  | 0, 3 => 0x8800880088008800880088008800880155555555555555555554000155540002aa82aa82aa82aa82aa82aa82aa82aa844445555444455554444555544445555aaaaaaaaaaaaaaaa8888888888888888000155540001555400015554000155548888888888888888888888888888888d5555555555555555555555500000000
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0141414141414141414141414000000000000000000000000222222222222222250505050505000005050505050500000a8a8a8a8a8a8a8a8888888888888888955555555555555555401540154015402a802a802a802a80000000000000000055505550555055505500550055005500
  | 0, 5 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000044440000444400004444000044440002aaaaaaaa8282828282828282828282855555555505050505555555550505050a0a0a0a000000000a0a0a0a00000000155555555555555551001100110011002aaaa8282aaaa8282aaaa8282aaaa82855445544554455444444444444444444
  | 0, 6 => 0xaaaa000000000000aaaa00000000000154015401540000015401540154000002aaaaaaaaa802a802aaaaaaaaa802a8055005500000000005500550000000000aaaaaaaaaaaaaaaaa000a000a000a00155555555555400015555555555540002aaaaaaa80000000282828280000000054545454444444445454545444444444
  | 0, 7 => 0x88aa88aa88aa88aa88aa88aa88aa88ab55540001555400015400000154000002aaaaaaaaaaaaaaaa828282828282828505050505050505000000000000000000000000000000000222222222222222354015401540154011001100110011002aaaaaaa800000002a802a800000000055505550555055505050505050505050
  | 0, 8 => 0xaa88aa88aa88aa88aa88aa88aa88aa8955554141555400015555414155540002aaaaaaaa2222222222222222222222255554444555544444444444444444444aaaaaaaaaa00aa00aa00aa00aa00aa0044004400440044004400440044004402828282828282828280028002800280055555555505050500000000000000000
  | 0, 9 => 0x155551111555511115555111155551112a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2a1820304a18a131a01430406080286244468050c0c11000a1878e1a01430406305a86080850050c1018900a18203101d43040614028406080805
  | 6, 0, 0 => 0x18b843e2803002e10199020180150c5c18d20c00b841a2808060018a04063403000c5c19b200180150c1018d34c0031e080c68b60018b9d263403000c5c20338018006080cd9a00c00317062080060018203106803000c5c203040180150c5c20332c00c17080c6966
  | 6, 0, 1 => 0x18b833e4003000c10188002d80062e1130d00c00a862e101a560018b84483403002a18b84062180062e3c18d00c00304067cd006005c18d200403000c5c203460180040634d0100c00a862e1018d60018ba206350b000c1018d040180062e1019b00c00317400c6806
  | 6, 0, 2 => 0x5c203623403000c5c23006018017080c40100c0032f080c68060018b8406b803000c5c22d1a0180062e10c8a00c0161708ac68060018b8406a803000c5c2031a1d8006521070d00c00b84063408060054317080cdb000c5c203500180064e4818d00c00304066c1006
  | 6, 0, 3 => 0x18b84703403000c5c199200180150c5c2033ec00006080c100500c9b84063403000c5c203180180062ed818d00c003171a28800600d4bb4063403000c1019934018317080d98d00e00a97080c681600c8304062003000c5c2111a018006083451a00c00b84066c0806
  | 6, 0, 4 => 0x18b8406fc03000c1018d340180062f0c18d00c00b84067c08060018b84102803000c5c203840180062e1208d00c18b84063404070018b837e4003000c0c6903401800608f818d00c0031708f46bc60018b841a2803000c5c203760180062e101ba00c00b84720c6806
  | 6, 0, 5 => 0xd182031a0180150c5c20d14c00317063480060018203386803000c5c2038a0180062e101c400c00317086c5006
  | 7, 0, 0 => 0xc5c2031a010b863c5c2031a01c3272e1018d00e00a862e1018d60ca4b84063403862e124831a01c0062e1019b00c18b840634d0079018b84063403980c5c2031a01c0062e1018800c18b84063480070c5c203263403862f1c2031a01c31708f418d00e00317080c6806
  | 7, 0, 1 => 0x18b841a2803150c5c2031a01c317080c6802ce18b84680c68070c5c212063403862e882031a01c317080c68016ed4317080c68075818b84063403862edc2031a01c34a2e1018d00e18b8406ac68070018b84067c03062e1018d00f1c017080c68100c18b9d080c6807
  | 7, 0, 2 => 0xc5c2031a2803800c5c18d20018006080c69a00cc8317080c68070018b84066403062e1018e1a01c317080cd8d00e18b8406340807
  | 8, 0, 0 => 0x317080c6806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000003ffffe000fc0000000000000ff0380f81f0f03c3c1e01e73bbf0000660000d0fffff000007fffffffc00000000
  | 0, 1 => 0x3c00e00007c380000078001ce0e333219b990377ffffc660000d0fc000000000003f0f0f87f8631103fffe67fffcbf80000660000d0
  | 0, 2 => 0xfc000ffc007fc0000000000000000000ffffffffc00003f8001fe003c000000070380000380001f0003c001e00073bbf00fc7f07e0f0
  | 0, 3 => 0x3300003800037fffffff001ff003ffcfe3fe7fbf8fffc66ffe0dffffff19b9903740fffc00ffe00f1cccde6466fc8bfffffffffe000
  | 0, 4 => 0xfffc0fffe07ffc0f0f0780780000000019b9903740000078079ce0e3f3e19b990377fffff80f81f0f03fc00000000000fff380f81f0f
  | 0, 5 => 0xfc000ffc007fc07000399001f2003c3c1e01e73b80f0f3fffffcee000001e01e0003ffffc00e0000dffc3cffc1e7ffb8ffc866e640dd
  | 0, 6 => 0xffc0000000000380f81f0003fc0ffffffc3c0000380f80000fffff00000703bf0003fffffff0000001e01e00038ccc87ee7c0dd
  | 0, 7 => 0xff33f1ff9f83f7f000380001f00fffff1e01e73b80f0f00000000000000e6466fc880ff0000e0000d00000e03e000000fff078079cee
  | 0, 8 => 0xe3ff2f9bf97f7ff0003ff079ff0e333219b990377fccc866e640dd03fc0e03e07c3c0330380181f0203c3c0000070380f0f000000000
  | 0, 9 => 0x3fcccbffe65ffde3f3e1fb9f73ff8cccbffffe0dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff95655ca824aaafffffe80afd554bdd005fd52ff03aafa9f5f27c3c5e0be73bbf5552f74017f56d554000005fd7ffffe559572a0
  | 0, 1 => 0x4bd40ea9aa7d7c9505178001ce4e333239b991777ffffef7d577f5fd554954004a8360f0e87d0631102aab422ffa02b84440e64005d5
  | 0, 2 => 0xfd554ffd007fd64aaae55956000000006a9aa357db5553fa401ff503c004a0aa713925503aa401f5527c145e0aa73bad00fc550560a0
  | 0, 3 => 0x4330028b881577fffffffd57ff56fffcfebfe7fff8eeece6ffe5dffffffbdfdddff40aaac00bfe00a1cccdc6466e88bffffffffffaaa
  | 0, 4 => 0xfffd4fffea7ffc9f0f1782f98aa000002898815749f0f1782f9ceee7f3e3db9d57f7fffffffffffff4bfc0802404801bfff3faff9fff
  | 0, 5 => 0xffffffff55ffd47111319001a20b7ebfdf6fff3badfafffffffcee028285e0be202bffffef7f777fdffd7cffdbe7fffaffcae6f657dd
  | 0, 6 => 0x90000ffd0020012ff03aafa9f5fdbfebffffffd7c0aa03aafa880afffffdf6fffbbbfffffffffffff92aabdf6ffa02b8ece9feefcddf
  | 0, 7 => 0xf733f3df9d97f7f5553ff401ff5fffffdf6fffbb89f0f0500510a0000004202220092ff02a2f2175d92aabfffffa029bfff378bf9eee
  | 0, 8 => 0xebff2fbbfb7f7fff5f3ff6f9ffff3bbbbdfdd9777fdddaf7e657fddbfebffffffd7c2330308189a0227c3c5e0be73badfafe559570a0
  | 0, 9 => 0x3fdddbffe65ffde7f3e7fbbf77ffceeefffffeddf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6641d04e0379701d3864eabd37497c9cbfa0de6938cfe1e8eac80a883f0f7ea74da41bc70b5af5c672c3e1659c88df7556cd20e427ffe9d33afad74313480692c0bc92f28dd5a3c1c041e2e14e06d2411d0d488
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 40 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 40 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (12, 44), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 26), (19, 27), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 26), (24, 88), (25, 27), (25, 89), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 64, 65, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 81, 82, 82, 82, 82]
def r2sG : List Nat := [26, 27, 44, 45, 30, 46, 31, 47, 26, 27, 83, 84, 85, 30, 86, 31, 87, 26, 88, 27, 89, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 44, 100, 45, 101, 46, 102, 47, 103, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 96, 97, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 88, 112, 83, 85, 89, 113, 83, 86, 90, 114]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [62798081318956, 89297157102163, 87098364944468, 90285871945754, 87099019255852, 46412781409580, 87098134113376, 47619683672108, 89297623081043, 47618794466400, 89185920376920, 57510104214880, 47516604439084, 41013133202528, 78302277016148, 89400468576853, 31019618620186, 32123424823322, 46515860365612, 62901160793132, 77198234299744]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 151
  | 7 => 1031
  | 8 => 613
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa9c5c759
  | 6, 0 => 0x6c2a9f886b5e9f0169a7b6d168c9e91867c873b367260517665c70b663ec987c62534b7f61874cf75f40440d5c5acbbe5b0be0ed53a1a5455202d89951a00bb950b4f5804da5e7e34c64ed274a722e714a189521493464f1490f44fa46f22cb5451f9775445d76cc42bda79f40d44b243d4b0fe63bda709f3963f93c3701c371369a975c33f7fd90336ec9d732994a4c31afd2d42f8f9a7627fe364f25bc53012281a701220fa3fb1f71575b1d07eda61b2ffadf18fe09c617f6bf5a17d72e3713351ed4119755f610f3578510add7590f126c620d78eb260c9eb4a40a45072909976c810548e5cc03eb20ac03d0530a037039360325e6f101b1e652001c3259
  | 6, 1 => 0xd3043c17d2a0adcad15bf8d4d1156d18cd67ac9fcd491dc2cc4325bbcb4976ffcb2effdaca177b52c9439cb4c7ba08a3c405e489c18e893ec11ac324bf00a3b5b9653da6b96108cfb7aef793b6d81da6b6a2e006b5210f05b1c02771b01c7196acb5683dac982308ac39c3f6abdfe8b2a93b089ba8f82a4ba6dd04b3a3fb17f3a1e95c79a101eba29fd649179f457a479f0916c49e81166f9cf63f6e9689fb18966fbb0e965bd351961a4d9892a8168990b49cb98d2e94bb8d0e13428cdb9e198862de5888590ac887737666825507ea81a4c1be7e7140697b7494f679622eb3789afcba786ef1a87768f9a17424d54673e36f6071addb4c703f70ab6daebf83
  | 6, 2 => 0xfe1534b5fc7ea6e8f5d78a13f2bfdd2cf218009bf1b5900ef1434a6cf0af9807ef834ab2ef4257f3edeb06c4edcc085aeaf479b2e8115e80e704dad0e6ac1afee451d096e169cb94df943e71df4548b4dec3d910d975bf70d8de8b48
  | 7, 0 => 0xe02eb100dc3bf030dac57240d1c85c60cd3c1610c451f2e0beef12f0bb16cc90ba052fb0b4e86960ac3c2f00a8682730a35e04f0a15f3e70a106d070a10275909e8b8d709e815d909cbe13e09abf82b09ab03ee098f4acd0929abb7090857150891d3ec085d631f07dca6b807b3f6a50792a65306eb86ba06e3e43006d8467d06cb4f9006af3e7e06a58873061c45b505f64e7405b0d54a0593684105566afd05356f3f0531292b047e33be046c56c7045ad5920448e2bc04311bd203d1490503bc41f303b4ae7b0378c96603721661031d5df90313334202d6b59702c3a51a0217f6ea01cb171101c0a2e701adefc0018444850169a9a50104198300a61875
  | 7, 1 => 0x205f05c31ffdbfd21f5c86281f0ebbb21e22fe391e16f1201e01f7391d74b63d1cd19f961cd1546f1cbc460c1c9de1971c3ecf361bd8fca61ba487b41b1e071b1ae869901ae187861a8af6b41a82b8fc19f6988819a027c11967a65a19011df918b82046188ddd57185335d2183776f3180fca3c17f82e6017f3691517e62cd317dcf0d8175e0d311707ea2216f4d725165ad6cc1626646715e1007b15c96317158ea45c153aac831475d86e143cdd4213fdc177133f340b1295148f124f981e1247350612468c3811949130115b7150113ef7131129b4bb107ee145105b5a670fc21ad20f6004aa0f00e8f20e9ae28d0e6fa2b50e3a65150e262e370e150fb0
  | 7, 2 => 0x2bebff812b9e37bc2b57f9062ae907422adb17f52abb391d2a974a332a838c252a758cb02a6230c02a5c92ff2a23f4e029ffda8d29e3487529c92c4f2904cf2529018c1128e7344628c747de28b5ac2028a985ec289969d02839bed8282aaa3b28115a82279ef90527805611274327e326d21f01268e3f462604191425fe02b425b64e9e25771f2b2551c1ca2525f79c251ff9a024dc2bde24d8077c24a7126b249ed592245a8f7724510b1c244a9f2723daaaca23d7913623d20f7523c9f22123b7fcdb237f6d08233bb58922fa8dcb22cbbd57228c136922776461226f8be622485010222e29c821af3d442174f91121665c9f20924aed2091723720843979
  | 7, 3 => 0x3dbcd7213d6d90453d45f12b3d41f7523d3b064c3d0b30453cbe34743cabcc2d3c763adf3c57cc1b3c09677a3bdc04213bc6ce883b175ce43af7f12a3ad32eb03a732c1d3a6769953a3f04ee3a36cbd73a0ea200395d73d2390150a338b37c9b3878e26b386169bc382d9bbf3786d8fd36bb40b736812999365fa8203642a9183511e8b534b1ebf233a88a1d3394978f3350d0d33315346132bdc416328181fc323d584731e86e6d3194ace8315b24cc30c187483084f21b30764302304603d93037f133300cc5472f3605002f3496002f2d41742ee83a8a2ea2529b2e62bb862e5b0b2a2e5488252e36f3962de1a7bd2da28bf22cd3970b2cc663a72c4f8755
  | 7, 4 => 0x4be803844bd606374b4d97c54b4cf95b4b1ddb444afb74aa4a77870c4a50ca294a3d53c24a38a5ba49dd75b7498c6bec496e2537494dc8ea49489e2a491384b748e36a4a48a0f85a4891a86948871e5a48471d164842a79c481ce81547f4ffc147670017472c79c246dbfe3246c0e4b8467018b6461875a54575c7ca44ff4dfa44d3e57c44c5664a44b67073442856a043a9c225438fa482436df6ca434e2aa442d14849428bfec14286ca784283636c41ee1c4e412de94d4128b85840d2088b40bf425e4080d43740777f624019330d3f8ec7693f66c3a93f1870c53f0028873ed3e4373ec585cf3e70278a3e47ef593e43a00d3e0eeced3dff59f23dc12277
  | 7, 5 => 0x5d1647795cb090ca5c8b7c2c5c6f7e7f5bf34b495be9bf4c5bc1c96e5bb272975b128f205a9addfb5a5319465a170aed5a0cd13059b0721d593190ac58ff7893585f81d557b3b768572a366256cf2e8f56b5173b56996fef566de42455eca32755a41e6f556ef3b35517ad0b54ff352254edeb3854c5c3a15497707f549072755465cdfe5462dc165452cfc05410e65d53d021ab539ee2765374d844536a91e2533f520a530a146a529265b751bb169f5127d96850da0ef2505c8c795025c54b4f071e7b4ebf7f264e52724d4e4481e94deb8f024deb255e4dd8066a4d9b1f0e4d974eeb4d7ce0cc4d4045134cafc42b4ca055284c87408b4c83a5fa4c37c672
  | 7, 6 => 0x70833a4e70607915705a60a2703e3a6a703d20ac6fbcbc376f61bd9c6f0d31046ed607c66ea37a076e93a4626e6c0d696e41d2746dd47e7a6da1d0876cf638bd6cf2899a6cec92016c895a616c5f0b096bf1dd566b828e3b6b7f01cc6b12ba756b0090816acca3e36ab70fe66a9942516a5d6d8d69f047d169d17f0b69c674a86931d89668ca457668c8a28a68b2210767f8662167626fc16747949566e94840654ca81964e9940364271bc16403b657636865346347fe92630a18df62f2ad8e627501436236c44d61e7721761883843616d90ec614341505f508c135f4173ee5ec12da15ea905645e7a70745e5e39bd5e21f32a5e0842b65dbf7c615d6411ef
  | 7, 7 => 0x81b21373816145a2815e45788159c9f0813bbc6e81141d2980e6c36080b06233809a22398090e31c806297bd801ee4e37fe70c397fbbfeb07f9565377f570ff07ea358697e836c017dd0fff87d2cd0197d13eaf27d0d2faf7cff4c067cf068a87c5a822b7c4a36d27c09507f7b6690d07b4e07a07b35e3317a33cbf279fe75a079f31e1879decae479a807f8798c0a6d78a16cad787729be781d3cfb776d562d7756b3d07747599877454c1d77311d3477210dc97708e95a7708dc6a76f25705758df98c754e146e754b76757533679174bbd4ba743ee0ce740da2c873405c5672bce2ca72b15712728b6a4472723b47713c407e70ec57cc70bbaed6708c04e0
  | 7, 8 => 0x8ff611ae8f6d02cd8f5a87fa8f4736618f1981a38eb62a0d8e3dd48c8e24fbd48e112fb38dea01ac8dc931fe8dac16758da56d178d581d288d32f1478d289ce68cafb00e8c0fcc978bafc4db8ba885288ba4d5568b41456d8a55d2268a4cadd089f3052f898c180c88f805f588de689b88dc4f8288b0944588a91eb68882b63788816c49883da61f880cee8687ef607b87e2d2c087bd0df28768387b875cc5a7875bae16872c744a8698f625859142d48550838c854dafc3852758b684a2a973848f9194847892e4845e76be83fff40483f759d683b3d10983af0ef983395ea483134f6282e3420f82cf094782c4879382be7317828287ca82649a208215a080
  | 7, 9 => 0xa0c6f4779f8d98769f73db939f7181e09f473ef19f2dd7079ee33ce79ecfa8da9e9860309e81166f9e5494c79e3579fd9e176ecb9e0b91d79e0341399dede79d9dbfc3e49dbd96649d56dcac9cfce74e9ca0039b9c9822559bec60869bd8e9f99b92527f9b78c7539b7673659b680f909b56ddee9abc16a09a552cae9a383f6a999572f6994f053598935c5e98840e31984822e497aebae59714bc0196ffd3bf96e4dc7b95aa9881957ed42b95738f3a94640375946084ed93cbe0d29329b46892f47ab592ae44c0926ace639248a434920fd1ec920711b691945fd99162ab099146956391318d9891238f3e9113a2ba90fb7e4b90f0952e90779954900d9bf0
  | 7, 10 => 0xaf52cb6aaecd5a69ae322b3fadf88a58ade460c9adadf519ad166f31acef2883ace65a85acda571baccf9843acc2a15dac9d4b7eac8c4250ac82173dac5bd2c7ac2d1129ac262f19aba17a17ab739c09ab53afa1ab392a54aac844c7aa9420a4aa1d5a1ca9f54c86a9cf8fa6a9b9bcbfa975b853a92d2baba92cf8e1a8c8c70fa868787fa8487c74a8472532a830697da82e5aaba7beda6da7a959eca7504c7ea6eefa16a6b7216ca6b712faa66ecf14a638dc61a5b7b460a586cc79a56f79faa4d55030a44f2b4aa401d783a40160d4a3e62296a3b43106a38b0130a378b4b9a30fcab5a2d7f20ba2b19b44a2754b28a20981f4a1d567b1a1c4a359a1805d3e
  | 7, 11 => 0xc047c27ebff9f808bfb78c9abf6b2baebf16cc31bdd9a0d7bd492427bd3de92cbcb49530bc7cbc86bc48b831bc346a2ebbe8989fbbe2090bbbd88bbfbbc3745abb7b8236bb3418a8bb1884c3bb119da2bad70f36bace1b3bbaa095d9b9509c4ab908a40ab84bc6d0b846c6edb7f81430b7f0fe4cb78e6097b77241e9b754e947b7071ed1b6c626e1b687520ab65bd612b5e996d6b5a4d64fb55e57c8b55bb435b54488cab53e23dab5371cfab530286ab50de9bfb50cda0bb3dd09e5b35a91ceb2e6f780b27c0e72b2115aa0b20a6775b2050e1db1ea7882b1c24a7fb1a32fb5b12eba5eb11c225ab0b93c27b05ddf64afbdde2cafb28417afa095e0af9c5338
  | 7, 12 => 0xce2061b1ce143b7dcded8847cd955fcccd2dcdf1ccccd2a2cc8bc1fbcc669e25cc5c9d4fcc478247cbc5e90bcbaf31f0cb9fec7acb5fd5d2cb37e1d1cb214f4fcb1e4658caf61bb6cad384d9ca413250ca31ef17c9f7080bc9e741a6c9b8d592c96a27d9c96865f5c945605bc93cc506c91b24fdc86f33eac7d6f5bac7adb006c73b98b8c71ad989c6e1bd74c67ed741c5d810bac5d0bc2ec5964ff1c5687563c56630fac5464492c537b917c5186684c4c92326c47e3942c465a25dc43be9b6c4106828c3b5201bc3378b52c3376a2fc3246cf4c2c02331c2b50eb4c22a08b0c1dcdf04c1d7e97bc1ae50e5c1a7f180c1894602c17e92afc05b6139c04b1454
  | 7, 13 => 0xdde397fcdda7b50cdd53bd86dd17d239dcae06e2dc4cb768dc08d4c8dbef145fdbb49797db57c61adb357291db2e107ddae8fa02daa84752da9b2f8cda89dfb6d9ec8cf9d9b69e25d8a943e7d860e58bd8465216d79fc674d7989f31d73385e9d7244ef1d6c56ea7d6ab4168d682427ad633f60ad4bd2fccd46a1c4fd43ee6d4d40d082cd400d373d3c7b23dd3c73abbd3bf3db6d39c51fed31ed56bd2ba8ec5d295f810d28a48fcd2514c02d240b5b8d2053240d202a09cd1d9f268d1a4b4c8d14d31edd144a0a0d12462ecd0f9b3c2d0563805d045cd86d02833bad0100f4bd001ffc4cfe00e55cfcce651cf765337cf407144cf007eb0ce860bb7ce3ec4ab
  | 7, 14 => 0xeefe3d26ee587d50ee0f2c2aee0badebedc161b4edb4ffc6edb1d2a7eda63b9ded772186ed565736ed4a3ecaecb0f16ceca9b022ec6f1ed8ec0c0acfeae07d5bea2c7e8ae9f30323e9dfdecfe9deb414e9d2a346e984d8d0e96eb876e8a85c02e87e4c4ee86a68e3e8438673e7f9ecdfe7df2950e7d97a98e7911db5e744fa7de7125129e7014dfae69d1a69e6422b07e618b202e5d3c32de5c79adee5abbc3ae592816be55f3bdfe4d7559fe485ba91e459506ae4205b86e3fe676ce3e5fccbe3d9d697e35afae6e2acace3e2a5312be18d4dece0e9f8b1e0d10892e02fe6a6e02ea024e0277a65e0268d43e01c9ac7dfd7dfabdf0dc7fedf026020de50faa1
  | 7, 15 => 0xfd0886c5fc792c06fc6db308fc6ba056fc64944efc5978d2fc05117dfb949026fb1aa348faa06856fa06cc4ff9f3480af9ecb9b5f9dc8960f9bdfba6f94e73fef91c7635f8e4b3acf8d54773f8aa079bf874c9fbf87247fdf8652d4af8633169f8452433f780c77cf5c285e8f590d538f527517cf4f61812f4cee2faf4cad83af49dd205f4959a9af494a606f48dc47df47d0dc4f47c8197f44badfaf447d024f4216b0bf3a93316f3667e36f342bbfbf2f19ae5f2cf0fadf1ee5b8bf1aa0670f180fe26f1804b39f14bf770f10cdba5f0b3f493f08ea6edf06eead0f042d506f008d9a9efeb3a30efd50b66ef9277bbef63cd83ef564f34ef2bee39ef08c131
  | 7, 16 => 0xff3a73d5fedb5971fed7e13afe6bee6dfe204b9ffd9c6aa0fd1521c2
  | 8, 0 => 0x2073dbac1fdcceb81f233dd11ee09f861e7a9e281d6cc1251d29cf891cf51ab41ca7503e1c92f1f71c726da01bcad3701b5611741ac0a6871a69146e19cec221194af0fa191da05119056fde179e92531783eafc168f19c1166078f415c9f8f41526407d14d8760713e03d4013d5d67113b0aa6913741cbf13525e1412afea6012621fea12034bf411a74fbc1134d98b10fb98ac10cf47f7100673930e5087eb0e1ba54d0dadfa5a0dac57240c5d09e50bfe0a830b907baf0b0609310a944c7d0a7c280e0a1fa6d6091c800907d6e69c072f7f9a0703f3cf06e1b5240681adb4039fa6b5030285c302c61e3b021425eb01701e9d0163536b011ae94c00672439
  | 8, 1 => 0x379bce5137933a553758d8c13740a3f83665029135fd664935d682b2351f4ba534a6bbf3348ca9593415ef493380ffa73271372f326090e23209bee431fa58a8316461b03158e5f73157935130f8a76830ef0df92f2788eb2eeb9d9e2ecb0af82e8161812e33970b2e1d54c32de250752dc2dfc42d85324f2d5db3a82d3767d92d137bb42c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a68cb132a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28b34ca627b71d74279ef9052603f20d25cf8ed225050bbd24b7414724adcced24582c8423d66c0123d4433c23c8f7f122643afd21b11340211ed87820d53b2f20d44a15209f6777
  | 8, 2 => 0x51e8ca4851b693ab5193eedc4ff417044fd860234ef8d9b44d2c78994d1f0d0a4bda97b44bb054c54b8cf7014b7de2204a80849f48f2133348c49ed048812873485d335648262bfc47e83f4847aeab82479eb2bf4750e8494747e7a84729fcca46a00c7e467d24f3462e36a14553225e454ab35b44a1f91244542e9c437dd1d5431145a4422334834210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b411db98440c24e1740bb7374404bf1993fb6052e3fa2db913f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583cd658e83c47a3c83bec44403b860e3b3b6409d33ab90383394fb8b43918c5e238bf936638b598033878e26b
  | 8, 3 => 0x657e3cb16388f31c632f3cb562e4a824629d57ab6256236e6252acaa623d59bb61ef8f4561c4ca0961ba2ea661aab76f6176ff93615cecf961437d3a60de9ed75fe8db155fdbcaf95ed814615e9179445e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d85382e5d2251fb5d220a4f5cf92bd15ccd19515c09abb45be9bf4c5bc117205bbbe13e5b104e755ab1743c5a659f515a3189ca59e3bf54595bcad858d9d41758afec955843cc145759a0dd56d70d6f56cab36256bc14ea555817c954faa4b654acda405497707f546451005398c6f2536d36bc53580fea5320374052f4ce4052d9dbb352d7e4e852c743405288adbf52877815
  | 8, 4 => 0x7b6994847b560a617b4f81ea7b34b1e67adff66a7a915ed17a8977857a7d51517a5260d57a4a86af79fe75a079fcbc39789c2ad6781bbe8877d546257761408c775fe21d7718055976f5200b7656ba3b75ae762f75a5dada75799391755088bc7546e97a744b2fc673effae773d65445739aba4d72f0848b72ddcc4d71d18b37712eded371246430709f29e0709007b370253891700d6a296fefbffa6e9f6f316ddf9bf86ddf391b6d7021b16ce1db266ccba2d86c9dac1a6c7230226bc50eb06ba5f3e66ba28d866aad1ab56a08f33d69f4777369a020e96990f250694327da68cac95766a00faf6633c4bb661c891c65c297b665a9e55465a3f96a6589e6d0
  | 8, 5 => 0x943c37c093ef512a936e5d7d92e0a5cc92b76c1d9292db56924c0e4492251e76913ca0a89016997d8fb8059a8f15c2b78e8a72468d2ca4e58cf9d90f8cf5db518cdbc8b78cac0e998bf9ac1f8b313f378a80765f8a59084f8a4cadd08a31c0758a2c30a9887fc3178836d17687d44ae6873abcfc873a781287229b29869920c38679d8ee863e8dca862c0e7885618e7784a4eb0984554d61843c130383a7510f8379858d8335bccb82b4986e82912c5381825f16815e91d7814eb243813494a080f8674380761e008033a9f38028538a7eb1fcf27e64327c7e5546467e439ce07e29b6107dbe67387caee35a7c6b15987c5b23ec7c35fc257be224367b71e460
  | 8, 6 => 0xb3415c51b3294770b2eae545b2de2e72b2b08fa7b1b9b89cb1aaea36ae97cbcaadeac070ac857047aba938e9aba72f48ab5143c1aaab0016aa913bfaaa2928b5a9167427a8adeb37a8836763a87d0737a7b45779a69ea38aa6132c8fa5979a20a54897d8a53e5d47a4dddfcfa3bc95ada2dc573ea2856c09a22ad984a1227608a0cdf1f5a01ea3699fdffdca9fb759849fabd1cf9e80c2f39e7fde839d99e6009d5b548d9d4346a79cf57c319c8471599c702a6a9c5450049b2729919a74c3bf9a6fb1559a1ae87b99f3538199e605dd999d40fd99563c299953801d9856c76d97a08bf09749932f973ed5bb971b78fa96bfd52d95f6170295dafd759570bdbb
  | 8, 7 => 0xd553ab03d513ef94d4e71ac7d4a2d4acd4950c5cd3e96be5d33a43c5d303e22ad2e7ae7fd1bae1c4d1bad79ed157a9bfd134612bcfe6e6c3cf7e006ace077de0cd94c6eecd1d64afccb1442ecb9ed109cb510693cb4a5d35caa8a944ca6f605dca30b375ca247a61c954b4f9c8056c20c749d4ecc5d0bc2ec50d2899c4fea445c4c3a943c4852277c44606acc397ce49c28f7a3bc25b793ec2054b3fc1c7c6d9c0b1d38bc01f313fbfa849dfbe91cc00bdadf2e6bd0b56b6bcfa3e40bceb6dddbcb47917bc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584b91526ddb8a6039ab816bc4ab7f3667ab6e81122b4c678f3b36f1e86b359fd8cb3491b5d
  | 8, 8 => 0xef463ff4ee573222ee43f5cfed4cb68ceb9a0147eb96dffceb6e52dfeb693e5beb2abf7be9b49d18e9b0e5b2e98d012ee8083267e7ab06f8e7a23e5ee7919837e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee43e99c8e3e7eb29e3db6be9e39c45fae2699555e1b418c1e1424fc0e11b01c6e02ff8c6e0119ff1e00c7aa9dffc3c88dff6d8e6dfae7212df7e4a35df632782df40a40bdf333469df3041e7deea97d0ded08536dd2676c2dcae7700db9cc1d4db9620ccdb22e5a3db1011a3dacbd15ada3bba91da117184d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d6324223d5a17579d56e1b5d
  | 8, 9 => 0xff42f187fea82cddfe27bbcafe1aa226fdae81a5fd95197efcfd74c7fc53be82fbd7cab9fbb7c077faea3f8cfa551912fa3b72c5fa15893bfa0434e2f9eda84ff98187cef9305a69f88aecd1f7e6fda7f7705476f6ba45b7f65a6128f5d284e5f54c801ef50052a3f4d26aa8f4abbd70f2d80fa1f2b86089f2355aabf1551f9cf0ca0198f09436ceefd70c9eefbf048eefa22a00
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eb34acaf8aa83b7faaa179779a4f402a590a7af9c904481bd867a875885e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff0000ffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc880000cc880000cc880000cc880000ffffffffffff00000000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffffffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f00000f0f0f0f0f0f000003333ffff3333ffff3333ffff3333ffffffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fffa0000fffa0000fffa0000fffa0000cccc0000cccc0000cccc0000cccc0000cccccccc88888888cccccccccccccccc0000000000000000ffffffffffffffffffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33cc888888cc888888cc888888cc888888
  | 0, 3 => 0xff00ff0000ff00ffff00ff0000ff00fff0f0f000f0f0f000f0f0f000f0f0f000ffffffffff00ff00ff00ff00ff00ff00ff000000ff000000ff000000ff000000fafafa00fafafa00fafafa00fafafa00cc88cc88cc888888cc88cc88cc8888888888888888888888cccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 4 => 0xff00ff0000000000ff00ff0000000000cccccccccc88cc88cccccccccc88cc88cc88ffffcc88ffffcc88ffffcc88fffffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffaaffaacc88cc88cc88cc88cc88cc88ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffffffff00000000ffffffff77777777777777773333333333333333
  | 0, 5 => 0xffff0000ffff0000cccc0000cccc0000ffff0000ffff00000000ffff0000ffffffffffffffffcccc0000000000000000ffff0000ffff00000000000000000000cccccccccccccccccccc0000cccc000033333333333333333333333333333333cccccccccc88cc88cc88cc88cc88cc88ffffffffff00ff00ffffffffff00ff00
  | 0, 6 => 0xff00ff00ff00ffff00ff00ff00ff000005ffff0005ffff0005ffff0005fffff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffffffffffff0000cc88ffaacc88ffaacc88ffaacc88ffaafffa0000fffa0000ff000000ff00000033773377337733773377337733773377
  | 0, 7 => 0xcc88cc88cc88cc88ccccccccccccccccfffffffffffafffa000000000000000033770000337700003377000033770000ffffffff00000000ff00ff0000000000000000000000ffffffffffffffffffffffffffffaaaaaaaa0000000000000000ffffffffffffffffff00ff00ff00ff00ffccffccffccffcccccccccccccccccc
  | 0, 8 => 0xff88ff88ff88ff88cc88cc88cc88cc88f0f0f0f0f0f0f0f0f000f000f000f000cccc3333cccc3333cccc3333cccc3333ffff0000fffa0000ffff0000fffa0000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff000000000000000000ffffff00ffffff00ffffff00ffffff008888000088880000cccc0000cccc0000
  | 0, 9 => 0xffffffffffff0000ffffffff00000000ffffffff000000000000000000000000ccc80000ccc80000ccc80000ccc80000ffff0000ffff0000ffaa0000ffaa0000fa00fa00fa00fa00fa00fa00fa00fa00cccccccccccc0000cccc0000cccc0000ffff00000000ffffffff00000000ffffffffffffcc88cc88cc88cc88cc88cc88
  | 0, 10 => 0xff00ff00ff00ff0000ff00ff00ff00fffffffffff0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000f0f0f0f000000000ff00f000ff00f000ff00f000ff00f000cc88c888cc88c888cc88c888cc88c888c8c8c8c8c8c8c8c8cccccccccccccccc
  | 0, 11 => 0xffffffffcccccccc0000000000000000cc88cccccc88cccccc88cccccc88cccc00ffff0000ffff0000ffff0000ffff00ffff0000ffff0000cc880000cc880000cccccccc33333333cccccccc33333333ffffffffaaaaaaaaffffffffaaaaaaaaff00fa00ff00fa00ff00fa00ff00fa00fafa0000fafa0000fafa0000fafa0000
  | 0, 12 => 0xcccccc00cccccc00cccccc00cccccc00fafafafafafafafafafafafafafafafaffffffff0000000000000000ffffffff8888888888888888cc88cc88cc88cc88cccccccc88888888cccccccc888888888888888888888888cccc8888cccc8888ffffffff00000000ffaaffaa00000000ffffffffcccc0000cccc0000cccc0000
  | 0, 13 => 0xffff0000ffffffff0000ffff0000fffaff00fffaff00fffaff00fffaff00ffffffffffffffffffff0000ffff0000fffc0000fffc0000cccc0000cccc0000ffaaffaaffaaffaaffaaffaaffaaffaac8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffffffffff00000000ff0000ffff0000ffff0000ffff0000ff
  | 0, 14 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaaffaa00000000ffaaffaa00000000fafafffffafafffffafafffffafaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000aaaa0000ffff0000aaaa0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa05050505050505050505050505050505
  | 0, 15 => 0xaaaaffffaaaaffffaaaaffffaaaaffffccccffffccccffffccccffffccccffffaaaa0000aaaa0000ffff0000ffff0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffccccccccccccccccffccffccffccffcc0000000000000000cccccccccccccccccc00cc00cc00cc00fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 0 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbccccffccccccffccccccffccccccffccfafafafafafafafa0000000000000000fffffafafffffafafffffafafffffafafafafafac8c8c8c8fafafafac8c8c8c8
  | 1, 1 => 0xffcc0000ffcc0000cccc0000cccc0000fafafafafafafafafafafafa00000000bbbb0000bbbb0000bbbb0000bbbb0000ffff0000ffff0000ffffffffffffffffffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffaaffaaffaaffaacc88cc88cc88cc88fffafafafffafafafffafafafffafafa
  | 1, 2 => 0xfefefefefefefefefefefefefefefefef0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffffffff0000cccc0000cccc0000cccc0000fffffffffafafafafffffffffafafafaffffaaaaaaaaaaaaffffaaaaaaaaaaaa0000000055555555ffffffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 3 => 0xff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff000000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00550055005500550055005500550055ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffaaffaaffffffffffaaffaa
  | 1, 4 => 0xfffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00ffffff05050505050505050000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa33330000333300003333000033330000ffff3333ffff0000ffff3333ffff0000fafafafafafa0000fafafafafafa0000
  | 1, 5 => 0xffff5555ffff0000ffff5555fffffcfcfcfca8a8a8a8fcfcfcfca8a8a8a80000ffff0000ffffffffffffffffffffffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc000505050505050505ffffffffffffffff00ff0fff00ff0fff00ff0fff00ff0fffbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 1, 6 => 0xccddccddccddccddccddccddccddccddfff0fff0fff0fff0fff0fff0fff0fff0bbbbbbbbbbbbbbbb0000000000000000ffffaaaaaaaaaaaa0000000000000000fff00000fff00000fff00000fff00000aaaaaaaaaaaaaaaaffffffffffffffffffffcc88ffffcc88ffffcc88ffffcc88fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 7 => 0xcccccccc00000000cccccccc0000000000050005000500050005000500050005eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffeeaaeeaaffffffffeeaaeeaaffaaffaaffaaffaaffffffffffffffffcccccccccccc8888cccccccccccc8888fffffffffff0fff0f0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc0000
  | 1, 8 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfafafafafafafafaffffffffffffffffffaaffaaeeaaeeaaffaaffaaeeaaeeaa00ff00ff00ffffff00ff00ff00ffffffffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030ffffffffccccccccffffffffcccccccc
  | 1, 9 => 0xffffffffcccc0000ffffffffcccc0000fafa0000fafa00000000000000000000ffeeffeeffaaffaaffeeffeeffaaffaaffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8fffafffafffafffafafafafafafafafaffffffffffaaffaaffaaffaaffaaffaa000000000000000000ff00ff00ff00ffffccff00ffccff00cccc0000cccc0000
  | 1, 10 => 0xccccccccccccccccccccffffccccffff00550055005500555555555555555555fefafefafefafefafefafefafefafefaffffffffffffffffcc88cc88cc88cc88fca8fca8fca8fca8fca8fca8fca8fca8ffaafaaaffaafaaaffaafaaaffaafaaa0000ffff0000ffff0000000000000000fffafffafffafffa0000000000000000
  | 1, 11 => 0xfa00fa00fa00fa00fa00fa00fa00fa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffaaffffffaaffffffaaffffffaaffffffffffaa0000ffffffffffaa000000ff00f000ff00f000ff00f000ff00f0fffffffffafafafa00000000000000008888cccc8888cccc8888cccc8888ccccffaaffffffaaffffffaaffffffaaffff
  | 1, 12 => 0xff00ff00ff00ff00f000f000f000f000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaafafafafafafafafafafa0000fafa0000aaaaffffaaaaffff0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 13 => 0xffff0000fafa0000ffff0000fafa00000000ffff000000000000ffff00000000ffffffffffffffffcccc0000cccc0000cccccfcfcccccfcfcccccfcfcccccfcfffaa0000ffaa00000000000000000000fffffffffffafffafffffffffffafffaffffffff0000ffffffffffff0000ffffaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 14 => 0x3333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc000000000000555555555555555555555555000000000000ffff0000ffff0000ffffffffccccffffccccffffccccffffcccc
  | 1, 15 => 0xcccccccccccccccc000000000000000000555555005555550055555500555555ffccffccffccffccff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00f000ff00ff00aa00aa00ff00ff00aa00aa000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffff0000aaaa0000aaaa0000aaaa0000
  | 2, 0 => 0xfffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffffffffffaaffaa0000000000000000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff55ff55ff00ff00ff55ff550000ffff0000ffff3333ffff3333fffffffffffffafafafaf0f0f0f0f0f0f0f0
  | 2, 1 => 0xf000f000f000f0f0f0f0f0f0f0f0f00ff00ff00aa00aa00ff00ff00aa00aafafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffccccccccccccccccccccccccaaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 2 => 0xff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000fffffffff0f0fffff0f0fffff0f0fffff0f0fffafffafffafffafffafffafffafffafffffffffff0fff0000000000000000000000000000000003333333333333333
  | 2, 3 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffff0000aaaa00000000000000000000000000000000000000000000ffffffffffff0000ffaa0000ffff0000ffaa0000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 2, 4 => 0xffffffffaaaaaaaacccccccc8888888805050000050500000505000005050000ffffccccffffccccccccccccccccccccfffffffffafafafaffffffff00000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00
  | 2, 5 => 0xffffffffaaaaaaaaff00ff00aa00aa00fffff0f0fafaf0f0fffff0f0fafaf0f0ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaaff00ff00ff00ff00fc00fc00fc00fc0033333333333333333333000033330000ffffffffff000000ffffffffff000000
  | 2, 6 => 0xfffcfffcfffcfffccccccccccccccccc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffaaffaaffaaffaafaaafaaafaaafaaaffffffffaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00ff00ffffffffaaffaaffaaffffffaaffaaffaaffffffffff00ff000000000000000000
  | 2, 7 => 0xff00ff00ff00ffffffffffffffffffffffccccffffcccc000000000000000000330033003300333333333333333333ffffffffcc88cc88ffffffffcc88cc88ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa000000000000ffff000000000000ffff0000
  | 2, 8 => 0xfffaaaaafffaaaaafffaaaaafffaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaffff0000ffff0000ffff00ffffff00fffac8fac8fac8fac8fac8fac8fac8fac8f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 2, 9 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000000ffff000000000000ffffffff0000ffff0000ffff3333ffff3333ffccffccaa88aa88ffccffccaa88aa88ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffaaffaa00000000ffaaffaaffff0000ffff0000f0f00000f0f00000
  | 2, 10 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa0055000000550000005500000055000000550055005500550000000000000000ffffffffffaaaaaaffffffffffaaaaaa0055ffff0055ffff0055ffff0055ffffff000000ff000000ff00ff00ff00ff00f0f00000f0f00000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 2, 11 => 0xffffff00ffffff00ff00ff00ff00ff0000000000005500550000000000550055ffffccccaaaa8888ffffccccaaaa888800000000ffffffff00000000f0f0f0f0cccccccccccccccccc88cc88cc88cc8800330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff00
  | 2, 12 => 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0fafafafafafafafac8c8c8c8c8c8c8c8ffffffffffffaaaa00000000000000000055005500550055ffffffffffffffffffffaaaaffaaaaaaffffaaaaffaaaaaaff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0fff0fff0f0f0f0f0fff0fff000000000555555550000000000000000
  | 2, 13 => 0xffffffffffffffffffffffffaaaaaaaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0f0f0f0f000f000f0f0f0f0f000f000f0ffffffffffffccccffffffffffffccccaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0ccffccffccccccccccffccffccccccccbbaabbaabbaabbaabbaabbaabbaabbaa
  | 2, 14 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeefff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffaaaaaaffaaaaaa00000000555500000000000055550000ffffffffffaaffaaffffffff00000000ffffffffc8c8c8c8ffffffffc8c8c8c8000000ff000000ff000000ff000000ff
  | 2, 15 => 0xffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffffffffffccffccccccccccccccccccffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffafa0000fffffffffafa0000fffafffafffafffaf0f0f0f0f0f0f0f0
  | 3, 0 => 0xffaaeeaaffaaeeaaffaaeeaaffaaeeaaffff0000ffff0000cc000000cc000000ffffffffffaaffaaff00ff00ff00ff00bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffff0000ffff0000ffff000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
  | 3, 1 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffccccc8c8ccccc8c8ccccc8c8ccccc8c800005555555555550000555555555555ffaaffaaffaaffaaffaaffaa00000000fcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff000000ffffffff00000000ffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 2 => 0xffff00ffffff0000ffff00ffffff000000550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000fffaf0f0fffaf0f0fffaf0f0fffaf0f0ffccccccffccccccccccccccccccccccffffffff05050505ffffffff05050505cccc0000cccc0000cc000000cc000000fff0fff0fff0fff00000000000000000
  | 3, 3 => 0xccccccccccccffffccccccccccccfffff0fff0fff0f0f0f0f0fff0fff0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000ff05ff05ff05ff05ff05ff05ff05ff05f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffafffafffafffaff00ff00ff00ff00
  | 3, 4 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff00ff00ff000000ff00ff00ff0000cccc0000cccc0000ccccccccccccccccffffffffffffff00000000000000000033223322332233223322332233223322fafac8c8fafac8c8fafac8c8fafac8c800000000050505050000000005050505aaaaffffaaaaffffffffffffffffffff
  | 3, 5 => 0xffff0000ffff00ffffff00ffffff00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaafffffffffcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8ff00ff00ff00ff00ff00ff00ff000000
  | 3, 6 => 0xffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffaaffaaffaaaaaaffaaffaaffaaaaaa0000000000ff00ff0000000000ff00fff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5abababababababababababababababab
  | 3, 7 => 0xcccccc88cccccc88cccccc88cccccc88ffffff00ffaaff00ffffff00ffaaff00ffaaaaaaffaaaaaa0000000000000000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000ccccffffffffffffaaaaffffffffffffaaaa00000000333333333333333333333333
  | 3, 8 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbbfffffffffffffffffafafafafafafafaffccffccff88ff88ffccffccff88ff88ffaaffaacc88cc88ffaaffaacc88cc88ffffffff00550055ffffffff005500550505ffff0505ffff0505ffff0505ffff0000000000000000ffffffffffff0000ff00ff00ff00aa00ff00ff00ff00aa00
  | 3, 9 => 0xffffffccffffffccffffffccffffffccffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcccccffffccccccccccccffffccccccccffffffffffffffff0000ffff0000fffffeaafeaafeaafeaafeaafeaafeaafeaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 3, 10 => 0xff000000ff0000000000000000000000ffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0ffffffffffffffff000f000f000f000f000f000f000f000fffccffccff00ff00ffccffccff00ff00f0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 3, 11 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000ffccccccffccccccffccccccffcccccc
  | 3, 12 => 0x3030303030303030303030303030303ffff0000cccc0000ffff0000cccc0000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffff000000000000
  | 3, 13 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffff00ffffff0000000000000000003333333333333333000000000000000033333333000000003333333300000000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000
  | 3, 14 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffcccc
  | 3, 15 => 0xff00ff0000000000ff00ff00ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300
  | 4, 0 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 4, 1 => 0xffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c02004005
  | 6, 0, 0 => 0x1012074020180560100a034150200560101c06c02024056010120280206805601012008190600560101200c170180560101600c02054056010030341502000604c040480300814604c04048030080160101200811020056010030081003c0560100e00c0d024056010030080803000602c0a008090200060100700c02018056
  | 6, 0, 1 => 0x1003008150202d601003008010142c6010160080906005604c0404802018186010030082b0200060101600c020a805601012074020a40560a01209c020980560480300810084056010030082503c0560101200c240180560101200c0208c056048030082208405604c04048030082060481f008090200560101c07815020056
  | 6, 0, 2 => 0xec0400c0205408601003008150e82c6010120e4240e0086010120dc02024086010030080103c05604c040580300809601003008090d805601003054080d00060101200c350180560101200c010d00560cc0b00c02018056010030083203c056010030c4020240560101200830060056010030082f01805601003008090202e6
  | 6, 0, 3 => 0x10120e40201842600c0205408084006010030081903c056048030080108405604c04048030082660100e00c350240560101200c020180060101200c190d0056010410700204005604c040480300840604c04048030083f60101200c020243e60101200c020f4056048030f002018056010120082606005604c0404803008306
  | 6, 0, 4 => 0x100e00c02024006048030081908405604c040480301834601041070020180560101600c020880560101200c021200560101200c0211c0560101200c46018056010030084502005604c0404802064186010020181803c0560104400c020240560101200c0209405601012018340600560100310c020180560101202802018056
  | 6, 0, 5 => 0x10120082206005604c040480300850613c03008150204e60101600c021340560104c00c0201805601003008150200060a01209c020180560100a00815020006010030083003c0560101612c0202405604802018180840560101200c020c80560101200c300d005604c0400c020180f6010030084a0200061240300809020056
  | 6, 0, 6 => 0x105916002024056010120080902057604c04048030082260101200c1e0180560101200c5601805604803008300840560101200c020205560101200c540180560580300809084056010030082603c056048030085301805604c1200c0201821601012008100600560101600c020180560101200c260d00560101214802144056
  | 6, 0, 7 => 0x4c0400c020640f604c04048030086260486100c020180560cc0400c0200405601003008600202c604c0404803064346010030183403c0560480300826084056010030082f0205f6010030085e03c05601002024081740560100300806170056048030085b0200560f043008090204261680400c0205400604c0404803008106
  | 6, 0, 8 => 0xc020180f0840560101200801060056010030086c0200560106b00c02054006010030082f1a805604803018340840561a41200c020184e6010680080902005601012148020180560101c078670200560101200c0d0180560100319802054006048030080902065604c040480300864601003008630bc0560100e00c1e024056
  | 6, 0, 9 => 0x101200c100d0056010030082203c0560106f00c020240860106e07002024056010020540806000604c1200c020642160106d00c020182c6
  | 7, 0, 0 => 0x404803008090e82c70005a0101200c021e4057000780101200c0201805700004048031dc66054057000040487600c020180570006904803008150204e70000404839024080d04270000400c020240803c0070005a0106d00c020242c70000400c750080903c057000041d002024081cc0570000404852008150200570005a00c020240f084057000040487200c020540570000400c021c40903c057000130101200c02024707
  | 7, 0, 1 => 0x3b0101200c0202408700004048030080603c0570000420403160020240570000404803200020240570001200c1502034084057000130101200c020247f7000040480319c080d0057000030087e0200f08405700013010121f403008097000040486b00c02098057000040487c00c020a805700004048030087b0207a7000040480a024080d0057000040480307002040057000040483909009020427000130480300853024087
  | 7, 0, 2 => 0x1200c0202487084057000041ac030243403c057000330107200c020240570000404803008060840570000401c030084a020057000040480300808218057000040480300809214057000130101200c022102a7000040e4020240803c427000040487c008090600570000400c0220c0803c057000130101200c540240870000404803008150148270000400c43024080d00570003301003198020540570005a0101200815060057
  | 7, 0, 3 => 0x5a0101200c0224005700004048030088f020057000040480309009020057000040480323802024057000040480300809234057000041b403008150202c70008c010030081502005700003008150200f0840570000404803024340148b70000400c0219c0803c0570000404803024342280570000404803008092240570000400c080a83403c05700004028020240803c057000040488800c02024057000330105200809020057
  | 7, 0, 4 => 0x980101200c020a8057000040480325c021a8057000040483900c020248b70000400c020240f0148b70000404803258090200570000404803008090209570000400c020240f2280570001200c020246a084057000040480300894020057000930101200c020a8057000121ac6100c02024057000130109204803008097000130101200c1e024087000130101200c56024087000910101200c0202405700004024080d01803c057
  | 7, 0, 5 => 0x4048580080906005700003008091fc0f084057000040480309c0201805700004278020240803c0570000400c021f8082740570009801012008090600570000404803024082700570000400c460240803c0570000400c020249b03c057000330106b00c02054057000980101200c0209805700004048030082a2680570000404803160020a80570009301012008090600570000403803008090142c7000040483900809264427
  | 7, 0, 6 => 0x404802024082a40570000404803008092a0057000040480300809020a77000040480229808060057000041040202408294057000040480300809014a47000330100205408060057000041041c024080d00570001200c02024210143a70001228c0300809084057000041b403008090200070000404803198022880570000428403008080a8057000040480328002024057000040489f008090200570005a0101200c02030057
  | 7, 0, 7 => 0x400c1c0080902000700003198020240f0840570000404803034080a8057000040486b00c0d02405700013010121f003008097000000101200c060d00560000404803008092bc05700004048032b8020240570001200c0202484084057000ad010030081502005700004048ac2ac080d0057000131680404803008157000041b41200c02018057000aa0101200c020240570000400c02054081382c70000401c0300815020057
  | 7, 0, 8 => 0x4048b600c0201805700004048030082a014b57000040480d02408060057000040480e00c090d0057000040480300809014b47010b300c02024080142c8000042b0022ac0803c05700004048030e0080d0057000b20101200c020640570000404803198021e40570003302c03008090200070001200c0202408084007000042c41200c02018057000330100300890020057000041b403198020242c700004048032c002018057
  | 7, 0, 9 => 0x690486b00c020244e70005a0101200c022e805700004048660081506005700004048032e409020057000b204c0404803024347000040486b00c060d00570000004c040480300819600004048032e0080d00570000404852008080a8057000040487200c020a8057000040486b148020240570000404803070020180570001301003024080d00f7000040486b00c022dc05700000010030080603c056000040480309038020057
  | 7, 0, 10 => 0x3302c0a008090200570001200c080a83408405700012028020240808405700004038030080903c057000c000c022fc0803c057000121ac03024340840570000404872008090600570000400c020e00803c0570000404803008092f80570000400c020242f02005700004048022f409060057000120e40202408084427000bc0101200c02024057000040486b00c022880570006904803008080a84e7000bb0101200c02024057
  | 7, 0, 11 => 0x1326004048030080970000404803008060144e70000310c02024080840570000430c0300809020057000b204c0400c020240f70000404802020a2060057000041ac030080603c05700004048030082a0148270003301003008080300570000400c022e00803c0570000400cc2008090202c70000404803008083040570001200c0219c080840570006904802024080604e70005a010120082a0600570001324c0404803008097
  | 7, 0, 12 => 0x400cc70082f0200570001200c02024210148b7000041b403008080a82c7000c604c0404803008097000130cc0400c02054087000041b46b00c020242c700003008080a80f08405700004048020241801482700004048c500c020240570006b00c020240f084057000040481d00815020057000130101200c020249a7000130101200c5800809700004048020240831005700012024080d0180840570000404803008060148b7
  | 7, 0, 13 => 0x404803008b726805700004048021e408060057000040486b0081506005700004048cd00c0202405700004048cc00c02024057000041b402024080602c700004048031f8080d005700002024080600f084057000040480332c0202405700004048030083826405700033010030341502005700004048ca07402024057000040480202408324427000040486b00c021e40570000404803008c80200570005a0101200c24024057
  | 7, 0, 14 => 0x404803090150200570000404803008093580570000404803354020240570000404803008d4018057000040480334c020240570002809c020240803c057000130101200c0d02408700004048d200c020240570000400c021f80803c057000120e43c008090204270000400c0205408014d170000404803024060d0057010122d80300809014d08000cf1681200c02024057000040480319802030057000040480300809014ce7
  | 7, 0, 15 => 0x40480302408378057000410700202408084057000130101200c022f40970000400c020240603c057000043741200c0201805700004048030080921c057000dc0101200c0202405700004048020240836c057000030f04300809020057000041041200c02018057000040480300809014da70000400c02024d903c05700004048d800c02024057000130101200c660081570000404803008d7020057000040486b00c02240057
  | 7, 1, 0 => 0x4048030087b018057000130101200c02020a2700004048030081538c057000b20101200c020540570001316804048030082a700004048e20080902005700004048e100c020240570000404802240080600570000400c020540803c0570000404803008e002405700004048030080937c057000130101200c020241970001301012148020240870000401c03008080a805700013010121c8030080970000401c6b00c02024057
  | 7, 1, 1 => 0xe9010030081502005700004048030247f0d0057000040486b00c02030057000130101200c02024827000040480e00c020180570000404803008060144270001316804048020241870000404803008093a005700004048b639c090200570001304803024080d02170000404803008e60a80570000004803008060840560000401c0202408060057000040480339402024057000122b0022ac08084057000040480300809014e47
  | 7, 1, 2 => 0x4048020200c06005700003008530240803c057000040480300815264057000280101200c020180570001300c020240803c21700004048660082a06005700004048032102a0d00570000400c02024ed0202c70001203803008090840570000404803008ec0200570001200c020e0080840570000404803198020880570005a0101200c020ac057000040480300809014eb70000400c020247003c057000ea0101200c02024057
  | 7, 1, 3 => 0x4048f400c020240570000400cf3008090200570000404803008093c80570005a01003008150142c7000040486b00c170240570000400c02024083c4057000130101200c021e40870005a010f000c0205405700004048ef00c020240570005a01003008090bc057000e900c02024083b8057000b204c1200c0202421700013010121ac030081570003302c03008b8020057000121ac03008060840570001200c022e008084057
  | 7, 1, 4 => 0x40480300806060057000040480319824024057000000101200c02088056000040486b3f40202405700004048fc0080902005700098010123ec020240570000400c022102a03c0570001301012008150201870000404802024083e8057000f904c04048030080970000404803008093e00570000400c02054083dc057000040480a0080902000700004048f600c020180570000400c540240803c0570000400c023d40803c057
  | 7, 1, 5 => 0x400c020bc15020057000040480300808418057000040480300809015057000130101200c024100970000440c1200c0202405700004048031d402024057000040490200c0202405700004248030080903c0570000400c1e0240803c0570000400c560240803c0570000400c0202408404057000040480340002024057000040481d008080a8057000040486b074020240570005a0101200c021ecff70000404803008093f8057
  | 7, 1, 6 => 0x4104a307002024057000130100700c020240870001200c021f80808405700004048030080942c057000044280300809020057000040486b0082a060057000040486b00c024240570004f04803008090204e7000000101200c02040056000040480300809420057000040486b00c02088057000040e4430080902042700004048ac00c02018057000130101200c022400870000404803008090200070000441c0300809020057
  | 7, 1, 7 => 0x40486b00c240240570101200c020240801511800004048030088d0a80570000404852008900200570001200c0202406084057000040480a00809020057000040480300808440ff70005a0101200c150d00570005a010030087e03c05700004048024240806005700004048030240843c057000040480300809438057000040480343402024057000040480300883020057000130110c0480300809700033010030082b020057
  | 7, 1, 8 => 0x400c02024084500570000400c43118090200570001301012198020241870000400c02054080140070005a010030081503c0570000404824024080600570000444c1200c02018057000043740e00c02024057000040491200c02054057000130101200c020200c70000400c4300809020057000041040e00c02024057000040483911809020427000130101200c660082a70003302c03008150200570000404803090080a8057
  | 7, 1, 9 => 0x1200c020247f084057000043c00319802054057000040489e008090200570000400c66008090bc057000040491600c0202405700004048030080926c0570000404802024e3060057000b20101200809060057000044481600c020240570000404803198020ac0570001200c02024700840570000404803008094540570000404803008e30a8057000cf1681200c02054057000b20101200c020a8057000041f0030080903c057
  | 7, 1, 10 => 0x1200c02024084704e70000404803008b80200070001200c022102a08405700013010121ac030082a7000040491b00c020240570000404803008990a8057000044680300809020057000040480300919020057000980101200c090d0057000130101207402024087000120f01c008090200570000404803008a80a805700004460020240845c057000040480e00c02004057000041041c008670200570000400c66008150142c7
  | 7, 1, 11 => 0x40483900838020427000130101200c0242408700004048030240848805700013010121ac02024187000040480302408484057000c0010030082f0200570000404802024990600570000400c02024084800570000404803198021ecff70001200c3c0081502005700004048030080947c05700004048030091e0200570003301003054080d005700093010030080903c0570000404803008090151d7000040480302434268057
  | 7, 1, 12 => 0x128048270080902005700004048030080949c0570008c04c0400c020540870000404803008094980570000400c023b4150202c7000040480a008b80200570004f0100300815020057000040486b00c020ac0570000400c02494150200570000400c020249a03c057001240101200c020240570000400c580080903c05700004048030080948c0570000400c021f87f03c05700098010030080903c0570001301012008080a8187
  | 7, 1, 13 => 0x404803008084b00570012b0101200c02024057000040492a008090200570000400c660087e03c0570000404803008150143a700004048a300c02054057000041ac03008150142c700004048020ac080600570000400c020bc080a80570000400c020547f03c057000c00101200c0218c0570005a0101200c02024007000043c06b00c02054057000041ac03008090bc057000130101200c240240870000404803008084a4057
  | 7, 1, 14 => 0x5a0101200c2a0d00570005a01012028020240570000400c0d0240803c057000040486b00c021ecff7000040487200c090d0057000130101200c02024e370005a010120e40202442700004048591980202405700004048032f4090d00570000400815020180142c700004048034bc02024057000044b81200c02024057000043c0020540806005700004008090bc080600570000404803008090152d7000040480300838020057
  | 7, 1, 15 => 0x40491200c020a8057000044d41c0080902005700004048030081502000700004048021ec08060ff700004048034d0020240570005a0100310c0202405700133010030080903c0570003302c03008080a80570000404802024084c8057000044c41200c020240570003302c6b00c020240570005a04803008150840570000400c660081503c0570005a0101200c0219c0570000404803020a20d0057000040483900809021307
  | 7, 2, 0 => 0x3302c02024080600570006900c020240803c4e70005a010030082a03c0570000404803008084f40570013c0101200c0201805700004048024ec084e80570000404803008094e40570000300815020214e005700004148020240803c057000040480300937020057000041c8030080903c057000040486b00c350240570000404802024630600570005a01012024340600570008c0113600c020240870000400c022f40903c057
  | 7, 2, 1 => 0x404803510020240570005a010020241803c057000040480350c09020057000041b403024080d02c7000041ac030087e03c057000040480300809508057000040494100c0201805700004048035000902005700003024080d00f0840570000404839008150204270013f010120e4020240870000404912008090600570000400c02020a203c057000044d40300815020057000130101200c020249970000400c02054080153e7
  | 7, 2, 2 => 0x40481502034060057000040087e0201803c057000980101200c020180570000400c0252015020057000b204c04048030081970000400c4300815020057000040494700c0202405700004048030087e02005700004048020254606005700004048031e4080d00570000400c020240f014827000980487600c02024057000045140300809020057000040480a00815020057000040480300809014d07000040486b00c150d0057
  | 7, 2, 3 => 0x404803008150148b7000980480300809084057000bb04c04048030080970000400c021e40803c057000040480300815228057000040494c00c02024057000041ac030081503c0570000404803008a8288057000040494b0080902005700004058b600c02024057000135280404803008097000330101200c020180570000404803008062680570000400c020200c0142c7000130101200c020ac0870001200c0202421524057
  | 7, 2, 4 => 0x404803009500240570003300c020540808405700004008150201803c057000040480353c090200570001301003008150202c700004048020241837c0570001200c3c008080a80570001200c020249a084057000121ac030f0020240570000400c02054085380570001200c580080908405700013010f000c020540870001301003008090bc087000045340300809020057000040481c118090200570000400c1c16002024057
  | 7, 2, 5 => 0x400c022400803c057000040480300809015557001540101200c02024057000130101200c02024637000131680404803024347000040480331c0201805700004048020246a06005700004048030080954c0570005a010122b0022ac057000040480319802024007000040495200809020057000120f00202408060057000040480311815020057000130101200d5102408700004048ca00c020240570005a0104107002024057
  | 7, 2, 6 => 0x4049590080902005700004048030200c0d0057000041041c00815020057000040480a198020240570001200c02024085600570005a0101200c020e0057000000101200c02004056000040487d00c0202405700004048030082a0143a70000404839198020244270000400c020255703c05700004048a300c020a8057000130101244803008097000040480300809558057000130cc0b00c020240870000400c021fc2a03c057
  | 7, 2, 7 => 0x1200c022f4090840570000400c4319802024057000041b4030082b0202c70000404802024180143a700004048a3008090600570001200c0202408570057000040486b00c0256c0570005a0101200c022e00570001200c660081508405700000010030081502000600004048030786702005700004048031980219c05700004008091fc1803c0570000404803008f5020057000131680400c020240f700004048022ac08568057
  | 7, 2, 8 => 0x457c1c008090200570000404803008080a80070001200c02020a2084057000040486b00c02024007000040480300809578057000045741200c020240570000404802024840600570000400c020200c03c0570005a048030082a0840570000400c660082a03c057000040486b00c02004057000130101200c15020347000130101200c0201805700013010030087e0200f7000121480202408084057000121c80300809084057
  | 7, 2, 9 => 0x40480300809598057000122d80314c090200570005a0101200c020256570001301003008150200f7000040480202408060007001640101200c020240570001200c0202421014827000040480e00c020540570005a048020241808405700004198020241803c0570000458c1200c0202405700004048021c4090600570000401c03008090202c700004048ac009620200570001200d6102408084057000040480300809015607
  | 7, 2, 10 => 0x4048030096e024057000040496d02408060057000040480a008080a8057000040486b00c2a0d0057000040486b0280202405700013048030f0020240870016c01003008150200570000400c020256b03c0570000404839008080a8427000045a81200c02024057000040486b0e40202442700004048d214802024057000b204c040480300815700004048025a4080600570000404803008095a0057000040496700c02024057
  | 7, 2, 11 => 0x40486b024340600570000404803008095cc0570000400c43008080a80570001200c021e408084057000041ac0310c02024057000040480202418438057001720101200c02024057000121ac03008150840570005a0101200c021f8057000130101200c020246a7001710101200c02024057000040486e00c020240570000407002024085c0057000040486b00c0219c0570016f0101200c020243a70006d00c02024080842c7
  | 7, 2, 12 => 0x4048030082a0148b70000404803199770240570000410c020240806005700004048030082a2280570000400c020257603c057000040494100c020248b7000041041c07809020057000041041c19802024057000041ac030082a03c057000120081502018084057000040480219c0806005700004048035d409020057000040497400c02024057000330100e00c0202405700004048080a83406005700004074020240803c057
  | 7, 2, 13 => 0x40486b00c460240570000404802024180148b70003301003008150200070000400c02054084e00570000404802024182280570000404802024085ed7a700004048ac198022ac05700004008080a81803c05700013010123d003008097001790101200c02024057000130101200c020243a70000400c024240803c057000041ac020241803c057000130101228c030080970001301003008091fc0f700004048035e002024057
  | 7, 2, 14 => 0x101200c020640560000404846024080600570000460c03008150200570000404803198020e00570013c0101200c02024057001820101260402024087000040480360002018057000130101200c02024847000040497f00c020240570017e04803008090200570001200c02240080840570002804827008150200570000400c0202415020007000040497d0080902005700004048030097c0200570000404803118080a8057
  | 7, 2, 15 => 0x41041c008080a8057000041046b070020240570000400c02025860200570000400c960240803c0570001200c3c00879020057000330100a008150200570000404803198022e0057000040498500c02024057000131681200c020242170001301003198020240f7000690101200c02018057000130101200c021c40970000404803009840a80570000400c020ac080142c70000400c240240803c057000b20101200c090d0057
  | 7, 3, 0 => 0x404803008151c005700004048ac1ac022ac05700004048030088428805700004048030087b0218b700004048030080962805700004048030087e1fc057000040481600c020240570001200c020200c0840570000400c02024e303c057001890480300809020057001880101200c0218c057000040498700c020240570001200c660082a084057000b2010030080903c057000040480303409020007000040480300809524057
  | 7, 3, 1 => 0x1200c0214c15020057000040483900809021907000130480300815020217000130101200c0219c087000c60101200c02024057000330100300815020057000040480309009264057000121980202418084057000130101200c080a834700013010120280202408700004048030080963c05700013010121ac03024347000040480319802638057000040480300809634057000040498c00c020240570000404803024990d0057
  | 7, 3, 2 => 0x40480315015020057000040480306c02024057000130106b00c020240f7000040480e00c020a8057000040499400c020240570000400c020249903c057000c00486b00c022fc057000040480300993020057001920101200c02024057000040486b00c020e00570001301012024080d01870000001012008060600560000404803008151fc0570000400c4300991020057000130100310c02024087000040480a03409020057
  | 7, 3, 3 => 0x40480e00809060057000c0048022fc08060057000040481c0780902005700004048020e008060057000040480366409020057000040499800c02024057000130101200c020248b7000b204c04048030082a70000465c020240806005700004048030ac080d0057000040480300809658057000130101200c020248a7000040486b00c022e00570000404803198021f8057000040499500c020240570001301003008080a80f7
  | 7, 3, 4 => 0x280101200c02098057000040499e024080600570000400c15020340142c7000130101200c46024087000040480300809674057000b204c0404802024187000043c003054080d00570000400c090bc080d0057000040486b00806060057000121ac030082a08405700004048022e008060057000690101200c020243a70019c04803008090200570001301002024080600f70000466c0300809020057000040499a00c02024057
  | 7, 3, 5 => 0x12008080a818084057000040486b00c0268c057000040480300809014b57000040491200c02088057000121ac0202418084057000ad0106d00c02024087000040480368802024057001330101200c0202405700004048030080968405700004048030087b0205f7001a00101200c0202405700004048030099f020057000042481200c020540570000400c020ac0803c057000040480307815020057000040480315815020057
  | 7, 3, 6 => 0x130104107002024087000040486b00c021f80570000404803584090200570005a0101200c020980570000405803198020240570000404839008790204270000404803024630d0057000c00101200c02018057000040480300808288057010b600c02054080142c800004048031dc66024057000130101200c0269408700004048031ec080d0ff7000040480b00c02018057000042cc0300815020057000040480300809021a47
  | 7, 3, 7 => 0x4048021f80806005700013010122b0022ac0870000400c020246303c0570005a010030243403c057000041ac4c00c0202405700004048036a402024057000040480332c240240570000400c021ec0803cff70000400c430087902005700004049a800809020057000040480369c020240570001304803198020242170002804827008080a8057000040480202408698057000280486b09c020240570001200c2402408084057
  | 7, 3, 8 => 0x133001200c022fc087000130101200c020e00870000404802024060600570000400c02024086bc057000040487c00c020540570000400c7e0203403c05700004048030087b18c057000b204803008090840570001200c022fc086b805700004049ad0080902005700004448030080903c057001ac0101200c026ac087000000101600c020240560000401c03008090200070000004c04048030080660000404803008096a8057
  | 7, 3, 9 => 0x40483900c0201805700004048030082a1c0057000040586b00c0202405700004049b600c0202405700004048032c0090219070000400c02024086d42c700013010121ac030080670000404803008096d0057000130101200c022e008700004049b3028020240570000404803118790200570001209c02024086c805700004048036c402024057000f90101200c020240570000404803008096c0057000130101203803008097
  | 7, 3, 10 => 0x1200c0214c080a805700004360030080903c057000980a01209c02024057000121ac03008530240570001304803008080a8217000130486b00c020242170000400c020bc08014ff70001200c0202499084057000040491212c02024057000331680400c02054057000000101200c020c00560000404803034b8020057000130101200c020640570000404803008086e005700004049b700c020240570000400c150203403c057
  | 7, 3, 11 => 0x400c020240f014e47001bc04802024086ec0570000404803150080a8057000120085302408060057000040486b00c540240570000400c02024086e80570001304802024080602170000400c021f815020057000042b0030082f02005700004049b300c0202405700004048030080955c0570000404803008090202d7001b90107200c02024057000930101200c0205405700004048030087f0a8057000040480202470060057
  | 7, 3, 12 => 0x400c021ec2f020ff70000404803600020240570000404803008152680570000404803160020540570001200c020ac080840570000404803008060142c70005a0101270002024057000040486b00c026fc057000030f0020240803c05700004048020247f060057000044301200c02024057000043c01200c02018057000046f81200c02024057000980101200c02054057000040480300809015bd7000040486b00c020c0057
  | 7, 3, 13 => 0x404803008097080570000404803158080a8057000f000c0205408084057000130a01209c02024087000040486b00c1e02405700003008090bc080840570000404803024340143a7000040486b00c5602405700004048a300c090d0057000130101200c021f8087001c10101200c0202408700004048022102a0600570000400c091fc3403c0570000404803008093980570000404854024080600570000400c020246a03c057
  | 7, 3, 14 => 0x4049c500c020240570000404803009680a8057000042481200809060057000040481e02408060057000040485602408060057000130101200c020240670000404803024840d005700004048030086002005700004049c400c020240570005a0101214802024057001c30101200c020240570000300815020210142c700004048030087b1a8057000042481200c020a805700004048a300c020400570000404803078080a8057
  | 7, 3, 15 => 0x404803024080d0007001c97201200c0202408700004048030080971c05700004048030341502005700004048b600c020880570000b00c02024085380570001200c02024630840570a00400c02054080142c8000040491200c020180570001200c021ec08084ff70000400c020240f0143a7000040480371802024827010122d803008090143a80000428c030080903c0570005a0101200c02288057000040483909009020057
  | 7, 4, 0 => 0x400c027300803c057000130101254802024087000124480300809084057000000101200c020980560000400c020248403c0570000400c020240872cd17000040480372802024057
  | 8, 0, 0 => 0x404803008090bc080160000480300809020180840580005a0101200c020246301600033c0404803008150200580000001012008080a818015c0000004048030090902005700000010121ac0202418015c0030004048031980202405800028048030080902021016000000040486b00c020a8057000040480300809020f7016000010120e4030081502005800000010120740202408015c001680404803008090142c80001200c02024ab02021016000168043c01200c02024058
  | 8, 0, 1 => 0x40480b1ac0300809016000011cf048030080902005800004048035dc02024080160006b0040480300809020058000280480309c02024080160000101200c02024086d4058000122b0030080902021016000000130101200c660080970000404803198020242a0160000101200c02025ce020058000000101200c2402408015c000101273403008090200580001200c0202408084053fe0000101200c02054080142c80000400c020240803cee016000010f00480300815020058
  | 8, 0, 2 => 0x40480374002024080160000101200c020240872c058000c00101200809020180160000101200c02024080140080005a0101200c020240f0160000101202c0202408060058000040483900c66008090160000101200c02024080147a8000c00101200c020202a016000300040486b00c02024058000131a40404803008090220000cc1202c0300809020058000000101200c02024e3015c0004c040480300809054088000002c8040480300809015c000101202c03008080a8058
  | 8, 0, 3 => 0x40480300909024080160000101200c66008090142c800004048036040202408016000010f00480319802024058000780101200c0205408016000010120e40202408014428000040480300809021d3016000000130101200c020202a70000004c040486b00c02025c00010122d8032c009020058000040486b00c020242a01600000004048030080926405700004048030087e0200f0160000101274803008090200580011304803008090202101600001003744020240803c058
  | 8, 0, 4 => 0x1003008090bc08015c0004c047201200c020240880005a0101200c02024050ea000010120e403008080a8058000040486b0e403008090160000101200c0205408084058000330101200c090203401600000004048030082b020057000041041200c0219c080160000101200c02024085ec05800028010120e402024080160000101200c020540803c058001280101200c02024080160007500404803008090200580000004c040480202408061c0001012008090202a060058
  | 8, 0, 5 => 0x5a0106d048030080901600004c040480b00c0202408800004049d800c02024080160000101200c0202408015d780008c04c0404803008090220000101200c02024086b8058000040491200c660080901600013c0404803008090200580003301003008090200f016000011d604803008090200580000446003008090200f016000010120e40202408060058000040480300925024080160000101200dd500809020058000000100300815020050b1c00000043c00300815020057
  | 8, 0, 6 => 0x43c012008090201801600016804048032c002024058000040480376802024080160000003302c0300809020057001d90101200c020240801600000004048030080918c05700000168040480302434015c0004cc00101200c020240880000404803008080a8050b2000010121ac03008090142c800004048270700202408016000724040480300809020058000000101200c021ec083fdc00010f004803008080a80580000404803008091fc0f016000010f00486b00c02024058
  | 8, 0, 7 => 0x40480300809021dc0160000101200cc70087b020058000040480300809021db0160000106d0480300815020058000130101200c02024080aa0000101200c660080903c05800004048031dc0202408016000168040480307002024058000001680400c020240f015c0016804048b600c020240580000400cc7008090200f01600004c040493600c02024088001881680404803008090160000101200809020180142c8000040480309c0205408016000000040491200c02024057
  | 8, 0, 8 => 0x1003008150200f015c00010122d8030081502005800013010120e403008090220000101200c02024080157a80001301003008090200f0160000101200cc7008ab0200580005a0101200c020248a0160000101200c66008091a805800004048032c00205408016000011350480300809020058000040480300809020054fa0000480300809020214e0058000000101200c1502034015c00010124486b00c02024058000130101200c09020340160000000400c021f80803c057
  | 8, 0, 9 => 0x4049e000c02024080160000100300809054080142c8001df0101200c02024080160000001200c3c00809020057000040480300948024080160001e00404803008080a8058000040480310c02024080160000101200c020240847005800078010121ac0300809016000010121ac7600c02024058001de0101200c02024080160000101200c020202a288058000b204c0404803008090160000cc041b4030080902005800004048030700205408016000010127740300809020058
  | 8, 0, 10 => 0x1820101200c020240801600004c0404803008090202c80000404803008380200510a0000cc0400c1c008090200580000404803008080a821016000010121ac03008090840580000404803008090214e01600004c043c01200c020240880000404803008150200513a000011e2048030080902005800004049e100c0202408016000048032c00214c09020058000780101200809020180160000101200c020202a03c058000040486b00c020240f0160000000404803008091a8057
  | 8, 0, 11 => 0x400c021f8090200f0160000101200de5008090200580005a0101200c021ec09016000000040480300809210057001e40101200c020240801600078c0404803008090200580005a01041048030080901600001012008092fc08060058000000101200c02024050e9c0000004048a300c02024057000041b41200c66008090160000101200809020180840580000001003008091fc0f015c00010121ac03008092fc0580003304803008090202101600001012008090201803c058
  | 8, 0, 12 => 0x40480300809020054c20000101200cc200809020058000040480309c020202a016000010121ac0309c02024058000000101200c0202408001c0016804048030080901442800004048030706600809016000010410481c00809020058000001681200c0202421015c000000400c660080903c057000690101200c0902034016000010120093b02408060058000000101200c021c409015c000480331c020240808405800004048030241502034016000010120e40300879020058
  | 8, 0, 13 => 0x101200c080a834015c00000040480a0080902005700004048030087b05408016000000040486b00c090d0057000131e00404803008090220000101200c520080902005800000010120e40202408109c000106d04803008080a8058000041b4121ac03008090160000a05a0101200c02024058000040482700809020180160001a40400c020240803c0580000400c02024150200f0160000104104803008150200580005a0101200c02024ab016000010127980300809020058
  | 8, 0, 14 => 0x1012024080d018015c00168040480300809060058000040495f00c02024080160000101200c0205408014428000000100310c0202408015c000101200cb0008080a8058000130101200c020240803e000010121ac032c002024058000041b41200809020180160004fc040480300809020058000040480300809021e70160000001200c0205408084057000000101200c0219c08015c0004c1200c0202408084058000040480300809021100160000101200809020186ec058
  | 8, 0, 15 => 0x41d01200c02024080160000a0040480300815020058000000101200c020240522dc0004c0404803008092fc08800004048031dc0205408016000010122c00202408060058000000101200c020248a015c000101200c1c008080a8058000040486b00c1c008090160000000400c020202a03c0570005a0101200c02024053fe000010122d803008080a8058000000106b00c020240f015c00010122d86b00c02024058000130101200c02024080860005b0040480300809020058
  | 8, 1, 0 => 0x41041200c66008090160000101200dd100809020058000047a41200c02024080160000101200c0205408060058000040486b00c020240522e00001003008090200f45c0580000404803008080a80513a000010121ac03008090144e8000040480300809020730160000101200c02024085c00580001200c0202408084057a20000101207002024080600580005a010122b003008090160000101200c02025620200580000001002024080600f015c00010122d80202408060058
  | 8, 1, 1 => 0x40498300c02024080160000100b00c020240803c0580000404803008080a9eb016000000041041c008090200570005a0111304803008090160000101200c660087b02405800004048ac00c020540801600004c040480309c02024088000c00101200c09020340160007a80404803008090200580000404802024080600513a0000101274002024080600580000404803008090215a0160000cc04048030080902000800004048030080902138016000010410480307809020058
  | 8, 1, 2 => 0x404802024085ec1801600030004048030087b0200580001200c0202415020210160000101200c0202408015ed80000004c0404803024080d1c00000000101200c020180560000404803024080a8340160000101200c66008092ac058000040480300809020057b200000004048ac008ab0200570003301012028020240801600004c041b41200c02024088000c001003008090200f0160000101200c02024ed0200580000404803198020240510a0000001200c6600809084057
  | 8, 1, 3 => 0x4c0400c020240803dc000101200dee0080902005800013010122d8030080902200001003008090202a03c05800004374121ac03008090160006b0130101200c0202408800000010120380300809015c00000c004803008bf0200570000444c1200c02054080160000104104803008080a8058000000101200c020e008015c00010410486b00c02024058000130101200c02025ab02200004c04048032c002024088000280101200c66008090160001a41200c0202408084058
  | 8, 1, 4 => 0x400c020240803c9d0160000001200c020202a084057000040480319802024053fe000000121ac030080908405700004048030087b0202a016000010121ac030087b024058000040480319802024180160000101200def0080902005800004104120080902018016000010120e403024080d0058000002c8130101200c02025c00000040486b00c02018057000c00101200c022ac080160000000404803008b8020057000130101200c1c00809022000010124600300809020058
  | 8, 1, 5 => 0x280101200c020202a016000010f004803024080d005800028010121ac030080901600001012008090201801442800004048fd00c020240801600000012008090201808405700004048ac00c6600809016000010121ac03008092ac058000040e403008090200f01600004c0404803008090204e8000330111300c0202408016000010120087b024080600580000404803008080a80510a0006e45a0101200c02024058000040486b0380300809016000010121ac0300809014428
  | 8, 1, 6 => 0x10122d80300809020050b2400010121ac0300809060058000043c003008090200f01600000028048270080902005700004048b300c02024080160000a0040480202408060058000000101200c021f808015c00750130101200c0202408800004048f61ac030080901600004c040480360402024088001f10101200c020240801600001012008092ac080600580000404803024080d0050b200001012074030080902005800004048037186600809016000011f00480300809020058
  | 8, 1, 7 => 0x330101200c022e00801600004c041041200c0202408800004048030083802408016000010122b003008080a8058000040480202408060053fe000010122b06b00c02024058000c00480300809020210160000101200809020180157a8000047c81200c02024080160000101200c02024086c805800004048031980202470016000000040480300809018057000040486b00c02024053fe0000101200c97198020240580000404803008080a81801600001003008090200f0142c8
  | 8, 1, 8 => 0x4048037d4020240801600000013048030080902021700004049f400c020240801600004803008090202a084058000931680404803008090160000101200c0202408015e880006904803008090200513a00004c04048030087b0240880005a0101200cfb008090160000000404803008091c0057001c904c0404803008090220007cc04048030080902005800004048ac00809020180160006f0040480300809020058000040486b00c0202406016000260280101200c02024058
  | 8, 1, 9 => 0x4049f600c020240801600004c280101200c020240880007801003008090200f0160000101200c023b415020058000000101200c022102a015c000cc5a0101200c020240580000404803008090200564200004c0404803008092ac0880000404803024080d00f0160000111304803008080a80580000444c121ac03008090160002605a0101200c020240580000400c020240803c053460000000404803008091fc057000130101200c020240810a0000001200c0214c09020057
  | 8, 1, 10 => 0xe901003008090200f0160000cc0404803008150200580005a0101200cc70080901600004c040480300809020ff80000400c02024bf0200f01600004c0404803008090201880000400c020240803c210160000101200c02025f9020058000040480300809021f8016000000042481200c02024057000000101200c5602408015c000101200c021f809020058000047dc1200c02024080160000106d00c02024080142c8000120e4030080902021016000011130480202408060058
  | 8, 1, 11 => 0x168040480300815015c00011fb0480300809020058000041b41200c090203401600004c5a0101200c02024058000040480331c0205408016000608130101200c020240880a0040480300809020050b2400168040487200c020240580000404803090020240801600004c04048ac00c02024088000040480300809020c90160000480300809020210142c8000047e81200c02024080160003c01200c02024080840580000400c1c00809020050b20005bc5a0101200c02024058
  | 8, 1, 12 => 0x40480319858008090160000101200809020181cc058000040480300809020a50160000101200c020240845c058000040480307009020340160000101200c0239c090200580000001003024080d00f015c00010740480202408060058000041b403008090200f01600024c040480319802024058000047f41200c020240801600004c0444c1200c0202408800000010121f00300809015c000100309c020240803c05800004048037f002024080160000483900c3c00809020058
  | 8, 1, 13 => 0x2000101200c0202408016000000040480300809268057000000101200c5800809015c000480300809020217fc05800000260040480300809015c000106d04803008090202c80008c0101200c020240801600004803008090200f0840580000400c1c008090200f016000010b600c020240803c0580000024c040480300809015c00011130485200809020058000047f81200c020240801600004c040480300815020058000330101200c6600809016000010032c0020240803c058
  | 8, 1, 14 => 0x4049f600c0205408016000168690101200c020240580005a0101200c02024150160000cc0404803008080a805800033010121ac0300809016000010121ac03008092680580000404a0100c02024080160000106d048030082b020058000042041200c6600809016000010124d8030080902005800098010121ac030080901600001003008090200f0144e80000400c020240872c0f01600000033010030081502005700004049411ac03008090160000101200c020202a015ec8
  | 8, 1, 15 => 0x40486b00cc70080901600001113048030089002005800000010121480202408015c00000040487200c020240570000404803008090200562e0000000404803008bd0240570000404803198020240520a0000104104803024080d0058000ad0101200c02024080160000101200c02024081382c8000000101200c6600815015c0004c0404803198020240580000401c1200c02024080160000103900c430080902005800033010120080902018016000300040480331c02020058
  | 8, 2, 0 => 0x101200c0202405209c000101200c090203401442800000168040480202418015c000101231c02024080600580000004803024080d021015c00010120e403118090200580000410403008090200f0160000101200c7b024080d00580006d0480300809020210160001a4040480300815020058002030101200c0202408016000000040480300808288057000001a41200c0202408139c000005a0101200c020a8057000040480331c020202a016000048030080902021808058
  | 8, 2, 1 => 0x130101200c020202a01600001003008090200f01442800013010121ac0300809016000000041b403008090202c70001200c1c00809020210160000cc0400c0202415020058000280101200c09020340160000101281003008090200580000000c020240803c21015c00048b600c02024080840580000400c021ec090200f0160000101200c092ac080d00580001200cb000809020210160000101200c24024080144280000404802024080613a01600033c040480300809020058
  | 8, 2, 2 => 0x404803024080d0180160000101200c0202408016068000130cc0404803008090220001a40404803150090200580002801003008090200f0160000000404802054080600570000404803008090200517e00004c0404802024080600580000404803814020240801600001003008092ac0803c058000040480302802024080160000101200c6612c02024058000000101200c021e408015c00010120e4030080902042800000010121ac0300815015c0001012448b600c02024058
  | 8, 2, 3 => 0x130101200cc7008090220000000401c03008090200570000404803008090200534600001003008090200f014ff800004048ac00c09020340160001a40404803198020240580000400c02024080600f016000000040480300890020057000040480319802024150160000101200c02024990144280000404a0800c02024080160006f0040480202408060058000c01680404803008090160000cc040480303409020058000040480381c02024080160000101200c0902034014ff8
  | 8, 2, 4 => 0x40480300809021ff0160000104100c1c00809020058000048281200c02024080160000000404803008080300570000404803008080a9f8016000010122b0030087b020058000000101200c660082a015c008240404803008090200580000400c021ec090bc08016000300040480300815020058000042b003008090200f0160000101200c021ec08014ff8000040480300809020a2016000000131680404803008097000040480b00c02054080160001680404803008090a8058
  | 8, 2, 5 => 0x4048b60e40202408016000830040480300809020058000780101200cb002408016000048030087b024080840580000444c03008090200f0160003a404048030080902005800004048a300c1c008090160001a40404803008080a805800004048ac00c022ac08016000000130101200c0205408700069010121ac0300809016000010121ac0300809054058000040480382c02024080160000000404866008090600570005a010120e403008090160001041200c0202408084058
  | 8, 2, 6 => 0x101200c024ec090200580001200c02024080840510a000010120e41c0080902005800069010120080902018016000010120080905408060058
  | 9, 0, 0 => 0x101200c0202408014ff80101200c02024080600580a00404803008090200580101200c02024ab0200580101200c02024080144280001200c02024080840570101200c021ec090200580104104803008090200580101200c02024080144e80101200c1c008090200580000400c020240803c057010122d803008090200580101200cb0008090200580000404803024080d00570106d04803008090200580101200c2700809020058
  | 9, 0, 1 => 0x101200c02024080a80583000404803008090200580101202c03008090200580000404802024080600570000404803008080a8057000040486b00c020240571a40404803008090200580101200c020241502005800004048031980202405700004048030081502005704c0404803008090200580005a0101200c020240570101200cc7008090200580cc040480300809020058011130480300809020058010122b00300809020058
  | 9, 0, 2 => 0x101200c02024bf0200580101200c02024080840580101200c020240803c0581e00404803008090200580101200c02024080142c8010f00480300809020058010120e40300809020058000130101200c02024087
  | 10, 0, 0 => 0x40480300809020057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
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
  | 0, 0 => 0xffe0000000fffff000003ffff80000f0f0c0c018187e18100061bcffffffffffc000000000000000000000000001ffffffffff8000000001fffe000fc000ffc003ff007f800ff00ff001fe0001fe1f87e3f000000000000c0c0000000030c01ffc000000000000000000000000
  | 0, 1 => 0x1fffffff00000fffffc00007f87800000007f999000001ffe580000000000000ff0000ff0fc3f0001ffffffffff8787fffffffe18ff0000000000fffff00000000000000000000007e0007fe001ff80003c0787878700f0f3f0f0c003cfe61e33333335c6665c666571996ca
  | 0, 2 => 0x1fe01fe003300003303f0c87e07800000007fff9000001ffff803c0000000000f0f000000003ce00003030303007879f8786001e7f30000000000ffffffffffffffffffff00000007ffff800001ffffc003ff878078c00f0ff00f300031e6003030303006061c060400186c2
  | 0, 3 => 0xffe0001ffffc000ffc00000ff80000ff0000001fe0000001f87e3f0007fff8003f0003ff000ffc01fe0000000001f8000000007fe00000f1ff98000e3ff2e30003fcff7f000c0c0c0c018187e18100061b0800606060600f0f3f0f0c003cfe7ffc0003ffe07ffe007ff801ff00
  | 0, 4 => 0xfc000ffc000000000000f0f0c0c01e1e7e1e180061bcc007ffffffc0c0c3fffff0030dfe003fffffc007f80007f87e1f8fc001e1e181803030fc302000c379800f0f0f0c01e187e1e100079bcffffffffffc0000000000fffffffffcfcfcfcff878607879ffe180c
  | 0, 5 => 0xffe000000003c3c00000000f3807ff0000000000007ffffe00003fffff878787000000000000000001ffc000000000000000000000000f01e1e1e1c03c3c00000000f38007f0f0f0f1fe1e181e1e7ff8603000787860600c0c3f0c080030de6003fffc001ffffffffffffe00ff
  | 0, 6 => 0xffe0001ffffc000ffc003ff007ff87fffffff80006fffffe00007fc007f8066000ff0000cc0fc3f1f9ffc03fc03ff807fff80781e0703ffe0000000fffffffffffffff80000ffffccd018187ff9940061bfc3c00000003f000000000ffc0001ffc3c3cfcff9f9e079fbffe790c
  | 0, 7 => 0x1e1e181803c3cfc3c3000f3f9878ffffffd000000000000000003ff80000003f3f3c00000ffcf2000000000001f8001ff8000000000001ffffffffffffffffffffffff878ccccccd000000000000000003fffffffffff0003ff000ffc01ffe03ffffc3807879f8786001e7f3
  | 0, 8 => 0x1ffff81803030fc302000c379800ff00ff000000000001f8003f3c00787878c0f0f00f0f3003ce181e00000001ffffe000007fffe00ffe0000000fc000000003ff0000000ffff000000000000000000003ffffff8003fffffff000ffffffe00000000000787800000001e700
  | 0, 9 => 0xffe0000000ffffffffffc000000000000000000000000000000000000000000000f0c000000003cc01ffc0000001fe664000007ff9600001ff98000e0000e30003fc007f780000000001e1e0000000079c00007fffffffffffc0000000001fe003c3c303006061f860400186f3
  | 0, 10 => 0x1fffe00003fff003ffc00ff80000ff00ff001fe0001fe1f87e3f3c078787873f0f0c0f0f3ffc3018003fc03fc007f80007f80000000000000000003fc0003fc0000000000ff000007e000000001ff803f000786060600c0c380c080030de4003c303c3007879f8786001e7f3
  | 0, 11 => 0xf01e1e1e1c00000000000000000000f0f0f0e018187e1e180061bcfffffff80000ffffff000003ffffffc0000000060600000000186000fe1e1e1e303c3cfc3c33ff0c06078ccccccd7ffffffffffc665b28007fe60003f00038c000ffc01fc1e00000001c7fe4000007f9fe00
  | 0, 12 => 0xf01e1e000003c3cfc000000f3f9878ffccffd71ff9719ff5fe7fbf800000000000000000000ffffffe003030303006061f860400186f3001818181803c3cfc3c3000c361000c0c0c0c01e1e7018100079f080000000003fcccbffcca0000001e0000000000787800000001e700
  | 0, 13 => 0x1ffffffffffff000003ffff80078ffff0007fff97fe001ffffbffffffffffffffffc00000ffffe01e0000000000787800000001e7000f1ffff99aff332fff32bffcb7f800f0c0f0c01e18701e100079bcbffffffffffffffffffff00000000000003ffff8000007ffffe0000
  | 0, 14 => 0xf01fe01fe003ffc003fc3f0fffe00000000007f9997ff99400000003c7fffffff8ffcbfffffff3fdffffc0003fffffffe007fffffff00ffe000000003fff00000000ff8007800000007ffff800001c6658003c6666666b8fcfbfcfcee332d95e1c00cc00a3801a398028060101
  | 0, 15 => 0xf1fffffffe3332ffffff8ccb7ff80fffffff81e1e7ffffe0079ffc3c00000003ffffc00000ffffe001e33333335fe665ffe6571996caffffffffff03c3cfc3c3000f3f9f80fffff0e000000000000000003c07878787000003f000000001e6003fc03fc1fffffffffffe1f8fc
  | 1, 0 => 0xf1ffff99ae3332e3332bffcb7f87f00000007e1e181e1e7ff860003c7fffffeb8cccb8cccae332d941ff3f3f3f7fe7e7c7e7dfff9ecef01ffffe1c03c3cfffc3000f3ff878ffccffd000000000000000003ffffe67febfffff8cffaffffffc003c303c31c7fe5c67fd001e6f2
  | 1, 1 => 0xf00000000003c3c00000000f380078ffccffd71ff9719ff400000003f80000003fcfcc00000fff3c01ffc0000001fffffffffffffffff0f1ffff99a00000000000000000787333333280000000000399a4d43c7fffe6680c0c3f0c080030de61e3ff33ff5fffe5c67fd7fffefe
  | 1, 2 => 0xff1fff9ffee3ffeff3ffbfcffff800fffffff81fe0001fe1f87e3f3fffffffffc000000000000001ffe0000000000787800000001e7000f1ff99ffaffffffffffffcff7f078ccccccd7fffff19995c665b2bc399999997fffffffffffffffffe03c003c000787800780001e7f0
  | 1, 3 => 0x1fffe01ffc000ffc03fff007f800ffffffffe0007fe001ff803fc007878787000003f0f0c00001e7ffc03fc03ff807fff80780000000f1ffff99ae3332fff32b8ccb7ff8700003328066680066a001a4003c7fffe66b8cccb8cccae332d941e3ffff335fffffffffffff96ff
  | 1, 4 => 0xffffe01fe0000000000000000007800000f0e01e1e001e180079c03fffffffffc0fffffffff003ffffe1c00cc00a000000000000000000f1999999aff332e3332bffcb6507f00000007e1e1800001ff86003ff80000003ffffc0f0f3ffffe001e00000001c7fe5c67fd7f9fe00
  | 1, 5 => 0xf0ffffffff00000fffffc7334ff800ccc0ccc01ffe7e1ff9c065b28007ffffffffffffffffffffffffe03ffffc39ff879fff867ffe7ff001e1e000000000fc0000000079f870033002ffffffffffffffffffff807ffffc0fffffffff003fe061ff3333335fe7e7c66657ff9eca
  | 1, 6 => 0xf0fe1e1e7d03cfdfc3cf400f7f9800ffffff07ffe07fffe1fffe3fc3fe7e7e7ec000000000000000001e33333334000000000000000000000000000fffc0000003fffc00078ccccccd7ffffffffffffffffffff8786063ffffff0c08fffffe7fffffffffe07f80007f87e1f8fc
  | 1, 7 => 0x3c3cfc3c3000000078700000028000680000a00004003c7e7e666b8cccbfcccae332df61e3f3f3335fffffffffff1996fb0f1ffff99affffffffffffffffff80c0c0c0c01e1e7e1e180079f08007fffff800ff0000ff0fc3f1f9e00000000007879f8786001e700
  | 1, 8 => 0xf01ffe1ffc03ffcfc3ff3f0ffff878ffccffd7ffffffffffffffffc3c7e7e666bfcccbffccae332df7fffffffffe07ffe007ff801ffffffe0000000fffc0000003fffc007ffffffffffe000000001ff800003f87800783f0f0c000f0ffc3019e03c3c3c39ffffffffff801e7f3
  | 1, 9 => 0xf000000000ffffffffffc00f38007800000000000000000000000003c7fffe66bffcfbfffcefff2dfe003ffffc31ff861fff847ffe6ff0f1ffffffae3ff2e33febfcff7f078ffffccd7f9997ff995ffe5bfc00000000000fffc00fff003fe01e03fffc0000787800000001e700
  | 1, 10 => 0xf01e1e1e1c03c3cfffffc00f3fff8700003328e6668e666a399a4d43c7ffe7feb8ffcbfcffaff3fdfffffffffffe06061f860400186f3001ffe199803330fc3323f0cb7f878ffccccd7f999719995ffe5bf8007ffffffc000000000000000001e3ffffff400000000000000000
  | 1, 11 => 0xf00001ffa03ff2003fe800ff007ff00000007e01fffe01e0781c03ffffffe66bfffffffccaffffffe1e00000001fffffffffffff9600ffe0001fe003fff003fc000ff80078ffccffd00000000000000000000787878700c0c3f0f0c0030de61e3ffffffffe665ffffffff96ff
  | 1, 12 => 0x1fffe00000000000003f0007e07fcfcfcfdf1999719995c665b283c7fe67feb8ffc800000ff3fc001e3ffffffe000000000000000000f1999999ae3332e3332b8ccb65000ffffffffe0007fe001ff803fc3c7fffe66bfcccbffccae332d941e3333333407f80007f870190c8
  | 1, 13 => 0xf00000000fffff000003fcff000000000000000007ffffe0000003fffffffffc0f0f000000003ce01e03c3ffc3e07879fff87801e7f30f0000000000000000000000000078ffffffd7ffffffffffffffbfc007fffffffffffffffff00001fe1e33333335c7fffc67fff19ffca
  | 1, 14 => 0x1e1e1e30000003c3cc0000067f8fffffcf7ff9f7fff9dfffdfffc07ffffffc0f0f3f0f0c003cfe61e33333335fe665ffe657ff96ffffe000000003ffc000003f0ff8078733333328e6668e666a399a4d4007ffffffc00003fffff00001fffffc3c3c39ffffff87867fffff3
  | 1, 15 => 0xf01e1e1e1c000000000000000007873333332806668e666a001a4d7c07ffff873f0003ff000ffc01fe003fc00001f8001ff8007fe00fc0019998000fc000ffc0038c00657ff0000fff81fff801ffe007fc003c6666666bffffffffffffffffe1e00000001c6664000007199600
  | 2, 0 => 0xf000000000ffffc000003ffff8007f0f0f0007e1e181e001ff860303c7fffe668000000000000000001e33333335c7e7dfe7e7719f7fb0f19998000fffffffc0038ccb65787ffff332fe0007fe001ff9a7fc007ffffffff0f0ffffffffc31fe1e3ff33ff407f80007f87e1f8fc
  | 2, 1 => 0xffe000001ffc03fffc03c0f03818780000ccd01fff801ffe00658003c7fe67feb800038c000ff001fc1e33333335fffffc66657ffffca0ff9f9f9fbe3332e3332bffcf677ff00000007ffff8000000079c03c0787878700f0f3f0f0c003cfe61e333ff33fc6665ffe67f1996cb
  | 2, 2 => 0x1fffe00000000ffc00000007f87800000007f9997ff995ffe58003c7fffe66b8cccb8cccae332d94003ffffffe00001fffff80000ffffffe01fe0fffff003fc3fffffe078ffffffd7fff97ffff5ffffbfc007fffff80000000000000000000000000001f878607879ffe180c
  | 2, 3 => 0xf1999999ae3332ffffff8ccb7ff80f0f0fff81e1e7e1ffe0079fcc3c0000000000000000000000000000000000000000000007ffffff0f00000000fffff000003ffcb007ff00000007ffff800001ff80003c0787878700fffff0fff003ffe6003ffffffff8001fffffffe00ff
  | 2, 4 => 0xf1999999a03c3cfc3c3000c36178700000000e0068000000180403fff87878700f0f3f0f0c003cfe61e3ff33ff5ffffffffff80000000f19999fffe3332e33fff8ccb657ff00ff0007e01fffe0000781c0fff807f807ff0003ff00003c0006003ffffffe00001ff80000000ff
  | 2, 5 => 0xf1999999afc000ffc0038c0065078ff00ff07ffff801fe1fe7fbf03c66666668000000000000000001fc3c3c3c7f8000078007fe000c0f1ffff99afffffffffff8ccb65000ffff000000007e0001f8003fc3f8787878ff0f0c00000ffc30000000000001ffffffffffffe0000
  | 2, 6 => 0xf01ffffffc03c3cfc3c3000f3f980000000007ffff800001ffffc03ff80000003fffffff000ffffe001e3ffff335c6665c66657f996fe0f1ffffffffffffffffff8ccb7ffff0000fff81fff801ffe007fc003c7fffe66bfffffffccafff2dfe003fffc00000000000000000000
  | 2, 7 => 0xffe0001ffffffffffffffffffffffff0f0f0e0000000000000000003f8000078ff0f0c0f0f3ffc3018003c3c3031ffffffffff80186f3fffe1e1fff03ffffc3ffc00fff9f800000f0e01e1e001e180079c003c000000038ccc800000e332c01ffc000000000000000007ffff00
  | 2, 8 => 0xf1999999affff2e3332bffff65078ccccccd71ffff19fffc665b2bff80000003ffffc00fffffffe00003ff33c31c7861c67847f9e6fe001fe01fe003fff003ffff0fffe078ccccccd71999719995c665b2bfffffffffffcccbffccafff2dfe003fc03ffe07f80007fffe1f8fc
  | 2, 9 => 0x1fffffff03fc0003fc3f0fc7f800fffffff8000000000000003ffff80000003ffffc0f0f3ffffe180033333031ff879fff8671986ca001ffe0000fc000fc0003ff007f878ccccccd7ffffffffffc665b283c7fffe6680000000000fff2dffffc000000007f80000007e1f800
  | 2, 10 => 0xf1fffffffe3332e3332b8ccb65787000000000666800000001a403c380001994000000000000000001e33333335fffffffffffff96caf0ffffffff00ccdfffffc0034ff80000000007e0007fe001ff803fc00000000000ff0000ff0fc3f1f81e3ffff335c6665fe66571996fb
  | 2, 11 => 0xffffffe000fc000ffc003ff007ff87000033280000000000001a4003c60606063ffffff0f0ce332d85fffffffffe00000000007e1f8fcf01e1e1e1c03030fc302000c37987f00000f1801e18001e60006000007fff8003f0003ff00000001e7fffffffffe00000000007fe00ff
  | 2, 12 => 0xf1fe01980ff332003303ffcb7e078ffccffd01e18701e100079bcbffe666666800000000000000001e1c0000ccbfffffffffffffffff0f1999999afffffe3332bffcb65000ffff000000007e000000003cc007fffff800ff0000ff0ffff1ffe1ccccccca00000000000000000
  | 2, 13 => 0xfffffffffffffffffffff8ccb65078ffffccd01980001981f8643f00000007f800ff0000ff0003f001fffc3c3c39ffffffffffffffff30f1999999ae3332ffffff8ccb65078cc00cc07ffff801fe1c665b23c0787878700fffff0fff003cfe61e33f3f335fe665c7e657ff96ce
  | 2, 14 => 0xf01ffe1ffc03fc0003fc3f0fc7e078fcfcfcf719997f9f9dc665bec007f807f800ff0000ff0fc3f1f81e3ffff335fe665c66657ff96caf0e000000000000000000733480078ffffccd7fffffffffe00000000078607863ffffffffff003cde40000003ffe00000007ff8000000
  | 2, 15 => 0xf00000000ff3320000038ccb0000000000007fffffffffe007fc00007fff8003f000000000ffc01f9e03ffffc3807879f8786001e7f3ffffffffff03fff003ffc00ff807ff0000fff8000000000000000003c00000003ffffffffffff3fc001e3ffffff407f80007f87e1f8fc
  | 3, 0 => 0xf1f9f999aff332ff332bffcb7dfff00000000000000000000000003c7fffe66bf0003ff000ffc01fe1e33333335fe7e7c7e7df1996caffe0000000fffff000000000000000ffff0007ffffffffffffffffc0000000003f0003ff000ffc01fe003ffc3ff007fe1f87fc7e1feff
  | 3, 1 => 0xf1fffffffe3332e3332b8ccb7ff80f0c0f0c01e1e701e100079fcbc39999999400000733351ccd26a1e3ffff335fe665ffe650000000f01ffe1ffc00000000000000000078ccccccd7f9f9f1f9f7ffe7b380000000003ffffffffff0000001fe3f3f3f3dfffffffffff19f7fb
  | 3, 2 => 0xffe0000000fffff003fffffff8078733333328066680066a399a4d43c6666666bffffc00000e332c001e3fc03fc1fffe4007f87fffefcf01e1e1e1c03c3cfc3c3000f3f9f870033002ffffffffffe0180407c00000000000000000000000000003fffffc000000000000000000
  | 3, 3 => 0xf01fffffff03c3cfc3c3000f3ff800ff00ff001fff801ffff87e3f03fe66667ef8cfcf8ccfbe333d940000000001ffffffffff81e0703ffe0000000ffc3c000003fff380787ffff002fe006ffe00bff807fc007f807f800ff0000ff0ffffffe1e3ffffff5f8001ff8007fe00ff
  | 3, 4 => 0xf0ffe67fe503fc0003fc3f3fcfefff000000001fff801ffe007fc03c0000000000f0f3f0f0c003cfe7ffffffc000000000000000000000f01e1e182fc30203c30bff0806078f0c0f0c71ff9701e11fe7fbcbc380198014000000000000c02021e3ffffffffffffffffffffffff
  | 3, 5 => 0x1fffffff03ffffffffc00ffff87f0f0f0f180000000001ff860300078780003f0003ff000ffc01e7e03c3c3c39fffffffffffffffff000000000003c3cfc3c3000f3f9878ccccccd71999719995ffffffc007fe07fe00fff3f0ffcfc3fdfc003fffc001f8001ff8007fe0000
  | 3, 6 => 0xf1ffff99aff332000003ffcb00078f0f0c0c7f9997e1811ffe5bcc000000000000003fffff00001fe1e33333335fe67fffe67f1f97cb0f1999999aff332fff32bffcb657ff0000fff80000000000007fc03c3ff807f940ff3400ff5fc3f3f81ff333f337fe667c7e65f1f96ca
  | 3, 7 => 0xf01e1e181803c3cfc302000f3f9878ffff0007ffffffe001ffe5bfc3c6666666800000000000000001ffc0003fffffffffffff801ff00000000000003fff003ffc000000000fffffff800007e1e1800003cfffe666666bfffffffffffffff941fc3c3c3c7f878607879ffe180c
  | 3, 8 => 0xf19f9f9fbe3332e3f3ef8ccb677ffffffffff1ff9719ff5fe7fbf8007fffe063ff0f3fff0cfff0dfe003c3c3031fe665ffe6500186f3f0e0000665ffffffffffc003480787fffffff8e006fffffe01807fc0000000003ffffffffffffffe000033330001f8001ff8007fe00ca
  | 3, 9 => 0xfffffffe1cffffffffc33ffffffffffffffff81e1e7e1e180000003c07ffffff3ffff3ffffcfffffffe03c3c3c3807879fffff801e7f3ffffffffff00000fffffc00007f878fffcccd719997f9995fe65bfc0000000003ffffffffffffffffe0000000001ffffffffff8000000
  | 3, 10 => 0x780f0f0f0e7fffffe1e180079fcfc0000000000fff000000fc3fe00003fc03fc1fffffffffffffffffffe000001f0003f00003c000380000ffff0007fe1e7ffe19ff803fc007ffffffc0ff03ffffffc3f1ffffffc03ffe07ffe007fffe1fffc
  | 3, 11 => 0xf01ffffe1cffffffffffffff3ff800ffffff07fffffffffffffe3fc0000000003ffffc00000ffc000000003fc03e00001ff80780000030000000000fc03fffc03c0f0381800ffff0007e0007fe0000000003c078787873ffffffffff0000001e03c3c3c39ff879f87867ffe7f3
  | 3, 12 => 0xfe001e003fc00303c00c0f000078000000007ffff8000000079c03fffffffffff0003ff0000000001fffffffffffffffffffffe1f8fcfffffffffffffffffffffff007fffff0f0f0e7ffff800001ffffc00007f807f83fff0000ff0ffff1f9ffffffffffffffe000000000000
  | 3, 13 => 0xffffffffff03ffcfc3ff3f0ffff800fff0ff001fe07e1fe1f87e3ffffffff8000000000000000000001fc3c3c3c6000000000000000000000000000fc3c303c3cc000000000ffff0007fffffffffe0000003fffff87ff3ffffff0ffcffffffffffffffffe00000000000000000
  | 3, 14 => 0xffffffffe0fffffffffc3fffffff80ffff0007fe1e7fe001fff9ffc0078780003f0003ff00000001e7ffffffffffff879fff867ffe7ffffffffe000ffffffffffffffffffffffff0007ffff800001ffffc000078780003ffffffffff00001e7ffffffffffffffff87867fffff3
  | 3, 15 => 0x1fffe00000000000003ff007fffff0f00007fffffe0001fffffcfffffffffffffffc00ff0ffffff8003fffc001f8000000007fe0000001fffe000fffffffc003ff007ffff00000007fffffe1e19ffffc03fffffffffc00003f000000001e60003c3c001f8000078007fe000c
  | 4, 0 => 0xffffe01fe003fc0003fc3f0fc7e7ffff00ff0000000000000000000007ff8000000003f0000fc001ffe03c3c3c39ff879fff86001e7f3f01ffe1ffcffffffffffff0fffff80f0f0f0e000000000000079fcffffffffffffff03ffff0ffff1fffffffffffffffffffffffffff00
  | 4, 1 => 0x1ffffffffffffffffffff801e7f3001e1e0000fc000fc0003ff0079fffffffffffffffffe001fffffffffff807f83ffffffffffffffff9e000000001ff878000007ffe700
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffdaaabfffffa9a88f0f0c0c13a1a7e1a104ae9fcffffffffffe4aaae4aaaf92ab801112aaaaaafffffffffffa4000ac445fffe000fd554ffd543ff51ff911ff00ff025fe012bfe1f87e3f144282820209d0d1200002574ea7ffffffffff2555725557c955c00
  | 0, 1 => 0x1555555700000b7fffc0000562fa55554447fbbb240001ffedd4c88ff807f812ff0095ff0fc3f1f81debebebefb07876ffffed418ac8880000000fffff480001200000222ffff0007eaaa7feaa1ffa8fffc4787878709f0f3f0f0c257cfe63e33333335c6665c666571996ca
  | 0, 2 => 0x223fe01fe04bfc0257fc3f0fc7e3fb55555547fffb240001ffffd4fc4282828209f0f120000257cea722383838384f879f878612ba7f300000000006d5546d5541b551fffff55555547ffffa40001ffffd4d2af878078c95a5ff05a325577e6a2343430304e869d060412ba7d3
  | 0, 3 => 0x3335554aa8fd554ffd54120ae56111ff0055025fe012aaa1f87e3f3337fffd55fffffffffffffd47fe8895554001faaa8900007fea3533f3ff98aa8ebff2e75543fcff7f288f0f0c0c13a1a7e1a104ae9fcc44606060609d0d3b0d082574fe77740003ffe05556005578015c00
  | 0, 4 => 0x15554000fd554ffd541200056688f0f0e0e13e1e7e1e184ae9fcd447d7d757c9d0d3fffff2574ffeccffffffc1b7f816fff87f5f8fc591f5f591ab7636feb62895d3f9b88f0f0f0c13e1a7e1e104af9fcdddaaaaaaa00000000000b7ffea7ddcfcfcfcfb17962797bed4580c
  | 0, 5 => 0xffeaaaaaa8b7ebf480002dfffa9fff55555544955592aaa125572b3fffffffffe4aaae4aaaf92ab801ffd555555125556000004955c00f11e1e1e1c27c3cd8283095f3a98770f0f0f1ec1e181e1e7b50603344787870709f0f3f0f0c2574fe799bfffeaafffffffffffffea3ff
  | 0, 6 => 0xbba0001fff6ffff6d7ffdb5ffffc04aaaaaab80004dbfffe00002b088ff806e812ff0095dd0fc3f1f9bb803fc03f6807fb500781e0703fffffffffffffffffffffffffffa88fafac8d13a1a7ffbb44ae9ffdfdaaaaaaa3fffd920000ffffea75dc3c3cfcfb17960797bed4580c
  | 0, 7 => 0x511e1e181827434fc342095d3f9ffffffffffc9555c9555f2557002bb82828a8362f2c00000da8b001112aaaaaafffffffffffa4000ac00000000006d5546d5541b551ffcfceeeeeefc9555c9555f0445003fffffffffffffffffffffffffffeabffffc396f879fd7865bfe7f3
  | 0, 8 => 0x555ffff818b7434feb422dfd3f9911ff00ff025fe012bfe1f87e3f3c42d2d2d2c9f0f12f0f3257cebfffd5555551ffffe900007ffff53ffeaaaaaa8fffff480003ffffa9a22ffff000480004940012500003ffffffaaa3fffffff550ffffffe22101010104e8689000012ba753
  | 0, 9 => 0xfffffffffffffffffffff6aae56444aaaaaabc9555c9555e0000001c4282828209f0d120000257cea7ffd5555551ffffe900007ffff53041ff98000e9550e75543fc517f788f0f0f0e13e1e6c14184af9d4e2200000003ffffd200004800001b33ebebabf6fd7ffd7d792ba7f3
  | 0, 10 => 0x445fffe000900009280024a0000555ffaaffbedff5dbfffff87e3f3c4787878712a5a245a5c4828818447fc03fc097f804aff86c158ac8895555557dbfebb7fffd200056222ff550007eaaa36aaa1ffa8ffd44786860609d0d3b0d082574fe6623c303c304f869d878412be7f3
  | 0, 11 => 0xf99f5f5f5f92aab92aabc00a200288f0f0e0e13a1a7e1e184ae9fceeed5552aa00aaaedf550002b959ffd55555516fd7e900005bfff538674b4b4b427c3cfc3c324a0c504fceeeeeeffffffffffffd665bb9117fee8003f5553bd550ffd47fe7e55511551d7fe4800007f9fe52
  | 0, 12 => 0xf11e1e0a0827c3cfc140095f3f99f9ffccffd75ff973bff5fe7fbfa225555555e4aaae4aaaf25546a622303030304e869d868412ba7f3911c1c1c1c27c3cfc3c3084c371088c0c0c0c13a1a7418104ae9f4e225555555fffffffffff4800159f33ebebebf6fd7fb555792be753
  | 0, 13 => 0x155555576d554daaabdb551a9bfbffff5547fffb7feaa1ffffffffffffffffffffff6aaafffffea7eed55555516fd78900005bfff535f5ffff99aff776fff76bffdbff988f0c0f0c11e18721e104a79bcbffffffffffffffffffffdaab9588895556aaffaaa890557ffea353
  | 0, 14 => 0xf33fea1fe86fffc6d7fc3f5ffff840aaaa8897fbbb7ffbb490002b0fcfff77fffaffcbdffffff3fdfdffd5557fffffffe90557fffff53bba0000aa802aab00000000ae004fc44444447ffffa40001d66590a7c7676767b9fcfbfcfcee332dd581800cc00a2801a310028060101
  | 0, 15 => 0x1f1ddddddfe3332f7ffff8ccb77788fafafaf93e1e7ffffe4af9ffc7c22222223bddd920000ef76ea63e3bbbb335feeedffeed75996eeffffffffffb7ebffebebedffff9faafffff0e494144954192551003c4787878709f0f3f0f0c257cfe7557feabfeffffffffffffe1f8fc
  | 1, 0 => 0x5f5bbbb99ae3332e3332bdfdbed8770f0f0f1ec1e181e1e7b506031fdffffffebceecbceeeaf3bbd943ff3f3f3f7f67e7c7e7dfdd9ecef11f5f5e1c27c3cfffd7095f3ff9f9ffccffd415514115552457003ffffeeffebfffffbdffaffffffe723eb23eb5d7fe5ceffd369e6fe
  | 1, 1 => 0xf54aaaaa08b7c3c480002dff3a99f9ffccffd75ff973bff5b4572b07fa2a2a2a3ecfcd00000fbb3c85ffd5555551ffffedaaa87ffffff5f5ffff99a9222292a22a4a8a00303111111000000000000299a4457d7fffe66add8dbfad8ab7f6fe6fefff77ff5fffeddeffd7ffffff
  | 1, 2 => 0xff3fff9ffeefffeff7ffbfdffff911ffaaffba5fe05bfffff87e3f3fffffffffe4aaae4aaaf92ab801f3141414116fd7e9000012be753bfbffddfffffffffffffffcff7f4fcccccccd7fffff59995d665b298188888881b5551b55507ddd7ffe23c143c104f878d878012be7f3
  | 1, 3 => 0x445fffe017fd554ffd57fff51ffa22ffffaabfeaaa7fffffffa8ffc005050505000002d0f0c0000141bb803fc03f6807fb500781404001f1dddd99ae3332f7f76b8ccb7750500003328044480044a00120017d7fffe66bccccbceccaf3b2d95bfbffffbbffffffffffffffb7ff
  | 1, 4 => 0xffffffffff92aab92aabe4aae007885050f0e13e1e2414184af9d4eeed5557ffc0aaaedffff002b95981800cc00a200122100280400005f5bbbb99aff776eb332bffdbed87705050506c1e1800001b506003ffafafafafffffd2f0f3ffffebe7e7ff33ff5d7fe5ceffd7f9fefe
  | 1, 5 => 0x607777777700000b7fffc5334dec98eee0eee37ffe7ebff9d265bb8005555555db5553fffff6d547ffeabffffc39ffaf9fffae7ffe7ff401e1e000025414fc14009551f9e060033002beaaebeeaaadba8ffeee80557ffc0aaae4aaaf002b8003ff3737375f67e7c66657dd9eca
  | 1, 6 => 0xf1be1e1e7d27cbdfc3cb495f7f9b33ffffff07ffea7fffe1fffeffc7fe7e7e7ee48a8e0a8ab92a38013f3333333525557044454111400666aaaaaa0fffd4480003fffda98f8ccccccd77bbb77bbb5deedffffffafaeae3ffffff0d08fffffe7ffffffffffb7fd76ffffff5fcfc
  | 1, 7 => 0x801414141427c3cfc3c3000005040400000028000480000a00000017c7e7e666b9dcdbfcdcae776ff7bf3fbfbbbffffffffffff7bb7ff5f5ffff99aff776fff76bffdbfff88f0f0f0e13e1e7e1e184af9fcfbbffffffdf6ffaedfffffebf1f9e23c3c3c384f879f878612be7f3
  | 1, 8 => 0xf33ffe1ffc6fffcfd7ff3f5ffff9f9ffccffd77ffb77bff5feffffd7c7f7f666bfdddbffddaef76fff7740003ffe05556005578015c00ffeaaaaaa8fffff480003ffffa9fffffffffffffffed555fffffd4c3b8782878360f0c050f0da83019f33ebebebfffffffffffb6be7ff
  | 1, 9 => 0xf99f5f5f5fffffffffffdb5f3ff9f955445544155100000124570037d7ffff67bffdfbfffdefff6ffeeabffffc31ffae9fffac7ffe7ff7f7ffffffafbff2f7ffebfeff7f6feffffeeffffffffffffffedffc000000000000000000000000001eabfffd4116f879b50005bfe753
  | 1, 10 => 0xf11e1e1e1c27c3cfd7d7095f3ffd0500003328666686266a189a4d5fcfffe7febbffdbfdffaff7ffffffffffffff6fd7ffd7d7dbffff3531ffe19986f774fd7763f5dbffafaffddccd7fbbb77bbb5ffedffc005555555c000024aaaf0000000fefffffff525545255554955c00
  | 1, 11 => 0x3b20001ffa02aa2002aa800ae006ee00ff00fda01fed401e0781c0fffffffeeebfffffffddafffffffbfbffffbbffffffffffffffb7ffbba0001fe802aab002a8000ae005fdffeefffc9555c9555f245700044707070708c0c3d0f0c2130dc4bebffffbbffeeedffffffffb7ff
  | 1, 12 => 0x445fffe000d9540b7d543fa507e0ffcfcfcfdf99d9f1d9d7e767b28fcffe67febaffcb08aaaff3fca43e3bbbbbbf0444525557c1114009f9ddddddff3bbbf3bbbf8ccb65222ffff0007eaaa7feaa1ffa8ffd7d7fffe66bfdddbffddafbb2ddd3f3bbbbbbfb7fd76fffff5194ec
  | 1, 13 => 0xbfaaa88aa8fffff480003fcff29000aaaaaab800005bfffe00002b3fffffffffedfaff6aaafb7ffea7e23c3ebc3e4f879fd78792be7f35f4aaaa888922220000024a8a007ffffffffffffffffffffffffffe225555555fffffffffff48001583e33333335c6665c666571996ca
  | 1, 14 => 0x14141430000003c3cc0000067fafffffcf7ffbf7fffbdfffdfffc47d7d7d7c9f0f3fafaf257cfe63e33333335deeeddeeed77bb7ffffeaaaaaa8fffff480003ffffa9b03111111006222062220399a4d4000000000000000955500000159fffd7d7d79ffffff87867fffff3
  | 1, 15 => 0xf11e1e1e1c0282890283000a2005052222332804448a666a0012093d57ffff873ff5f3fff5cfffcffe88bfffc001faaa9ffaa87fea3ff041dddc000fd554ffd543ac417719900005540000000000000570027e7777777fffffffffffef76fff3f11111111e7776800007199642
  | 2, 0 => 0xf76aaaaaa8ffffc480003ffffa98770f0f0506c1e181e0a1b5060337f7ffff77e4aaae4aaaf92a28003e33333335cee6dde6e573bb7fb9f9dddc888fffffffd543accb77323ffff1107eaaa7feaa1ffbaffc005555555d20502dffff48001597f7ffbbfffb7fd76ffffff1fcfc
  | 2, 1 => 0x998000001f2403f48003c050381cdc0000eef8155580155e0045000fcffe67febaffcb9dffaff3fdfc3e33333335deeedd666577bb7db1f79b9b9bae3332e3332bcecf657ff55555547ffffa40001ffffd4fe67d7d7d7edfafffafaf257cfe63e333bb33fc6665e7667f1996ca
  | 2, 2 => 0x1555400000000b7d5400000562faffffccd7fbbb7ffbb5ffedfff7f7ffff77fceeefceeeff3b2d95112aaaaaaf255576ffff80000acffffeabfe8fffff6d7fc3ffffffbfbffffffd7fffb7ffff5fffffffbbffffffde4aaae4aaaf92ab00000000000009028002828240000c
  | 2, 3 => 0x1f1999999ae3332e7776b8ccb77788f0f0faf93e1e7e1f5e4af9fce7e222222224aaac0000082228000000000000000000000012aa353dfcaaaa888fffff480003ffdba9fff55555547ffffa40001ffffd4fc4787878709f0f3f0f0c257cfe688bfffeaaffaaa9fffffffea3ff
  | 2, 4 => 0x9f9ddddddfb7ebffebebe8ccb7160600110000a0068400000180407fffafafaf2dfafff0f0cb7fffe77f7ffbbfffffffffffffed15cac1f19999ddfe3332e33bbf8ccb656ee00ff0045a01fed40000781c0f77007f807ed00ff6a00f03c0e06002aaaaaae000016ffff80000ac
  | 2, 5 => 0x9f9ddddddffffffffffffaccb775fdff44ff47ffffb6bfe1fe7fbf87c7777666a4888a4a88a82228001dc3c3c3c7b078607879ed4180cdfdffffddffffffffffffeecb77222ffff0007eaaa7feaa1ffa8ffc3b8787878f60f0c0a0a3da8300199bfffeaafffffffffffffea3ff
  | 2, 6 => 0xf77ffffffcb7ebcfebeb2dffff9800000000036aaa240000daa8d4fffffffaaa3fffffff550ffffffebebffff335f6ee5efeed7fdb6fe9f9ddddddffffffffffffaccb775ddaaaafffc9555c9555e00570037f7fffe66bfffffffddafff6fff99bfffeaaf2555725557c940000
  | 2, 7 => 0xbba0001fff6ffff6d7ffdb5ffffffff5f5f5e49555c8141925570002a8000078d20f0c050f34803019b33ebebabfffffffffffb6ba7fffbbe1e1fff27ebffc3ebc95fff9d880000f0e0141400141800510017d2aaaa223cccc900000f3b2c84eed555555000000000005bfff53
  | 2, 8 => 0x7f7bbbbbbaffff6eb332bffffedcfccccceeff1dddf19ddfc665b2bffaaaaaaa3ffffd20000ffffea66a3ff33c31d7ae1cefac7f9e6fe223fe01fe04bfc0257fc3f0fc7e2faddddccd79999719995e765b2bffffffffffffffffffffffffffe447fc03fee97f804affffe1f8fc
  | 2, 9 => 0x223fe01fe04bfc0257fc3f0fc7e0000000000000000000000000003ffaaaaaaa3ffffd25050ffffebf2a3bbbb839ffaf9fffae75986ee445ffea000fd554fd5543ff51ff8f8ccccccd77bbb77bbb5d665bb95d2aaaa2200000000000b7f6ea7ffd5555551b7fd6000007f5fc50
  | 2, 10 => 0x1f1ddddddfe3332f3bbbf8ccb655050000110004448000000012002828000199402224002250009001bfbffffbbffffffffffffffb7ffa0b555577700889b7fffc00245622255550007eaaa36aaa1ffa8ffc88aa802a812ff0095550fc3f1f8bebffff335eee6dff6e57bfb7fb
  | 2, 11 => 0xffffffeaa8fffffffd543ffffff90100001100000000000000120027e72727273ffffff0f0ceb32dc4eed555555000000000005b5fc50f11e1e1e1c27c3cfc3c3095f3f985500000f1801418001460006001117fff8003f5553ff550ffd47feeed555555000000000005bfff53
  | 2, 12 => 0x5f5feab988ff7766d7743ffdbff9f9ffccffd51f59731f556e7fbcbfffffffffe4aaae4aaaf92ab8014140000ccadbbbadabbab6aebffdfdbbbb99afffffeb332bffdbeda22ffff0005aa0a7f4a016fa8fcd99ffaaff812ff0095ff0ffff7fec0c444444000000000000844800
  | 2, 13 => 0xfffffffffffffffffffffeeef772faffffccd6dbb15bfbb5fd6d3f088d5007f812ff0095ff0482b159fffffffffffffffffffffffffff1f1ddddddfe3332f7ffff8ccb774fcee44ee47ffffb6bfe1d665bbbe678787d7c9fafff0faf257cfe63eb3f3f335f66e5c7e6d7dd96ce
  | 2, 14 => 0xf33ffe1ffc4bfe8b57ff3f0fe7e0f8ecececf719997b9f9dc665ba999ffaaff836ff0095ff0febf1f8bebffff335feeedf76657ffb7db606222222000000000000533488efeffffeeffffffffffffb5452b2e67d757d7fffffffffff6d3cdfc0000002aae00000005578000000
  | 2, 15 => 0x1f08888888ff776480003accb21444aaaaaabffffffffffe90002b1117fff8003f5553ff550ffd47fffbbffffebf6fd7ffd7d7dbfe7f3ffffffffff92aab92aabe4aae005dd0000fff8155580155e0057002fefff77fffffffffffffff3fdfcfefffffff5b7fc56fffd7f5fcfc
  | 3, 0 => 0x5f5fbfb99aff776ff372bffdbfdfff55555545bf5fa400016fffd4f7f7ffff77ffffffffffffff6ffe3f33b3b3b7f67e7c7e7df5996ceffeaaaaaa8fffff4800036aae00222ffff0007eaaa7feaa1ffa8ffc0000000001b5551b55506d547fee67ffc3ff0dffe9faffc7ebffff
  | 3, 1 => 0x1f1999999ae3332e3332b8ccb65788f0d0f0c13e1e761e104af9fcd8199999994000005333514cd26abebffff335feeedffeed6d514acf33ffe1ffc02aa8902ab240ae000f8ccccccd759b971b9b5d665b3b337fffd55fffffffffffda80159ff3fbfbfbffffffffffff7bf7ff
  | 3, 2 => 0xffeaaabffffffff482abfffffa9f0711113328044480044a299a4467e7777777ffffff6aaafeb32c84feffd57fd1fffecdaff87fffffff55ebebe1cb7c3cfc3c32dff3f9e46aabbaabffffffffffe91806b7c4282828209f0f120000257cea6ccffffffc125501255504955800
  | 3, 3 => 0xf11e1e1e1c27c3cfc3c3095f3f9d55ff00ffba5ff592bffff87e3f07ee66667ef8cecf8ccebe333d95112aaaaaafffffffffffa4a03afffeaaaaaa8fffff480003ffffa9e26ffff002feaaeffeaabffa8ffc88ff807f812ff0095ff0fd7f7fefefffffff5fffedffffd7ffffff
  | 3, 4 => 0x627fe23fe04bfc0257fc3f3fcfeddd0000fff8155580155e0057003c4282828209f0f1b0500257cfe7ffffffffff2555725557c955c000e41e1e182d834203c34b6a08061f9f5c4f5c75ff9721e11fe7fbc90100088000000000000000c02023e3bbbbbbfdeeedffffff7bb7ff
  | 3, 5 => 0x1555555700000b7fffc0000560330505050000000000012506001117fff8003f5553ff550ffd47ffe23c3c3c38dfaf9fafae36be7ff0000000000254146c14009551f98f8ccccccd71999719995ceedf6eccfff07ff1bfff3f5ffcfd3fdfc88bfffc001faaa9ffaa87fea3ff
  | 3, 6 => 0x5f5ffff99aff776daa22bffdba9afaf5f5c4c7fbbb7e1a11ffedfcc0000000000000009555000001583e33333335ce66dd666571b97cb5f5ffff99aff776fff76bffdbff99900005540000000000000570028aff807f952ff2495ff5fc3f1f83fb333f337e6667c7665f1d96ca
  | 3, 7 => 0xf11e1e1a1827c3cfc342095f3f9efeffff4447ffffffeaa1ffedffd7d6eeee66a4888a0888a92a2801776aaabfffffffffffffa415cac888000155702aab002abc000000000aaaaaab800005b5f5e0000283ffffffffffffffffffffffffffe0cc141414090280028286d4180c
  | 3, 8 => 0x1f19d9d9dbe3332e3f3ef8ccb677ffffffffffdffdfbffffff7fbfb557ffff073ff5f3fff5cfff4ffeb23ebeb235feeedffeed36ba7ffa8b5555777ffffffffffd202456606aabbaab8a006dffffe01806b40000000001b5551b55506d547fe88bfffc001faaa9ffaa87fea3ff
  | 3, 9 => 0xfffffffebcffffffffd73ffffffffffffffffdbf5fff5f5f2557283ddfffffff3ffff3ffffcfffffffe23ebebebe4f879fffff92be7ffffffffffff92aabb7fffe4aae562f8fffcccd77bbb7fbbb5feedffe225555555fffffffffff6d547fe0000000000daaa8daaa824000ac
  | 3, 10 => 0x444aaaa000900000000024a00007ccf0f0f0e7fffffe1e18daf9fcfccaaa82aa1bfff120000fd7fea6447fc03fc0dffa8daff87ebfbff998000001f0002b00003c000200622ffffa0a7febe7ffeb9ffa8ffc88ffd57fdd2ff02dfffffc3f1f9777fc03ffe97fd64affffe1fcfc
  | 3, 11 => 0xfddfffff5fffffffffffffff3fff77ffffffbffffffffffffffefff332aaa8003ffffd20000ffd46a600002a802e00001250078000000000000000024014480000050181a22ffff0007eaaa7feaa1b5002b3e67d7d7d7fffffffffff4828959eabd7d7c39ffaf9f87867ffe7f3
  | 3, 12 => 0xcc001e0039000302800c0a00007cc50505047ffffa40000daf9d4fffffffffffffffffffffdaab959ffffffffffffffffffffff5fcfcfffffffffffffffffffffffffffffff5f5f5e7ffffec1419ffffd4d99ffaaff83fff51b5ff0ffff7fffffffffffffffffb5557ed55c00
  | 3, 13 => 0xfffffffffffffffffffffffffffb11fff0ff037fea7ebfe1fafefffffffffaaa24aaae4a00092ab8001dc3c3c3c72050605051c9418000881414143d83c303c3cd200006666ffffaabfffffffffffb5002b3fffffafff3ffffff5ffcffffffeeed555555000000000004955c00
  | 3, 14 => 0xffffffffe8fffffffffc3fffffffaaffff5047febe7feaa1fff9ffd007d7d0003f5553ff5506d547fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5547ffffed4001ffffd4f227d7d555fffffffffff6d547ffffffffffffffffffd7d7ffffff3
  | 3, 15 => 0x444aaaa00000000000002df51a9ffff5f55547fffffe0a01fffffcfffffffffffffffffffffffffffe88bfffc001faaa9b50007fea353ccdfffe000fffffffd543ff51ffffff5f5f5e7fffffe1e19fffffcffffffffffedfafffafafb7fffe60883c3c001b0280078286d4000c
  | 4, 0 => 0xffffeabfe8dbfeb257fc3fafe7e7ffff55ff4495558015412557001007ff80001b5553f5550fd547ffe23ebebc39ffaf9fffae36be7fffbbfff5fffffffffffffff5ffffb885050504000000000004af9d4fffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 1 => 0x1fffffffffffffffffffffffffff445ebea000fd554fc1403ff51f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffea95555411ffaf8900007ffe753
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 525 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 525 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 525 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 525 then wireAt i else 0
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
  | 6 => 109
  | 7 => 908
  | 8 => 618
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8848f5f17f8eaca07c347a39792f912b781a2c8a7770511176f7d5c675a5dada756753ca72eeee7272c38ca86fe5dad56bf32ad66aebf5e6694428846824406f67b21be36720cb8f64d6f59764cfb34264731598640de0116344fa585bc528bb5861831f56bd675151e198755191480d4e571a5c4e52724d4b71dfa84ae0826f4575b8ed4283636c40a34ca63dfe97ab3d2ad4bf380b7c6337a5665c3638095d3497019e32f4d7cf32af76882da5bb162a3ebafa282dc507272431d2265faba324d8077c23d20f75217067392102853f1e16f1201beb46b718a4f2b017dea81e115946a0109f91cb0f42895c07d02ca505aed4160549c06c00c81b92008dc618
  | 6, 1 => 0xfe6bee6dfc20b5edf97cee42f82ac7b1f6c38893f5e3bec7f43bb046f42f9dc3ea3b5abce8438673e445ac0edfd7dfabdf026020ddb4c4c7dbb1cdc0d0d970c8cfa19bacce356180cccc7291cc83c197c93cc506c87d71b7c85d81aac63c0ad2c5be434fc4fe7073c2f08aadbc808102bb7b8236b97b41f6b4c29927afa18480adfc73a0ad374532a5e60416a13a4e2da12a092aa03ae73b9bec60869acd71129abcd2dd97ec637e96ba2f3095ae41dc8a6ef255
  | 7, 0 => 0x115dfbf910f0ded710d0e74110c2f50510b7f35f1090d4930f944e600e657e930e1b05030e15d18c0d757c760d65691d0d2eb4f20cbe7aec0c51f0e90c33e2950b9cd77b0b4d23150b20270b0ac65b250a91bd830a61ec200a5779500975d7d208ff991c08ff05a50854b3340846faa1082364b4079798d6076ca8b50758499e07392e7e0703f3cf067b72fa06702c4b062261d5061b55f705e56fe5057cac940508f76c04c274a204bc783904a619a8046c664304149159036ac188034829b80301737f02df34f902bc34270285c8da025be68501dfd2d501dd0ad401c1d4af01b36e5001701e9d00e3454100ddacaa00d8376400b2724200b040de00957acb
  | 7, 1 => 0x21a9affa216f51192141864720ec656720e5525020b904b8208cfc25205bea2e2014f6c6200418631ff036351fd811c61fb56d7a1f83d1e61f39f1401e9c7e4d1e4bb9171e15127d1dd37b561cd9d5571caf01861cadccc41c9b82401c98c68b1c71e4881c1b4f211c0f84c21c0c404f1bf5e1041be0f1111bbca6341b8667f21abab8251a42a17d1931313f190d62d618780cfb182d10ee181c0ca317dbd64a17bf34b4175f864b17496375169dd27e16658c1a166030cc160187df15fa42c9152e3375146ac20b1455064213f7d325137d159a13525e1413208772130fd46b12373fbc12344f22122b4304122108601217d218120d0f3e11b5688e119b4df5
  | 7, 2 => 0x31e7888831e4291431d1db693151dea330e893b330cdbf4d30be633530b1fb2c3043c96530166e862fab20bf2f97392e2f890e292f81dc8a2f6a5a242f45eb3b2f30353c2f2788eb2e44bd4a2e30869a2e2d98992dc2b55f2d3c4e342d2583f22cbc75032c7c665d2c46766c2c0bc31d2bbc8b712ba14e5f2b87e9732b03ffa72a97ccdf299da0842931c0292899f5ac2891e9e228727a44283e128927e6ad5c26cf67d3268b5817265d765725fbf88524b2ba81247d0fd32409cb5223f4142323e0a01d23dea53123d66c0123c3d3e623bd7fd623a126b0238fa2e92362218523576d9f231151c222ee679722e83225225358f32203a0be21f97daf21aab8b8
  | 7, 3 => 0x48171bd1460260f145d30e8d45cebaee4598f8e7459003fa45553f88453a4809449cab7f446036eb4434ab2043c02be143bbe51b42e5da054283469f425cbab84234e40241dca50e414c2a24407412773fbaa9753f66c5853f61959f3ea0d5ee3e5784fc3d7fd1de3d53b7463c94d2bd3c1464d73c01a6cb3be97a793b8dcaae3b8770e43b7ba0d23b5279633a7ddcbe3a6dfa2b3a15bdcf39c157c7399a680e393070e13927368d37ed4d1737e6fc043734ec33370cfcf836e9b4de36b1bf2b367e9fd23652973f362e5c2435d2ac5935ad2d643582d56734fe19b334cc2cbc347ab70e343e582e343e2e1c3416267d33a2557d327d376f322bb6ad31fa58a8
  | 7, 4 => 0x5c35b7855c19f3645bee5de45b6d81d35af582115ae63bb05aa9b1995a9ace705a3f1ea55a25d20559fde2ca5922bc1f58d12854588f44ed5889655a5821f3d657070c4f56b389355644c5d0562a450e55e5f96d55cf124055be50ef55b2637e555b6abc54e28a365476faa35463fdb55442c4755422d80d53f4d4285392541d52f5349d529eb812528fb7e152351872519388af512a4ed850e58228508cb8124ff417044fdce9894fa9cd984f39a49c4dcababa4daf738d4daf51624d5727714cdeec904cd089404c16ca034bf7bf074bda97b44b4b224f4af7ca634add0e754ad4bf8d4ac1297b4abd17144a80849f4a1cc89e49ff594849880388483633aa
  | 7, 5 => 0x6e295eb96e0351376de78ef06d25bd346cb71cf26c9e0db56c85ab036c8448876c1d2efc6c0ef7276bfb4b7e6b34f9f16af397156a40c5b769fc764669745b9668f996fa68c9207468b04f726889e073684275cb6819602567c25a2a67bc2ba9679e92206770f194675cdf6966c92d0465e403f764e7d4c564e74fd264e4a61b64cfb056647651c363e67dd563e0daa363d7187c632f3cb5630d969562f5311d62d1bbfe62ccf2c461fab130610e0eaf610723526101f15c60c2b5c860b0a0666026668c5f58cc9f5f57bf115f02e4255ef28c9d5e2af37d5e0501665dfd2e695ddd122b5d8b50955d87af1c5d414e7f5d378f395d2738d75d2251fb5cc5affb
  | 7, 6 => 0x7d6c15fc7d58310d7d2b15527cbaebfd7caee35a7ca3be827c8e66227c35fc257c049b887bf58cb67b643d287b57b72e7b4e4f277b3c6fc47b2246947aa4048c7a9af9cf7a8977857a2bede47a1ed5ca79f6d084796f777578af36c178975718785591a8783dceec775bb92977353d2376a18abe768628ac7679e2cb764ed88176497d337635c756761b00327609b9cf75b2caa275a999bc75a5dada759330d27567283f746f14e673dba24373a2ad457347d38f731dec597318b350731551ac72b66a12729ab36a72562a0c72378e61722a8a6e721be5d9720bcf6a71f0a60171bb686171b9222870ff6b9a70e66c6970abd6ca7044a6ce6f14064c6edb41df
  | 7, 7 => 0x8ee289038ed7b53c8deb1aab8dafcf868d31ab898d2739828c85d2718c5bedf68c3f7de58bcf54e98b4205528afb01f28ac96ee18ab5742a8a6c67b38a36db3189a8159289791292894eb3d188c3331f880948ff8761a36986a4b7d6867a8758861c2e0f860e251085c8c0fd85966c7e854bebae84d1ef85846c584a846045eb842ce847840eb8c68400712083bdb7d783b60a8a8395fa12837e504a836a57f8835d07e983420aeb833ce7a08327345182efcd1082a18ab28285c691827fdacf81e2ca1681ae02be81a401857f9eb9e17f61f45d7f34ac6f7f16c98d7f0d5c5f7edf43b67ecb9a337ebd748f7e7c93037e36f1407e0913087d89fc987d7f39fa
  | 7, 8 => 0xa17419bfa0fc03179fdc26a59fd19a899fabd1cf9f69d2499f22ad409ef5815a9ee672889ebae6bd9e103f359db3b2ca9d94ea5e9d693aad9d1eedb49d1cd3b69d1992669d16fe069d16f8909d09b6859cbc98229c8253ef9c5450049bab27c59ab5ef7f9a9081629a8f70539a5746929a53094c99ffa31e99eba47299d39a8b993fbe53993a63059927118b991a769d98d1428798cd057097acbdb1979656a29752cf4796c84868958aec5894e314509458c1d993da54a193358ca092addc809254013c91c827d091bb27d0919a97cf91607a009113b1af9110daea90a7af9c9066cae3901edd428fe4f7088f9cdb348f15c2b78f0e14ce8ef38f198eec8270
  | 7, 9 => 0xb88b3d03b7ae08a2b7a1f54db7a087e6b777c4cfb7599c14b739b4d9b72f2cf1b6c19e31b5cf45d4b5c72fceb5a174f8b57b861fb55c4863b4ac0da2b398956eb374fb76b34acaf8b2e488ceb2df2d80b2b73e45b2ab3aa7b17be717b14d27d4b091e1daaffadb47af95b2a8af7d8e39af750a15af12edf9aedefe89adcaebecadc0bf04adbbb5eead6f768bacc838f7ac928002ac65e7a8ac124d99ac0fcd90abb50135aba21d90aae116caaaa6637baa10cf39a9e134e3a93de178a8bfd6b0a8b2df49a8b0567ea71a47eba6d67604a5e60416a5634a12a4f402a5a4dddfcfa4d3afe8a46037bda2d4b0bba2b7fc6fa294f7bea28f9fb3a1d88848a1bba7cc
  | 7, 10 => 0xcae3e5e9cad3b8f0ca82e4d1c9e5c2adc9bb3a42c8af9a56c861f688c7acca24c7ac80f8c77d6521c7778c84c6ebced0c6b2796bc6ac3bd8c61e73d1c57678aac55a2346c5321e52c2cd0c77c2a30e25c28f7a3bc1ef4465c18604b2c1816788c1609695c1275bc5c11c134cc0f75b16c0f11e14c06a3f94c057779fc03691f8bfe32be9bfd66a53bfc3e58abf55ebf3bf4c849dbf40bc43bebb03bdbe555a6cbe09d4efbdb64b1ebda6d551bd816734bd67066dbd482c64bd3a3532bd339cbebd0e7074bc9c0c5fbc21c0afbbdc97b0bb907953bb34bab4ba286b0cb9a197a3b96720f6b966b376b9042b79b8d73c9cb8ced7c7b89f86c5b89a4bd5b88be143
  | 7, 11 => 0xdba5d382db87ebc1db71c8ebdb4036e2db126aabda6b6eeed9c529f5d99397fcd969bdaed9541a87d9521e35d8c02ba6d8726130d7eff94dd7b762f6d7a57b10d786c149d74b9fccd743ead6d72631afd723b091d6ecf6dfd68ad725d6724d8dd5411c2fd4f9c91cd4eb6a13d4e71ac7d4a2d4acd42cda16d3e17c61d3c5372bd3984e2ad2fe9e13d2f411f7d1f036bad1b12bfdd17678aed168923cd120e6c4d10f2d3ad0cfb8d0d0c93758d09f043ed02fd559cffe75a4cfb91ec9cf5d67b2cebd5b67ce85770ace4da72fcdf784aecdd59e19cdd1fc9ccdbe22e3cd97494dcd679067cd3d5fe9cd27f3c5cd203388cc446739cbc0b069cb503a95cb1388dc
  | 7, 12 => 0xebf66933ebeee81bebbf6fd7eba62559eb693e5beb5b6847eaf3ab7deab87239ea4dbb54e9a35f3de973ebefe95de944e804970ae7c77049e7bf7392e776c717e772088ce74541a6e73c13c8e6e25abfe6d02b6de6904ae3e668c321e65905a8e6264571e6142725e604c103e5eb0704e563cd62e500e72fe453c108e4107ca4e406020be3f0f065e3e840e8e3c85480e3a2571ce37f4679e24db8d6e2443485e2231d5ce20e9720e154300ae13c4d92e11b01c6e0f8803fe0c3e70de0a2eb0ae08e32fbdfcc4edcdf6be908df6a9961decd7d82de13fccdddf25f6fdd8c6fafdd1950dedc9f5b07dc77b289dc7605b3dc71d6f2dc185a64dc16dd87dba99926
  | 7, 13 => 0xfcef2995fc6ebbb2fc29c4fafc09642efbc92630fbc7885bfb97cd91fb914d86fb48fb2efb3647f0faa106b5fa6a700ffa479e7dfa0eb0fffa03ea7bf9e8ef85f9ceb346f9bce6f2f9b12052f9a9375ef97bbcf7f8e60afef8b10098f86e9ce7f85763bff84907b6f838a23cf7b43823f7aedcd5f79fce03f72cb833f719cb24f6e335e7f6be1b59f6819ca5f64e45d9f6316362f5ef83e5f5aa601df54c801ef53c2b1cf53ae9b1f4b52652f3c09ea2f3a0b23af3412ecff264f621f23e7812f23d4da3f21c923ff1f919cef1378f9cf0efa983f0934123efc08131efad2769ef505835eefdf988ee573222ed8598dfed828e9eecdf4bdaecd6a87fec4e636d
  | 7, 14 => 0xffe836c7ffdf9f6aff68985bff5e4a71ff3d0c90fef5b678feeafb53fde618fefd9364acfd8d0b63fd5aec58fd3b8b21
  | 8, 0 => 0x1795e897165c071915ecdf7b14e4c638144d75e4143b447a139e092c1398ef5013172ba7127e08431212504611f56dd811aa665d113370610fd78a7a0f3fa5900f3ad1d20f0eb80d0ebc67fb0e6e27760e0815b50dd52f760dcb36fc0dc84fe20c773f860c0d30c80abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c156509362f25090539cd089092cb0833f08107db97c8074f616d074f518406f85203069910f8068a022605dedabf053879fc04d92638048b09aa0455b2390449746d040b579703c5ab72030b9f2e02b2e7c002aad2c5029f3d0302364b0c0207384501dbcf0801203cb500e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x340a2dc333fa8a6f32c6f13132624d2e321af59831f62cad31b98c5b31a908832efd20052efb36e42ee480802e5ad0f42d194d4a2c76797b2c15bd4a2b7606152adb030f2a709c152a4383fa2a03bd0c29c14690298a64c92946da27292cd5a028f77bf628775138285ea28a27fb74ab27dc96a02770017727335ae826516308264ef7d72629e4ba254a64ef24ebbc022406283b2337f35b22e9472922e2f89f22cbe4a522a83ace2272cfa3224ab55920e76f151f6c42e51f598dcd1e4a28f41dedaf2f1da0ad9c1c4f9d401c4397801c21cf931bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a80a4a918f6971718d249fc188644d0182316f117beeb92
  | 8, 2 => 0x498803884982a83a493fdda948729a8747aa86504732c7a14719203d465f8381465611ed460f732745c4a49d455186bb451c491b45189047451304ac44cc331244bce07c43007ac4429c681a4273a13c423aaae841ce8a6741a5e6104127055141063c8740fbaa51404f1c0b403c12c63ff68f7c3f565a033ef803273e95daab3d79f0be3d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53c72e43a3bef7fd43b833cf43b772aa23b6203c23ac240543a9b4ae03a5d6d8d3a3de66b392c4c5d38fa1ff6378e462f37839df3375cae6737599ab236b8da2f36703f89362d840b360b2631357b370535758c3a353ad8eb351f28e73517af4534f24128
  | 8, 3 => 0x649c97a164551b28640b0b2163e0daa3638c7ff9632cf89861ea5a3f619d587e611f4c95610435b360e283725ffebdc45f0070025ec4e5225e6fdd7c5d9313835d2be6265d2578a05cd9d4965c99a7b05b75e7395b642e405aec5f875ad63cb15abc8ed05aaf228357897d185709eed657071c3856f6dacc5679e50d5628883b55802c595531749d551bf51d54e7127f547a381d53af9a6d530624a65259d3f65169f3c25148bef55146eedb4fd261444fb656414f47666b4f402cf04f3dc68f4f2eb7bd4f23b3f54ee79c974ddd2f934d7b386b4d654bd94d6518eb4d4d1ae64c976bcf4c197ce34beff0934b8bd0864b68370a4b4f885c4b1a6c944ad6c4c9
  | 8, 4 => 0x7cc8d37b7c5139427bf5a68f7b0410d47a73dcc57a72d59579eed83c79eac4a479925e63796de2c778bbf1df78684b4e77039448769239d8768099a47610422375a3384475846a727583527674b531aa7433b9e77432ac4a742490e174202eff73f2d57473c806ee731551ac723112c271e3484c71df6540716e180b6ffb47d66ff842d26fe334a96fc23a426efb5b9c6def1a866dc9ac696d9071996d0443e06c3fb0cc6c2af9786c21c35c6be756ea6be59fe46b6945db6a9ca6ba69f7689d69dfb634698745fb696c7d4d687be4eb686b79bd67c38335679d2e7c670c27f966a83bea668492776673a3f365ac0cb8658d4dec650d018564f452d764bf7039
  | 8, 5 => 0x976cea5a971576b396c7ac3d969dce7696598bf095cf9faa95a5e4029575775e9430861d93ed392e92586433916cbbed913f15cc90bdf752904481bd8fd5b8278f9deae28ed83cbc8e9eb3de8dbd45de8dbb17a38d8d8c8c8d7050208d6196138d217f1f8ca131358ca08ee28c564a1f8c2c63ac8bd5dd3d8b44b64e8af104c38abc432d896abc1d891d8b7389162207890870db88e0c85d887d9a7e8870e3ea878f7c00878bfb778533b15685096e75847d64f584515c6283f51b858245fc6c8166b81280bf2f29805cdfa18059a252800163fe7fd0a08c7fc58d287f4e6f717f3218677e66cd0b7e22d36f7e1a41d17e1902957ddf8e827d7af2fe7cd1c313
  | 8, 6 => 0xb2846bcbb2716118b270e6dfb1902a73b1835a13b12b8a76b0ba412eafe6373aafdf0f0dafb0dd90aec60e88ae13f666adb40031ad414d38ac905a35ac6a2aeaac0707d9ac03c689abd1ae2fab8343f3aaa5def9aa8f5ebaaa3c91dea9dcb0daa9c4022ca9a9ef92a85be6eea854886da8249728a787170ba7451c10a7325707a6762c30a637c91aa5131d6fa44f8f04a445f1fca408e3d7a390573ea2bcd0bba250b03aa230c1eda1f93924a1b7ccb9a0580e3a9fe86e8d9f7083209f665d639e6b37349e57715f9d88b8ae9d7dd3be9d74f3089d5b9bb69d1eedb49cf9dcd99c2db8489af4a6149a6434249a24df7599eba47299d191d898a02c33980b9786
  | 8, 7 => 0xcb0bf4d2cb078035cad798a1caada87dc9a9074bc9819739c93813c2c88e04d1c8755623c7b2b977c78ef939c74fc98cc6ff1725c6fce2b0c6b13515c6961c3bc665ab70c5abd254c57678aac541960cc520b378c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc24a4dcbc249bed2c23db30dc1c961a3c1a17268bf932072bee9bc69beaa9bedbea0b357be9151c1be46a967be3cff8dbda79e73bd29a123bcfc50b1bca76cc7bc493651bc1bf5eebbe65413bb314856ba841ad7ba6412eaba5dd02cba193071b9a9397fb94a71c2b91bb9acb917cd8fb8fca74cb8d96746b89cf869b87c35b6b7687b7fb7304f88b6d8d75bb6b87180b5f3d32ab3a73663
  | 8, 8 => 0xe90c618ae87f2d23e7b46f4be7484ecae6c9add1e6b6c017e646e807e60659a2e5b9d19ce591dc4ae5427ecae4f1973be48b24f7e2b31bb3e1daa23be052c65fdfdc66f4dfb9ecf3dd4e61d9dcdb46dbdadfddefda67937eda3e4308d9ce1a0cd9572f2ed8a178c2d8a058a1d85ec19bd702bf77d6d774dfd6069045d56a2110d4faffb6d4f91132d46d5c29d4029aa7d3f402b4d3803890d3261dd9d2ef3c3dd2cc32a8d220727dd170931fd12c9509d0a58c92d0a04b2ccfe18f39cfa4cb5dcf2bfc21cf2a06eacf1e1ca8cee4c0d7ce88a557ce791111cdfdc547cdd866edcd8669b3cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcbf453a8cb4cccc0
  | 8, 9 => 0xff59cf87ff4ee851fe02d276fdf36a02fdcbb131fd7c02acfc481500fbfa4a8afb8c9ad2fb7f6cb6fa8ae9a3f9cf5244f889789af8213c27f7e6f7f4f6b1a46cf60d202bf5fca222f589f083f4ea3e47f4d53b27f4a87c20f412b20ef3481209f2d2750bf1c13b9ff16dda4df110d2ecf0fa02bdf0cb414af0c94cbff02010b5ef56e089eda38237ed407379ed235708ec49cb77ec02065ceb937f53eada512ae9ece1f0e955a311
  | 9, 0 => 0xfbb07c3ffb97cd91ebbf6fd7d292fa8ecbc2a3a1be137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x800122008080000000002dc65480302001886410037195300c080000000002c06510d302000b26010100000000004006c10240000000000010000000000904d8054c080000000002c06510d302003000b1010000e20080ba88698060400464c020200100031010000000000400000000030136015302001004a901000000000042c6c02a6040000000002001b040900710c9320c08286c02a6040000000001
  | 6, 1 => 0x1b04090000184204800000000000200320c4200ea21a60181204d8054c08000000000200000000010000000000f10c9320c08246c02a60400000000010000000000801842048000000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000400000000016a32a6018100000000004000000000200000000016c00c0a9810000000000400401924040000000001
  | 6, 2 => 0x100409017510d300c083c6c02a60400610812000000000000800000000040000000002002000a20200308409007510d300c0baa601a8604000000000100000000008018420480000000000020060016202000000000080000000004000000000200000000010000000000f64c0350c080000000002006108120000000000008018032080800c2102400003608120000190621007510d300c0800000000020000000001
  | 6, 3 => 0x10000000000828d8054c0800000000020061081200000000000080000000008000000000400000000010000000000800d8204800006c10a4040005880202
  | 7, 0 => 0x180000000010000502c4040000006100000004088000080028808002c928404000601220200000000008000002840000000000040003814202000000000080180434808000000000600038162020021a601010000000000800c012a4040000000001002008090100000000008000c92840400304c0202000000000080000000010000000c2000000000002000140a9010000000000c00000000020000081100
  | 7, 1 => 0x8000000001000000000060000000003000000000000000310400000902c404000000000400180051010000000000400c21024000001816202000000000100000000008000900c404000480a202000000000100000000004000000000400000000010021a8610100019038808000921a40400000000000000000001000d5350808000900440400324c8202000280a9010000000000400c222a4040000000001
  | 7, 2 => 0x240a901000000484000000000000000281620200000000010001200880800000142040000000001000280a9010000000000c00000000080005815202000240510100012018808008080c40400000c8100000040b10100000028400006c00440400000c41000022a8a10100000058408000702c4040042109202000000708000000000008000c81c404000000000200310629010000e028808000c9284040036015202
  | 7, 3 => 0x800c0028808000901c40400300d4202000000000100081028808008a8144040005015202000000b0800000000001000609804040036015202000000000200000000010008082a4040000000002003004a9010000000000c00000000040020402202001aa6a101001150088080000000002000000000300000000020001203880800c01aa404000480a202000000708000080058808008081c4040004806202
  | 7, 4 => 0x800000000100086a1840400600c5202001820510100095018808000000000400000000030000000001000c9018808000002c200000501520200182011010010120080800000000080000000000001800b1010019520080800000000020000000002000000000100000000004004c0044040000000002000240a1010000003840000000000060042109202002302a90100019038808000902c4040000000002
  | 7, 5 => 0x80000000008000902c4040030006202000000908000019038808000901c404000640e202001b00a9010000000000400000000040000000001000820a901000d8214808000000000600000c81000000009081000004004080000000000006510d2020012a071010000000000800000000020000000001000b28a10100000310400006481c404001040e202001326010100000000004006ca284040000000000
  | 7, 6 => 0x800000000080000000002000000000100024809010011825480800000000040000000002000000000100195038808006c12a40400654c0202001800b101000c0038808000000000400000000010002c4090100115058808006000c404003540620200000808800018843480800000000020010480202000000000180184204800000000000400300c520200000000018001a300808008c0aa4040000085102
  | 7, 7 => 0x1800002004080000000000004605520200000000018000a01880800000000080000000002000000000100002028808000ca2840400000000010000000001000004504000000000006000180e202000000000180000000010000000000400610812000000003081000c0054808008aa284040026514202001820b1010000000000800000000040016514202000000308000055300808006001c404003540e202
  | 7, 8 => 0x328051010009525080800601a840400038062020018260101000d902880800000000020000000001000000108100000000004006000c40400300d420200000000010000000000c008698040400600d5202000244a9010019443480800000082000036514202000008a0810000e028808006482440400164942020000005081000180288080009082404000000e10200000000010000000000400000000040000000003
  | 7, 9 => 0x100000000008000000000200038152020010003101000c5028808000000000200048c0202000246a90100002058808000101c4040061081200000000000080000000000000000000200028062020000462901000d8254808006c1024000000000002000000908000180434808000918040400018152020030064901000000000040000000008000480e20200004031010018843480800000000040000000004
  | 7, 10 => 0x1b00a901000000000100000000002000000000200000000020000025040800000000040030006202000aa051010000000000800000000020004806202003006a9010000000000000000000080003880202000000000080000000008000001c2000036002202000aa0110100115450808000502c40400460952020001c051010000000000400869804040036015202000000000180000000008000000000200620c5202
  | 7, 11 => 0x21a8610100115450808000302c40400000000010000060080001883148080000000004002008120200180051010019502880800000000020000000003000280a9010010d30080800090144040000000004003004a901000c9320808006001c4040000000002000b2601010000040440000000000020000000002000000000000000000004006a9a8404000480e202001806a101000c13008080000000004000000e100
  | 7, 12 => 0x18003101000d945080800c082c40400028d4202000004008100019038808000010020400018812020022a031010018043480800000000080003816202003006290100000000000000001c200000001210200200809010000201880800000000080006494202000046a1010000000001000000000060000000003000000000200000000004006c02a40400048062020018a0b1010000000000400000000020036002202
  | 7, 13 => 0x1820310100000320400000d1804040000000001000000b08100000000004000901440400000000010018007101000c0028808000000000600610812000001c4090100000000008008a81c4040030015202001b04a90100000320408000018820000048152020000000000800000000100009004404001541620200310629010000000000400c019240400354d4202000240710100095250808000500c404003000a202
  | 7, 14 => 0x200809010008020480800000000080061095202000000308100000048400000000000000421092020032a60101001190288080000028200003040e202000000000180019038808000c81c40400600c9202001800b10100000000000000000000800000000010002440101000000000040000000002004609520200000000008008105480800000000060000000001000000000000000048400000c8144040000000004
  | 7, 15 => 0x328a10100180314808000000000000000000010021a011010000000000c000000000600000000010000c0b101000163508080000000004000000000200192641010000000000000000000040000000003000000000100000008408004ca284040036015202000000000200012300808000020220000000000020000000002000d94508080000000008000000210200300869010000020440000000000000000000002
  | 7, 16 => 0x40510100002018808004ca28404006210d20200182601010000000000400000000040025494202001b0051010000000000c002c928404000640a20200000000008000031040000000000020046055202000240b10100194434808006002c4040000016102000000000100000000008008681440400000000010000000000800000000040000000000000000000100000400810000202880800000000080000000002
  | 7, 17 => 0x140a901000000284000009180404006501220200000010810010d3008080000000002000080e202000140110100019450808006a9a8404001640a202000040a9010000000000800000142040000006100000140310100000000010002ca28404000008010200000000018000000000c000001c2040036095202000246010100000310400000000000400404c0202003006490100012204808000001c2040004915202
  | 7, 18 => 0x192641010000000000c00000000000030095202000000000100000000010000001c2040000000001003006a90100000404400006498040400104c0202000140a1010000000000c00c221a4040061081200000140b10100000000000000c9a84040043416202001b00a9010005925080800000000040000000004000040b101000000000040007014404000000000000000000008000000000400091824040000000004
  | 7, 19 => 0x140b10100100404808000001420000000000020001c0510100000000008000b02a4040006494202000000b08000000310400000000000200050152020018a0710100000000004000b0044040004802202000004088000000000008000b01440400018162020001c031010000000000400401024040000000002001806a101000000000080060980404003601520200000000018000000000800000000020000000004
  | 7, 20 => 0x8001405880800000000080036015202003086490100000404400000000000000610812000021a601010000000000800090044040000006100000aa07101001010088080000000002000008110000000000020000004840800000000060000000001000000000180000000010006a98040400000000000000000002001804348080000000004004350c202000008a08000000000008000702c4040000000002
  | 7, 21 => 0xc6a101000000000040000000004003000a202002304a9010010d4308080084212404000000000300000000010001903880800000000080000000001001800710100012028808000000000800000161020000000002000000000100009004404000001410000000848810000002840000090144040000000002000000508000101028808000000000200300062020000000001800c0350808000c81c4040000000002
  | 7, 22 => 0x12a051010001230080800000000040000000001001920510100041028808000900c404000640a2020001c03101000c001880800c210240000038d4202000320710100000000008000112a4040036002202001b00910100115450808000000000800000000020000000000800c9008808000c9284040010402202000000b0800000a058808000000000400620c5202000000000180000000008000000000400000c0100
  | 7, 23 => 0x8000045040000000000080006815202000000000100000204400000002c200004609520200000000018018025480800002022000000006100000004088000000000004006a9a8404004605520200328869010001205880800000000020000016100000240710100101058808006001c4040000000000000000000080000000008000000000200000c810000000860810001231480800000000080000101100
  | 7, 24 => 0x80098054808000100c404006210d20200300629010000031040000c018a4040025494202000000000080059450808006001440400000000020000000000800d5028808000000000400065142020000000002000000000080000000008000000000000000000008011930080800001882000020081202001aa01101000000284000060014404006510d202000240b1010001215480800000000080000000004
  | 7, 25 => 0x800000104000000000004004340e202000006208000000000008000019020000000000010000000001800020388080000188200002541620200000000010000a018808000022820000324162020000000000800c0350808002082c40400000000020000000001000d94508080000000008003609520200000000000000000000400c01aa404004340620200024601010018032480800000000020000000001
  | 7, 26 => 0x3000b101000d505880800000000000001815202001b04a901000120088080000000008000000000100024601010000000000400000000080001802202003108690100000320400000002c2000000000003001800b10100095250808000301440400654c020200000000010000000000c000900c40400434c0202000246a10100000000000000000000800068c02020001407101000002044000001014404006510d202
  | 7, 27 => 0x100000000004004010240400038152020000000001800000000040000000004000000e10000000000018000000000800000000080000000001000000000080000320400000010220000300812020002405101000c0454808000000000800265142020001c0110100000000010000001c20400324c820200000000020018d0588080000000008000380a2020001c031010000a01880800000000020030016202
  | 7, 28 => 0x8a0800000005840800010144040000000002000328a101000000000080003028404000000000200000000010000605880800070144040060095202
  | 8, 0 => 0x80081000002144080000000008000000000400000000008000000000400000000000000002102000000000100000154408000001c204000000a102000000000000000000008000000000200000061020000000002000000000000000000006000010d10200000640810000035440800000042040000101102000000000200000000010000001c20400000000040000000001000000184080000218204000000a100
  | 8, 1 => 0x80000000000000002c2000000000003000000000180000048400000021a204000011510200000030810000025440800002282040000000001000000508100000000010000020220400000000010000000001000000384080000000002000008110000000000000000000000800000042040000041102000000b0810000000000400001902040000012102000000708100000058408000001c2040000002102
  | 8, 2 => 0x8000002840800000242040000000002000000308100000000004000001420400000061020000064881000000000000000000004000000210200000000020000004840800000142040000101100000000000000000104408000002c20400000000000000000002000003504080000004204000000000000000608810000000000800000000080000015102000000708100000300408000002c204000000e100
  | 8, 3 => 0xb0810000035440800000000000000115102000000708100000300408000002820400000c0102000000000080000424408000020a2040000000000000000000000000200408000000000200000c9102000006a88100000048408000002a20400000941020000007081000000000080000000000000001210200000090810000031040000001802040000016102000000000200000058408000002a2040000101100
  | 8, 4 => 0x1000000000000000000002000000a10200000000008000000000000000000000000000004000000b081000000000040000004204000008110200000408810000000000c0000000000000001210200000000018000000000c0000000002000001210200000000010000005040800002002040000012100000008a080000000584000000014204000000000200000000010000005840800000242040000000000
  | 8, 5 => 0x10000001840800000000020000012102000006a8810000000000400000000000000014102000000000180000154408000018a2040000000000000000000180000000008000020220000000c910200000000010000000000000001802040000108102000008a8810000030040800000000080000000001000000000100000000000000001c20400000c010200000000000000002840800000000040000000000
  | 8, 6 => 0x8688100000000000000002c204000000210200000050810000003840800000000000000000004000000000000000404400000001c20400000000000000064081000000284000000188200000000e102000000508100000214408000018220400000000020000000001800000000100000000000000010110200000070800000010440800000aa20400000061020000003080000000084080000102200000010c102
  | 8, 7 => 0xa8810000000000400000000000000000002000000000000000008408000000000200000000040000007081000000000040000000004000000000400000090810000043440800001802040000000002000004a881000004044080000000008000010c102000006208000000018408000000000600000000040000007080000004304080000190200000011410200000010810000000000000000000040000000004
  | 8, 8 => 0x90810000000000000000000000000094102000000908100000000000000000000400000951020000007081000000544080000210204000000000100000000000000000000c00001802040000101100000004008100000000000000001420400000000020000000000000003244080000000000000000a102000006a08100000018408000000000400000c1102000000108100000058400000002c2040000002102
  | 8, 9 => 0x70810000005040800000000080000006102000000000000000028408000001c20400001091020000082881000000484000000000008000000000400000828810000000000400001a8204000000a100000004a88100000304408000000000400000000040000003081000000000000000188200000010d1020000084881000000000000000024204000000610000000408800000030040800001002040000000004
  | 8, 10 => 0x6288100000414408000018a20400000c0102000000000000000300408000002c2040000000000000008a88100000000004000018020400000000000000000001000000000080000000002000000a1000000080081000000384080000000008000008110200000000010000004840800000242040000000004000000b081000000184000000082204000000000200000408800000000000800000000000000016102
  | 8, 11 => 0x6008100000018400000010220000000551020000062080000000000080000000002000000a10200000030810000000000400001aa204000000a102000008008100000008408000002c204000000000400000090810000000000400000000000000000002000000000080000008408000000000800000000020000084081000000384080000000008000000000200000808800000005840000001002040000012102
  | 8, 12 => 0x2a881000000000080000000000000000000400000000008000001840800000000020000115102000006008100000354408000000000600001141020000000001800001044080000024204000000000000000000000000000000000000000020000012100000000000200000350408000001420400001081020000000000800000284000000190204000000000000000070810000021440800000242040000016100
  | 8, 13 => 0x400810000032440800000000080000114102000000000200000000000000002c200000000a10200000000018000002840800000000040000000000000000000180000054408000000c2040000081102000000108100000028408000000420400000000030000000000000000000100000190204000000e1000000007081000002144080000180204000001610200000010810000000000000000000080000016102
  | 8, 14 => 0x6008100000000008000021220400000000030000003081000000284080000202204000000a1000000000002000000000100000000000000008010200000030810000043040800001802040000000000000000108100000154408000012820400000061000000000000800004344080000102200000000000000000090810000000000400000000080000000000000000a88100000000000000000c2040000000004
  | 8, 15 => 0x8a08100000204408000000000400000161020000000002000002504080000000006000001210000000090810000000000400000000000000000004000000a08100000000000000002a2040000000002000000000200000058408000002c2040000002102000000508100000038408000000000000000c1102000002088100000000000000000000600000c9102000000000080000058408000001c2040000000001
  | 8, 16 => 0x1000000284080000000006000001610200000600810000000000400001282040000016100000000000080000000010000000000600000000000000007080000000000000000180204000000000000000050810000040440000002022040000000004000000000200000424408000000000800000c0102000004a881000000584080000000004000000210200000000010000000000000001002040000002102
  | 8, 17 => 0x508100000000010000022a20400000c0102000000000200000000010000000c2040000000003000000508100000000010000018a2040000016102000000000000000048408000000420400000121020000000002000003004080000000008000000e100000004088100000000010000000c204000000000200000620800000000000800000142000000000000000006a08100000050408000018220400000c5102
  | 8, 18 => 0x8000000000400001802040000000004000000908100000028408000000000200000000000000007080000000384080000000004000000a10200000000020000000000400000042040000100102000004a88100000000008000018a2040000000000000000108100000048408000002420000000000000000000000800000384080000024204000000e102000000000080000300408000020a2040000085102
  | 8, 19 => 0x1802040000000001000006a08100000310400000000c200000010810200000030800000020440000000242000000016102
  | 9, 0 => 0x8000000000400000000020000000001000000000080000000004000000000000000000010000000000800000000040000000002000000000100000000000000000000400000000020000000001000000000080000000000000000000200000000000000000000000000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 151 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 151 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1031 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1031 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))))))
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
private theorem z8_608 : ∀ i, 608 ≤ i → i < 613 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 608 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 613 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 (range_split z8_352 z8_368))) (range_split (range_split z8_384 z8_400) (range_split z8_416 (range_split z8_432 z8_448)))) (range_split (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))) (range_split (range_split z8_544 z8_560) (range_split z8_576 (range_split z8_592 z8_608))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920928792074976467982141620224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103227__k11_aux

theorem PEqualNP.Outside.V_meta_103227__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792074976467982141620224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792074976467982141620224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103227__k11_aux.upper, PEqualNP.Outside.V_meta_103227__k11_aux.lower⟩
