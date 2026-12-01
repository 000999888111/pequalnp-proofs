import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109435__k11_aux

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

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xf0f0f0f0a0a0a0a0a000a00000000000f0f0f0f0a0a0a0a0a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccccccffcc0000ff00000000000000ffccccccffcc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f0f0ff000000ff00000000000000fff0f0f0ff000000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfcfcfcfca0a0a0a0a000a00000000000fcfcfcfca0a0a0a0a000a00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0f0f0ffa0a0a0ff00a00000000000fff0f0f0ffa0a0a0ff00a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcfcffcc0000ff00000000000000fffcfcfcffcc0000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfcfcffeca0a0ff00a00000000000fffcfcfcffeca0a0ff00a00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 69), (13, 45), (13, 77), (36, 100), (37, 45), (37, 101), (41, 45), (44, 45), (44, 108), (65, 69), (68, 69), (68, 100), (73, 77), (76, 77), (76, 108), (96, 100), (97, 101), (104, 108), (105, 109)]
def r1sG : List Nat := [5, 13, 13, 36, 37, 37, 41, 44, 44, 65, 68, 68, 73, 76, 76, 96, 97, 104, 105]
def r2sG : List Nat := [69, 45, 77, 100, 45, 101, 45, 45, 108, 69, 69, 100, 77, 77, 108, 100, 101, 108, 109]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [83619459458117, 83722018571620]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333000000000000333300000000cc000000cc000000cc000000cc03030000030300000303000003030888800008888000088880000888b333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f8ce38c1b6fe893bffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c9face3adffffe9b7bfff2d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 98), (40, 56), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 82), (66, 98), (72, 88), (74, 90), (74, 106), (80, 82), (80, 88), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 24, 24, 26, 26, 34, 40, 42, 42, 48, 50, 50, 66, 66, 72, 74, 74, 80, 80, 96, 104, 104, 112, 112]
def r2sG : List Nat := [82, 56, 88, 58, 90, 98, 56, 58, 106, 56, 58, 114, 82, 98, 88, 90, 106, 82, 88, 98, 106, 120, 114, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46292405473848, 123257815709784]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe0c60e1f31c1de01bdb9fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf92feae6dedfb5c7de5bbdb9fff935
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (28, 60), (28, 92), (36, 100), (40, 56), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 100), (72, 88), (76, 92), (76, 108), (80, 88), (84, 92), (84, 116), (96, 100), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 24, 28, 28, 36, 40, 44, 44, 48, 52, 52, 68, 72, 76, 76, 80, 84, 84, 96, 104, 104, 112, 112]
def r2sG : List Nat := [56, 88, 60, 92, 100, 56, 60, 108, 56, 60, 116, 100, 88, 92, 108, 88, 92, 116, 100, 108, 120, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48500052351032, 83683887560792, 57296279590968]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x248d1b9b
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001100110011001100110011001100110088888888000000008888888800000004400000044000000440000004400000202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x31c3879870eff80fe000003c1b76e7ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbb7d9f3effc9feb46cdbd7b76e7ffc9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (13, 45), (13, 77), (15, 47), (15, 79), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (41, 45), (42, 106), (43, 47), (43, 107), (44, 45), (44, 108), (46, 47), (46, 110), (65, 69), (66, 98), (67, 71), (67, 99), (68, 69), (68, 100), (70, 71), (70, 102), (73, 77), (74, 106), (75, 79), (75, 107), (76, 77), (76, 108), (78, 79), (78, 110), (96, 98), (96, 100), (97, 99), (97, 101), (104, 106), (104, 108), (105, 107), (105, 109)]
def r1sG : List Nat := [5, 7, 13, 13, 15, 15, 34, 35, 36, 37, 37, 38, 39, 39, 41, 42, 43, 43, 44, 44, 46, 46, 65, 66, 67, 67, 68, 68, 70, 70, 73, 74, 75, 75, 76, 76, 78, 78, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [69, 71, 45, 77, 47, 79, 98, 99, 100, 45, 101, 102, 47, 103, 45, 106, 47, 107, 45, 108, 47, 110, 69, 98, 71, 99, 69, 100, 71, 102, 77, 106, 79, 107, 77, 108, 79, 110, 98, 100, 99, 101, 106, 108, 107, 109]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [85827106202693, 82631130432866, 115784993097060, 50643274450221, 14745347252805, 73835511164229]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa24a0e52243a18ef
  | 5, 0 => 0xdfe1674d991822668f284bc14faf2fd849be9c5b1b082d03
  | 6, 0 => 0xdf430afed6af7b61c522ccacb862eaffb0028674a3f1d6576bd497412c92a790275ff8f51c7fdeee1a971b4c17dcf7ee
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0aaaa0000aaaa0000aaaa0000aaaafcfc000000000000fcfc00000000ffff0000ffff0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00a0a00000a0a00000a0a00000a0a0fcfc0000fcfc0000000000000000
  | 0, 1 => 0xffff0000000000000000000000000f0f00000f0f00000f0f00000f0fffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfcaaaa0000aaaa0000aa000000aa00ffff000000000000ff0000000000f0f00000f0f00000f0000000f000cccc0000cccc0000cccc0000cccc
  | 0, 2 => 0xaa000000aa000000aa000000aa00f0000000f0000000f0000000f00055550000555500005555000055550000000000000000ffff0000ffff00000000ffff000000000000ffff00ff000000ff000000ff000000ffff00000000000000ff0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x114244188204
  | 5, 0, 0 => 0x626048a229cc4519d0b22a8e83114694188a311cc05
  | 6, 0, 0 => 0xce83588c01898731180311d01230067aa0c4600c474508c098c474198023a0d223006741a24600e074188c311d0623dc03120ce23006d3a0c46
  | 7, 0, 0 => 0x623a0c46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0fcff303434376bf000000feff03fffffc00000ff0000ffff03c3fc03fc03c00000000d8fc03fbf800000
  | 0, 1 => 0xff0000000003fc3c3c3c0c0ffffffff00f003fbfbfbfffcc0d0d0d00f3fc0003fc00000f0f0f000f0033b3b3b8f2
  | 0, 2 => 0x30034003403c00f000f000f0cfcbcbc8940000000fffffc03fffc0003f0f00ff00ff0fc00003fc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaf5f5f5fcff317575776bfffaaaaffff53fffffeaadebffaaaaffff53c3fc03fd23c88555555d8fffffffeaadeb
  | 0, 1 => 0xffaaaaaab701542828280c0fffffffffffffffffffffffcc5d5d5ddafffeaaabfffd4aaf5f5f5fcfd573b3b3b8f2
  | 0, 2 => 0x30174017523ca0f500f548f0ce8a8a889400000005548500155540002b0f00ff00b70fc2a803fd214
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
  | 6, 0 => 0xb1606fc28166842f59688df5277dd493
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (13, 45), (13, 77), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 100), (37, 45), (37, 101), (40, 56), (41, 45), (41, 57), (44, 45), (44, 60), (44, 108), (48, 56), (49, 57), (52, 60), (52, 116), (53, 61), (53, 117), (65, 69), (68, 69), (68, 100), (72, 88), (73, 77), (73, 89), (76, 77), (76, 92), (76, 108), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92), (84, 116), (96, 100), (97, 101), (104, 108), (104, 120), (105, 109), (105, 121), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [5, 13, 13, 21, 24, 24, 25, 25, 28, 28, 29, 29, 36, 37, 37, 40, 41, 41, 44, 44, 44, 48, 49, 52, 52, 53, 53, 65, 68, 68, 72, 73, 73, 76, 76, 76, 80, 81, 81, 84, 84, 84, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [69, 45, 77, 85, 56, 88, 57, 89, 60, 92, 61, 93, 100, 45, 101, 56, 45, 57, 45, 60, 108, 56, 57, 60, 116, 61, 117, 69, 69, 100, 88, 77, 89, 77, 92, 108, 88, 85, 89, 85, 92, 116, 100, 101, 108, 120, 109, 121, 116, 120, 117, 121]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48500052351032, 124370261719128, 83791258149957]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0ab927ca78b63455073bf584e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00330033003300330033003300330033cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0222222222222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333333333330000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccc0000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4372906854372654726065432106
  | 7, 0, 0 => 0x5437206
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x38e379c7f0ff0ff03fe07009ffc0007fff000f03f007e00ff80f00fc01f8ff6cc8618e436ccfffc71c86380f0ffffff8000000
  | 0, 1 => 0x3fff8000fff0000007ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55faebf9d7f0f50ea03d005009ffe0827fff552fa3f547ea8ff8af15fc2ffaff6cc8e39e476ccfaa051406280f0ffffffd105aad
  | 0, 1 => 0x1f7d8000aad0000002efa552
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd61221bdc3e03a50aa938d87328aca9e040579be
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(18, 82), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 100), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 82), (66, 98), (68, 100), (70, 86), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 88), (84, 86), (84, 92), (84, 116), (96, 98), (96, 100), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [18, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 36, 38, 40, 42, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 66, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 84, 84, 84, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [82, 86, 56, 88, 58, 90, 60, 92, 62, 94, 98, 100, 102, 56, 58, 106, 60, 108, 62, 110, 56, 58, 114, 60, 116, 62, 118, 82, 98, 100, 86, 102, 88, 90, 106, 92, 108, 94, 110, 82, 88, 86, 92, 116, 98, 100, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [85959984167010, 59503892781112, 92695735457874, 46292471800888]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f7477c76deb74fd95824900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa000000aa000001555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x15401540154015401540154015401540002aaa80002aaa80002aaa80002aaa80000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4310a664210966321086643710665432106
  | 7, 0, 0 => 0x4321066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fcffffff80000000000007ffffffff00007fffc00e0f8007f003ff1c07f000fe3fc00e78e78f1bc200066de6cd733
  | 0, 1 => 0xe3f80fff01c031f07ff80ffc0000ffff80003ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9052b02b563fcffffffd4a9eab0000002b56154ff854b7fffd54f0fab4ff563ff9c57f02bfe3fc4ae78e78f1bc2252e6de6cd733
  | 0, 1 => 0x63a80fd401c030f054b00a9c00007ab480002ab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9c9dcc0d1a2731a4e54c670e047cb630814e06d240ed1bd00
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x53
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (13, 45), (13, 77), (15, 47), (15, 79), (18, 82), (19, 83), (21, 85), (22, 86), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (40, 56), (41, 45), (41, 57), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (65, 69), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 69), (68, 100), (70, 71), (70, 86), (70, 102), (72, 88), (73, 77), (73, 89), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 82), (80, 88), (81, 83), (81, 85), (81, 89), (84, 85), (84, 86), (84, 92), (84, 116), (96, 98), (96, 100), (97, 99), (97, 101), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [5, 7, 13, 13, 15, 15, 18, 19, 21, 22, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 43, 44, 44, 44, 46, 46, 46, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 65, 66, 66, 67, 67, 67, 68, 68, 70, 70, 70, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 76, 78, 78, 78, 80, 80, 81, 81, 81, 84, 84, 84, 84, 96, 96, 97, 97, 104, 104, 104, 105, 105, 105, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [69, 71, 45, 77, 47, 79, 82, 83, 85, 86, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 100, 45, 101, 102, 47, 103, 56, 45, 57, 58, 106, 47, 59, 107, 45, 60, 108, 47, 62, 110, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 69, 82, 98, 71, 83, 99, 69, 100, 71, 86, 102, 88, 77, 89, 90, 106, 79, 91, 107, 77, 92, 108, 79, 94, 110, 82, 88, 83, 85, 89, 85, 86, 92, 116, 98, 100, 99, 101, 106, 108, 120, 107, 109, 121, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [89384333894226, 50712094721325, 124378885208152, 124481765518661, 50707649222968, 85895825678919, 115784993097060, 50815173149997, 58400086186040, 92695752292690, 60607700424760, 85998654797924, 115574539702840, 124568704530514, 59503892781112]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 31
  | 7 => 528
  | 8 => 540
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x69d3d935
  | 6, 0 => 0xf4ca136af490ecd5e958f037e7ac0757e61507efe50dd7abdf4548b4d12d4ba0caa79c40bed9ea00b96108cfa7c5f0db9e3a1e35932c551485d7eceb7f88ca3e701251d15f05279f594311d4591270ca4a722e714a219f00441c39d043c819493ab91ae924f37fcf232f8d6f2114506e17f6bf5a1407c3a301794a53
  | 7, 0 => 0x1c1b4f211bf5e1041be5404a1ae869901ad022891a8af6b41874ded017f731ec17f36915179f56e0166030cc15e1007b15c9631714e9bf2214a27132146ac20b13ffcb9c13b0aa69137d159a12b0971f1217d21811a581a2110d86001101aadf10c2f5050f6caed70f4dab8f0e657e930e18e35e0e150fb00d1898a10cd464e30bda75390b5267ab0b37ca880abe48610a35e04f0a16031a0a03363809928d3a098f4acd089a90f10891d3ec07b3f6a506eb86ba06702c4b061fa53005f3e1be05d95f520538722e04c8ed3704c274a2045ad5920453a716044817e303ac647f03652a7202d6b59702af43b60218019b020acf8001d9bbc600e3454100bd3370
  | 7, 1 => 0x377e35a036c2c61036ae2358365c1b033652973f35eb4f8235e429ae34f5a8ff34b1ebf2349b6d7c347ab70e33a2557d328181fc3204fa4d3164e7e830c187483056d5992fbed9f72fa77c282f996bda2f8cd8d72ea2529b2e2d98992dfeff862dcef4e22cd3970b2cc663a72c0bc31d2b57f9062b2ee6b129e34875296f9c58296ceded28e7344628c747de28b48a2f2773b8db274327e3265d76572604191425490c7824a7126b249ed59223e7ab3f23daaaca23aa15062304fb0d2273fc40226b6c7c226a3c4721b89a8620d44a1520ae5540208cfc25205b4efb2014f6c6200418631e78be8a1e21ba521df8bd821db97ebd1c7b67a51c71e4881c355ec2
  | 7, 2 => 0x5af9d14a5ae63bb05a6aa0d55a659f515a25d20559cac03a59b96e7756b3e7e0563011c755d15a34556ef3b354ff35225476faa353fe502252e892b3522f72ed50ffbcde50163bdf4f9b58fd4e50438c4deb8f024d3320ad4d00fea84cdeec904c83a5fa4bcddd2b4ba9c4c84b96cca04b5bdbda4b4d97c54b49022a4ac391134abd17144a77870c49ddea4d491384b748471d1646250cd24598f8e7450872be446036eb4405252044046dfa43ed5e42434e2aa4428bfec141dca50e3f66c3a93f61959f3f0ca2f23e64f3fa3e43a00d3dab0aa53d3953f53cabcc2d3c763adf3bdd40a63af7f12a3a5a8dcf39f0b0df399419c3395d73d23887afd2386169bc
  | 7, 3 => 0x7c4de4f57bf5e21c7b92d5907b2246947b205a2c7a9af9cf79f31e1878c5b32378975718788830f1786ac26e785591a8776d562d76f25705768628ac75b65fd375ae762f7484993f746f70fc743ee0ce7372886072fb49e7719cff2c7199e6aa70abd6ca708c04e0703d20ac70303bef6fc74e8e6f0d31046eabb4126dbdcfcb6d5cf94d6cf2dada6cf2899a6ce793366b47c2456b34f9f16b12ba756a38353a6974e50a67f50e0767479495668c1d896566451d653b971b64e4a61b6418a93863d7187c6368653462d1bbfe6236c44d62270064612176f460da198d602730d05fe8db155f57bf115e21f32a5e0501665dfd2e695d448e255beaa7ec5b2f385c
  | 7, 4 => 0xa03607f49ef5815a9e9a6f8f9e522e459dbfc3e49db3b2ca9d487c209d1992669ca0039b9bab27c59b5a5bf79aff38ec9a5d01ff9a1ae87b99d39a8b9969f8b9993a6305991a769d9907b8ee981c1dba97be88cd97bb0c79979656a296b6da38957ed42b95738f3a94b35c5a93dbdd1893d1fa3b91d10b0191945fd990faa97290c20f4b9079741d8ff2cada8e112fb38d32f1478b313f3789fc154189f3052f898c180c88dc4f82884a06e7880cee8687629a46875bae168754f2858698f625861c2e0f85ad787d847892e484554d618395fa127f6643967f0d5c5f7ebd748f7e1641fe7e0913087ded75287ddaa5077dba790d7d7f39fa7d58310d7d0d2faf
  | 7, 5 => 0xbf96f89dbf83f7c1bf16cc31be0edd4dbdaed146bda6d551bd816734bd67066dbd4bc386bcf52ed7bccc138bbc21c0afbb3418a8bace1b3bb8c36772b89a4bd5b84bc6d0b78e6097b777c4cfb754e947b7103733b6a0808bb6783b91b5a4d64fb55bb435b4b86120b33107d2b2df2d80b25f9167b2115aa0b10fec96b028fdf2afa095e0af7c2f46af6debc9af44ccefaf2f93d3af2ac814adf88a58adbefb81ad49e388ad3a037dacc4bd5cac65e7a8aba17a17ab8d39dcab3d6574ab392a54ab2b35feaa1d5a1ca9be5ca7a9979555a610798ba5f12649a5df2d46a4afd6f8a458f83ba450281ba41cfef3a40dcb03a2d4b0bba1c4a359a1bba7cca0ba5741
  | 7, 6 => 0xd8083958d79fc674d74b9fccd72631afd6cf9d79d6cee20ad654ba97d64c5e49d5fe0f03d58069dad5669d3bd56132d8d42cda16d40d082cd3b13f3bd39f0defd3984e2ad2f06e18d2d081b0d2bdc401d240b5b8d17678aed15c95a3d14c61b5d11d97c3d0f9b3c2d008803ecfcce651cf007eb0cdd53e1bcd3d5fe9cd2dcdf1ccd5d24dcc88d239cc5c9d4fcc478247cc3dd6abcc32499bcb82671bcb761153cb214f4fc945605bc8c84686c8bc9a67c863d337c861f688c7d6f5bac7560acdc5ee990cc5d9fc4ec5c6048cc56630fac55a2346c5464492c53386e3c4a27a40c47709d4c24e5a2fc1ef4465c1dcdf04c18604b2c1609695c0c99b53c0684832
  | 7, 7 => 0xf5ef30d3f5c63c0bf4b52652f48dc47df47418e3f3ff4328f3643e79f275d383f25253aef25056e8f1ee5b8bf0b3f493f0980234f02e46a4f008d9a9ee9f484bee6744aaee587d50ee42a838ee0f2c2aedb1d2a7ed0991efec953893ec1a55b1eb477ce2eae39d92eab89a10ea72a264ea4dbb54e9d2a346e95de944e8bdf12de8b96856e83190e8e73c13c8e603d098e5abbc3ae592816be4d7559fe485ba91e411372be3fe676ce2bad37ce2a40986e1e899f6e08e32fbe0277a65dfd5d471dfc005fcde50faa1dd749ccbdc8abbcedc3e8f5edc198727dc185a64dba99926db8b9fa6db57c61adae8fa02daa84752d9c529f5d92f797bd8c49050d8ab8c6d
  | 7, 8 => 0xfedb5971fe3e28e3fc792c06fc6a6169fb44f4a7fb3c0fc5f880d5c3f85763bff8534844f7c4f1aef7aedcd5f7ae3510f78595cbf77d9447f766e720f75ce064
  | 8, 0 => 0x20d44a152073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31e1f0c7f1e0615001d6cc1251d29cf891cf51ab41b7a5e6c1b2c93f61afe2ed51a8a871e1a69146e19d9378519adf713194af0fa19056fde18d249fc17beeb92179e925315ecdf7b15c9f8f414e4c638143b447a13e03d4013b9b29913b0aa691398ef50136e7e0313172ba7127e084312034bf411f2fca411aa665d1134d98b10fb98ac10cf47f7100673930fd78a7a0f5b4b4d0ebf39420c5d09e50c51f0e90ab35a530a7b81a90a6e173a0a1fa6d609de22d109362f25092d7b59090539cd072f7f9a072b44210542e9eb039fa6b50335e21d029f3d030207384501203cb500274461
  | 8, 1 => 0x4129e34b40bb7374403b100f3f6bf1183ea9d6383e8e344a3e70b6583db6d5af3d6e44253d421e443ceb48163c82caf53c5548163c1a0eb13bef7fd43b6409d33ac240543958a0f3392c4c5d38b59803379bce5137839df33758d8c136c21e2336703f89360b2631351f28e73517af4534f241283415ef49340a2dc331caa44b316461b03157935130be63352ee480802ecb0af82ecb07db2e5e87332e5ad0f42de250752d9c2f0a2c75d4d22b7606152b6276682b61d0852b1fd4852adb030f2a7f57d22a4383fa292cd5a028e43b1e27700177263c19f42629e4ba2603f20d25050bbd24582c84242898c823c8f7f1224ab559216a7a5e213adaef20d53b2f
  | 8, 2 => 0x60de9ed75ffebdc45fe8db155f42f66a5ec4e5225ec0a0d45e76f40d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd15ccd19515c9213c65c09abb45be9bf4c5bd7019d5b5f44915b104e755abc8ed05ab1743c5a659f515a3189ca58d9d41758afec955709eed656bc14ea5627727b54faa4b654b439e852f4ce4052d9dbb352c74340528778155259d3f65214412e51b693ab4fd860234f3dc68f4f23b3f54ef8d9b44d625a1e4c3413564c197ce34beff0934bc1e32f4b7de2204982a83a48c49ed0485d335647aa8650479eb2bf4747e7a84729fcca460f732745d30e8d454ab35b451c491b4464ac9d4424224d4273a13c4210a9cf41dca50e416b83fa
  | 8, 3 => 0x7b4f81ea7b0410d47a915ed17a72d5957a4a86af79eac4a4796de2c77947844078bbf1df781bbe887761408c775fe21d770394487656ba3b75ae762f75a338447506df3b7433b9e77432ac4a73f2d57473effae773d65445739aba4d6ffb47d66efb5b9c6ecdba586e9f6f316e99fac66e6019a66def1a866ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86c53776b6c3fb0cc6c2af9786c21c35c6aad1ab56990f250698745fb6905f1de689a8b9367c38335679d2e7c66a00faf668492776633c4bb65a9e55465a3f96a6589e6d0657e3cb1648b31c763c0dad363794d0762e151656256236e61c4ca0961aab76f619d587e61437d3a612176f4
  | 8, 4 => 0x980b9786973ed5bb971d1063971b78fa971576b396bfd52d95f617029575775e9462b9ff943c37c093ef512a936e5d7d924c0e4492251e76916cbbed913ca0a890bff9e990bb5efa904481bd9016997d8f7e85b78f0d1f5a8d9263128d8d8c8c8d7050208cf9d90f8ca08ee28b313f378af104c38abc432d8a59084f8a31c075891d8b7388f3d1a288d9bf08887fc317878f7c00873a7812869920c38679d8ee863e8dca85a5fba685618e7784554d618379858d8338b34d8335bccb82912c538245fc6c81a96b4a81825f168160916380bf2f2980761e008059a2527f4e6f717e66cd0b7e439ce07e29b6107dbe67387c29ac4f7bf5a68f7be06ce07b699484
  | 8, 5 => 0xb777c4cfb7304f88b6e81122b6b87180b6ad522db428e0a8b3a73663b38388a0b36f1e86b359fd8cb3491b5db2fefee4b2eae545b270e6dfb1b9b89cb1835a13b12b8a76b0ba412eafe6373aadeac070adb40031ada8e087ac857047ac0707d9aba938e9ab8d39dcab8343f3aaab0016aa83b7faa8b166afa7a52599a7451c10a7325707a69ea38aa6132c8fa5e1048ba4bc5e18a3a5a005a2dc573ea22ad984a1798e48a1227608a0580e3aa01ea3699fe86e8d9fdffdca9f7083209e7fde839e57715f9ddc40279d7dd3be9d74f3089d4346a79c975c789b2729919af4a6149a6fb1559a24df759a1ae87b99f3538199563c299953801d98a02c339856c76d
  | 8, 6 => 0xd4f48d21d4e71ac7d4950c5cd4029aa7d3dcceafd3c2bc15d3261dd9d303e22ad2ef3c3dd29025d1d220727dd134612bd08ef8b3cfe6e6c3cf7e006acf56029bcee4c0d7ce88a557ce21b05ace077de0cdfdc547cd75390ecd3d5fe9cc498e70cb9ed109cb0bf4d2caada87dcaa8a944ca6f605dc9a9074bc95ae30ec93813c2c8056c20c78ef939c74fc98cc712a95cc6ac745fc5abd254c4c3a943c4724e40c397ce49c35c2706c31a71ffc24a4dcbc2054b3fc1162fb5c01f313fbe91cc00be9151c1be3cff8dbd29a123bceb6dddbca76cc7bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b9b6b765b94a71c2b917cd8fb91526ddb7f3667a
  | 8, 7 => 0xf39a63bcf2d80fa1f2cdd8a2f28e22a6f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fa02bdf0c94cbff07ed1b1f06e3af4ef463ff4ee5c5056ec628b55ec49cb77ec02065ceb9a0147eb6e52dfe98d012ee955a311e90c618ae7b46f4be6c9add1e6b6c017e646e807e61bc707e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae24d3f82e1b418c1e02ff8c6dffc3c88dff6d8e6dfdc66f4df333469df3041e7deea97d0ded08536de2301cddd836026dd2676c2dcdb46dbdba8f6f6db9cc1d4da67937eda3bba91d980a4dad92f797bd909a4cbd8a058a1d76b586dd7575791d744e4e4d64c5e49d54d50f2
  | 8, 8 => 0xffa59132ff42f187ff11ddb5fea82cddfe9888c1fe1aa226fcfd74c7fcd07d12fc481500fbdf11d5fbd7cab9fba678c4fb8c9ad2fa3b72c5f92147e3f891dd94f7e6f7f4f7c4f1aef7705476f6ba45b7f5fca222f5d284e5f589f083f52ca743f4e5aef1f4a87c20f43ab31cf412b20e
  | 9, 0 => 0xf7e6f7f4f1b3c92fddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eac905a35aa83b7faa11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a1419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffeca0a0ffeca0a0ffeca0a0ffeca0a0ff00ff00ff00ff00ff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff000000000000000000000000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a033333333333333333333333333333333ff00ff0000ff00ffff00ff0000ff00ffffff0000ffff0000ffff0000ffff0000ffccfcccffccfcccff00f000ff00f000
  | 0, 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffffffffffff000000000000000000000000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 3 => 0xffffffff00000000ffffffffcccccccccccccccc00000000000000000000ffff0000ffff0000ffff0000fffffcfcfcfcccccccccfcfcfcfccccccccca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffcc0000ffcc0000ffcc0000ffcc0000ffffffff00000000ff00ff000000000000000000ffffffffffffffff00000000
  | 0, 4 => 0xff00ffff00ff0000ff00ffff00ff00ffffffffccccccccffffffffccccccccfcfcfcfc00000000fcfcfcfc00000000ffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f03030303333333330303030333333333ff00ff00ff00ff0000ff00ff00ff00fffcfcfcfcccccccccf0f0f0f000000000
  | 0, 5 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000cccccccccccccccccccccccc00000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fcfcfcfccccccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 6 => 0xafaaafaaafaaafaaafaaafaaafaaafaaff00ff00ff000000ff00ff00ff000000afafafafafafafafafafafafafafafaf333333333333333300000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000
  | 0, 7 => 0xccccccccccccccccffffffffffffffff33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafffff0000ffff0000ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000cccccccccccccccc888888888888888833333333333333332222222222222222
  | 0, 8 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffccfcccffccfcccffccfcccffccfccc5550555055505550555055505550555055555555555555555555555555555555ccccccccccccccccccccccccffffffffccccccccccccccccffffffffcccccccc
  | 0, 9 => 0xfffffffffffff0f00000000000000000ff00ff0fff00ff0fff00ff0fff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00ff00ff00ff0000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 10 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ffffff0000000000ffffffffaaaaaaaaffffffffaaaaaaaa00000000fffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f00000000000ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 11 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc000003330333033303330333033303330333fc00fc00fc00fc00fc00fc00fc00fc00ffccffccffccffccffccffccffccffcc
  | 0, 12 => 0x303030303030303030303030303030350505050505050505050505050505050000000000000000000ff00ff00ff00ff33333333333333333030303030303030ccccccccffccffccccccccccffccffccaaaaaaaaaaaaaaaaaa00aa00aa00aa005555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffff
  | 0, 13 => 0xff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcffffffff00000000aaaaaaaa0000000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaacccccccccccccccccc00cc00cc00cc00
  | 0, 14 => 0xffaaffaaffaaffaaffaaffaaffaaffaaff000000ffff0000ff000000ffff0000fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaffff00ff00ff00ffffff00ff00ff00ffffffccffccffccffcc0000000000000000fffffcfc00000000fffffcfc00000000
  | 0, 15 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf00ff00ffffffffff00ff00ffffffffffa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaff00ff00ff00f000ff00ff00ff00f00000000000555555555555555555555555
  | 1, 0 => 0xffffffffcccccccccccccccc00000000ccccccccff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffffffffffa0a0a0a0a0a0a0a0a0a0a0a0afafafafaaaaaaaaafafafafaaaaaaaaffffffff00000000ffccffcc00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 1 => 0x33333333333333333333000033330000ffffffff00000000ffffaaaa00000000fcfcfcfcfcfcfcfccccccccccccccccc00ff00ff00ff00ff00ff00ffffffffff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ff00ff00ff00ff00ff00aa00ff00aa00
  | 1, 2 => 0xff00ff00ff00ffffffffffffffffffffffffffffffaaaa0000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffff00ff0000000000ff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ffff00ffffff0000ffff00ffffff0000cccccccccccccccccccc0000cccc0000
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 1, 4 => 0xffff0033ffff0033ffff0033ffff0033ffffffff00000000fffff0f000000000ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aafff0fff0fff0fff0000000000000000000000000ffffffff00000000ff00ff000f0f0f0f0f0f0f0f0000000000000000ff000000ff000000ff00ff00ff00ff00
  | 1, 5 => 0xccccccccccccccccdddddddddddddddd55555555555555555050505050505050ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fcfcfcfcfcfcfcfc0000000000000000ffffffffff00ff000000000000000000fffcfffc00000000fffcfffc000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 1, 6 => 0xcccccccccccccccc00cc00cc00cc00ccff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 1, 7 => 0xfcccfcccfcccfccc00000000000000000000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000ffffaaaa00000000ffffaaaa00000000ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000
  | 1, 8 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00fffcfffcfffcfffc0000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccffffff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000
  | 1, 9 => 0xf0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff555550505555505055555050555550505454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000
  | 1, 10 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00ccaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00fffffff0f0fffff0f00000000000000000ababababababababababababababababff00ff00ff00cc00ff00ff00ff00cc00
  | 1, 11 => 0xffffffff00ff00fffffffffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff55ff00ff55ff00ff55ff00ff55ffff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ff00f000ff000000ff00f000ff000000aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 1, 12 => 0xfffffcfcfffffcfc0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000fcccfcccfcccfcccf000f000f000f000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffffffaaaaaaaa00000000000000000f0f0f0f000000000f0f0f0f00000000
  | 1, 13 => 0xffffffccffffffccffffffccffffffcceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefffff0f0fffff0f0fffff0f0fffff0f0fffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafaccccccccffffffffccccccccffffffff
  | 1, 14 => 0xffffffffffff0000ffffffffffff0000ffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffffffffccccffffccccffffccccffffccccffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffffffffffff0000000000000000000000000000000000005555555555555555
  | 1, 15 => 0xf0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaffffffffffffffffffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffff00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeefffff000fffff000fffff000fffff000
  | 2, 0 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 2, 1 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffffffffffffffffff0000ffff0000000000000000ffff000000000000fffffffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000
  | 2, 2 => 0xff00ff00ff00ff00cc00cc00cc00cc00ffff00ffffff00ffffff00ffffff00fffffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ccffccffccffccffccffccffccffccff
  | 2, 3 => 0xff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff00000000000330033003300330033003300330033ffffffffffffffffccccccccccccccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffff00ffffff00ffffff00ffffff00000000ff000000ff000000ff000000ff
  | 2, 4 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc0000000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa
  | 2, 5 => 0xffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f00000005555000055550000555500005555fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 2, 6 => 0xffffffff00000000ffff000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000fffffff0fffffff0fffffff0fffffff0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaff
  | 2, 7 => 0xffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffffffffffff0000ffffffffff00ff00ff00ff00ff000000ff000000
  | 2, 8 => 0xffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000
  | 2, 9 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffaffffffffcccccccc0000000000000000ff00ff00000000000000000000000000
  | 2, 10 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x20080a0c0e801808090e06c200060d0640c050380183009010180a076020242e0503801808090b0180a076048082a0503801808090a04c0a0060902404050603582204048080a0c6020240a0c0800181e02030141c0d602024040c058018120a030140e0060202410060380180803010180a006
  | 6, 0, 1 => 0x8090106c0029607808500503835812020e06c3e006048180a07138018081a01004360061302404250d80181202030140e2460202404050388d808020e06c3a00602024041b1100180809030140e2160202404200d80181202028303e00602024040c000798220404808381b6
  | 7, 0, 0 => 0x1012020301c70007000101e020301436007000101202030146e00700010122b0281c202a70001012360281c62007000100406028d43a007000101202038c4003470002404190301c001e70001012020281c660070001012320281c62307000101206028bc20007000b8122d03014360070001012020d800541e70001012061601c200070001012021581c162a7000481e02030140e0d7
  | 7, 0, 1 => 0x1012020301486007000101202210c4001e7000101202031040e0070001004010286c3a007000100407058c43a007001000809010180e0070001004060387400347000fc2204048080e3170001012020301c7c007000101202030147a0070001064060281c3a307000440809010a00a07700010043c0281c6200700010123b1d01c16007000101206038e42000700044080901018361e7
  | 7, 0, 2 => 0x1090090104c0a007000101202030148e00700048120203014840d700024041c0301c3e00700010124603014840070001004130281c3a00700010040621074001e700044120203014361f7000481202140140e0d7000103402008180e007000fc2204010180e1d7000981202128180e007000440809010140e457000100a07188403a0070002404050d87c002a7000101244010180e007
  | 7, 0, 3 => 0x80c05210743e0070014c04520281c3a007000440809010180e3970001012060281ca200700010120209814a0007000101202030140e4f7000440809010180a2f7000101202030d4001e700010124e030140e0070004408090101858077000240405210c43e0070001012020281c9a00700010044c0281c3a007000440809258180a07700010124b030141c00700010124a0281c92007
  | 7, 0, 4 => 0x10342d030140e007000101258010043600700010120718840001e7000440809030140e107000481202030b00e0d700010120602838200070001004060295c3a0070004408091d8e80a077001581202030140e0070015408090a0180a0070001012020301c0029700048124b030140e0d70001012360301c001e70000008090107036006001502409010180a0770001012320301c601e7
  | 7, 0, 5 => 0x1012022601c001e7000240407058c43e007000246c060281c3e0070002404060387c00347000100c0708074001e70002464060281c3e307001740809011700a0770004812020301c160d70001012020981c001e70001012022d81c620070001012460301c160070001012020301cb40070004408020281c621d70001012582c8180e007000240406028d43e00700010124b0301436007
  | 7, 0, 6 => 0x2404130281c3e0070002404062107c001e70001012020301cc80070014c12022901c001e70001012020318c0e007000080c07058743e007000100406029883a007000fc2209010180e1f700010120203014c20070001012060281cc0007000240a07188403e0070001004060297c3a0070000878060281c3e0070001012022f01c620070004812060281c200d70002404010286c3e007
  | 7, 0, 7 => 0x4408090101c621e7000101e020281c6200700010120203014d400700010120203014d2007000440809010180a0e70001012020e014360070001012060299820007000fc080901018840070001012063401c200070001012020286cce00700024044c0281c3e007000b8122d0281c62007000180a07080743e00700010120203198160070001004050d8c43a0070001012060281cca307
  | 7, 0, 8 => 0x481202030141c0d70002404060295c3e007000101232030140e717000440809230180a077001c01202030140e0070004408020301c3a1e70001012060281cde00700008323c030140e00700010126e030140e007000101202031b40e0070001012460281c002a7000440809011b00c07700154120203014d6007000b85a060281c3a0070001012020291c18007000246419030140e307
  | 7, 0, 9 => 0x2404060297c3e00700044080901018d007700008ec060281c3e0070002404062d81c3e0070004404060281c3a1f7000240c070807c001e7000240419260140e0070001012020d8c4001e70001012062102c200070001012750301c200070001034020301484007000101274010180e00700010120203014e60070004412020281c621f7000240419030140e007000101272030140e007
  | 7, 0, 10 => 0x240406029e83e0070002404050d8c43e0070002404062f01c3e0070001012021a82c62007000101279030140e00700048120203014360d7000b8122d0301c001e7000240406029883e0070001004280281c3a0070001012460301436007000440809010180a6670001012140301c16007000fc08090301c2000700010120203014f00070001012770a0180a0070001004060d874001e7
  | 7, 0, 11 => 0x101202038e462007000101206029f8200070001034060281c20007000101232030140e30700044080901018840b7000440809011d40c0770001096060281c3a0070001012021601c62007000101202029f462007000080c050d8743e00700010120203014f800700010643c030140e307000b812060281cf600700010124b0281c62007000100405039143a0070001012051a8c420007
  | 7, 0, 12 => 0x250202030140e0070001012020311c1600700010120602a002000700010043c260140e00700010120203014fe007000fc2204048080c077001742204048080a1b70001012021401c001e7000101205038c42000700010042b0281c3a2a7000101232260140e307000440809030148410700024041903014c4007000100406028bc3a0070004412020301c3e1e70003c04060281c3e007
  | 7, 0, 13 => 0x10124b0301c001e7000101288030140e0070002404060281d0e0d70002404060387d0c007000101285030140e0070002404280281c3e007000101202032100e00700010120203015060070002404060d87c001e7000440809010146a3170001012060291c2000700010120203914001e700010120202a08620070004408090a0180a07700010763a0281c3a0070001012021281436007
  | 7, 0, 14 => 0x440809010140e31700010120246814360070001012060281d180070001012360316c0e007000448004048080c0770001012021581c541e70001012520286c20007000240405039143e007000440809010180a7e70004408090301c161070001012020281d1600700044081a010180a0770001012060281d140070001004060281d12007000fc080901018360070001012022906c16007
  | 7, 0, 15 => 0x10040718874001e7000240406028bc3e007000101293030140e007000100406028383a0070002404061601c3e00700010043c03014c40070001012020301d24007000112202030140e007000440809010180a80700010123b1d01c001e70002496060281c3e00700010124603014fc0070001012064801c200070001012020301d1e00700010123203014c4307002381202030140e007
  | 7, 1, 0 => 0x481202030148e0d7000101202030140e9670004804060281c3a0d7000240c05038403e00700024763a0281c3e007000240406038e43e00700024041903014840070004812020281c620d70001012060d82c2000700024042b0281c3e2a70002404950286c3e007000101244230180e0070001034020301436007000240494030140e0d70001012460281c62007000440809010180a477
  | 7, 1, 1 => 0x440809010180a9c7000100406029983a0070001012020d82c002a700010129b030140e0070004408090101920077000b8122d030140e0070002432060281c00307000101206029a4200070001012023401c62007000113402030140e00700010120203015320070001012024c0140e007000440809011480a1b7000080a07188743e00700010120202830000d70025c0809190180a077
  | 7, 1, 2 => 0x1012022102c62007000101236030148400700010120203108003470004812020301c1a1e70001012020286c00a17000440809030143610700010123203014843070001012460301c001e70001012a0030140e0070002432060281c200070001012024f8140e00700044080901018360b70001012050d840002a7000113c02030140e0070002404190301c160070002404520281d3a007
  | 7, 1, 3 => 0xfc08090101c620070001004062102c3a0070001004750301c3a007000fc2204048080c4270001012a5030140e00700010120602a90200070001012020301d461e7000101205210c4200070002404060281d4400700010043c030148400700024b019030140e0070002404071887c001e70002496060281c000d7000441202030140e1f7000240406028383e00700010121c0301c20007
  | 7, 1, 4 => 0x245a060281c00aa70001012320301c16307000101206028d42000700044080901014362a7000255202030140e007000fc08020301c3a007000101202030d41600700098080901004360070001012020281d500070001012140281c6200700010120203198001e7000114e02030140e007000100c05210403a007000248c060281c3e007002981202030140e007000080c070e87c001e7
  | 7, 1, 5 => 0x101207058c420007000101202030155c00700010120603840003470001034020281c62007000440809010700c077000240406029983e0070002404063401c3e00700010120203014fa0070004408093a0080c077000101202028dc620070001004051a8c43a0070002404060281d5aac70001012360301c1600700010124b030140e0070001012020286c00ab70004412020c8180a077
  | 7, 1, 6 => 0x2d01202030140e0070001012b3030140e0070001012060281c200070001012022601c160070001012130281c20007000101202032c80e00700010120621040001e70001012060281d62b07000100c07058403a007000fc2204048180e1070001012020981c160070004408090101484317000101202032bc0e0070001078060281c200070001012024a814360070001012010286c20007
  | 7, 1, 7 => 0x257002030140e007000440809010180a357000240419031a00e007000101206038416e0070001012140301c001e70002404062102c3e0070014c12022901c1600700010040602a003a0070002404750301c3e00700010120203015040070206804060281c000d80001012020291c6200700010124c0281c20007002d808095a8180a077000240419030143600700044080203014841d7
  | 7, 1, 8 => 0x440809010040a1b70001004060281d7c0070001012060295c200070004408090101c16317000257a02030140e0070004408091b0180a077000440809010180e347000fc12020301c3e007001557809010180a007002ec122d030140e00700010123a0281d740070001004060291c3a007000240c05210403e0070014c12520281c200070001012b9030140e0070001012021a8c4001e7
  | 7, 1, 9 => 0x4408090104c0a07700010120203015800070001122060281c200070001012024801c6200700044080901018841e70001004520286c3a007000101e0203014840070002404051a8c43e0070004408020301c161d70004408090281c62107000101e02140140e0070002428060281c3e0070001012020301c00bf7000b8122d03014840070004408021e0180a077001540809010148a007
  | 7, 1, 10 => 0x10120602988200070001012020d82c6200700010123603014360070001012020306c003470001012020330c0e0070001012060297c2000700000080901014180060001012320301436307000101202030800e007000440809011300a077000101202159780e2a70001012062d81c200070004408060281c201d70001012c2030140e007000440809010180a077000101202608140e007
  | 7, 1, 11 => 0xfc2204048080c1b7000101232031a00e30700044120203014841f700044a609011480a0770001012050d8c420007000101294030140e3070001012062f01c20007000481202030140e0d7000101e4b030140e0070001012020311c001e7000101202030140ec5700010043c0301436007000240406029f83e007000240c07058403e0070006804060281c3e007000118809010180a007
  | 7, 1, 12 => 0x2404950281d9e007000101202030159c007000101202030159a007000100c050d8403a00700010120203015980070001012020301d9600700024040602a003e00700025942d030140e007000440809010180a5770001012c9030140e007000b8122d0301c160070001012060281d900070001012020281d8e2a7000240405038c43e0070001012c6030140e0070001004060d82c3a007
  | 7, 1, 13 => 0x101202140b00e0070001012020301c44007000440809010180a5f700010124b140140e00700010120203015a800700044080901018b6077000101202261a00e007000245a060281da60070001012020301da41e700010120203015a200700010123b230140e0070004408090301c201e7000101e060281c200070002404060291c3e0070001012d0030140e0070001012022906c001e7
  | 7, 1, 14 => 0x1004050d874002a70036c12060281db40070001012d9030140e0070001012021401c160070004412060281c201f700024040602b603e007000440809010143631700044080901018bc0770001004060281dae0070002404520286c3e0070001012060281dac0070001012066a81c200070002404190281c620070004412020301c161f7000440809010180a62700010124b0301484007
  | 7, 1, 15 => 0x10124b030b00e0070001012020286dc00070002404060281dbe007000445c09168180a077000101202039141600700010041c0301c3a0070001012020391472007000103432030140e0070001012026f0140e00700044080203014361d70001012280281c200070002404064801c3e0070001012060281dba0070001012060d840001e70000832060281c3a0070001012dc030140e007
  | 7, 2, 0 => 0x440809500180a077000101202030140ee7700399ca09010180a0770002404063181c3e00700010124b0301c16007000240c050d8403e007000101202033900e00700025c6060281dc40070001012050391420007000fc0809010180e007000100405210c43a00700044080f010180a07700010120203014a0e170017408090101436007000101e02030141c0070002404060d82c3e007
  | 8, 0, 0 => 0x1004e9030140e1d004000001102024040602909c0009010180a070807c01000020240475030140e008000101202030140eda004000080901018a4070007a000040480832060281c010000001012060382c20007000440809010180a1b0040000809010b40c05038020002e048080c050387c010000202404060281c00e18000980809010180a42004000080901019d0050380200004048080c0503ab401000020240c05038c420008
  | 8, 0, 1 => 0x101202029400e4500400008093b8080a071880200004048c804060290801000023bc1202030140e00800010123b010180a070040000809033b80a07080020003f0202404060281c0100017024042d030140e008000101202030140eed0040001258010180a070f802000ec0202404060281c01000023ac12020301c001e8000101202158180a070040000809750080c050380200000020240405038c400e002a82404060281c3e008
  | 8, 0, 2 => 0x3ac1202030140e1f0040000809010180a070003600004048080c0503bc80100002024044a030140e008000980809030140e100040000877010180a070e80200004010180a070e800550000202404060281c00f18000440809010180a0718c0000809010180a07001c600004048080c0503a7401000048080c520281c3e008000442404048080c0503c0000809010180a0778002000000202404060291c00e00090101202030141c008
  | 8, 0, 3 => 0x2204048180a07083800080901019ec050380200004048ec04060295c0100002024040602bd40e008000109009030140e100040000809012d40c050380200004048080c0503b80010000202404e90301c001e8000000809011480a1b0038000809190180a07000c200004048080c0503ae801000000440809010180e0b7000109009010180e0b0040000848049dc040602802000047a024040602908010000202404060281c00f38
  | 8, 0, 4 => 0x80901018360b003800080901019f2050380200009013a40c050387c010000202464060281c2000800044080901019dc0503c00008f8048080c050380200004048180a50038400100008811ca09010180a078000101232010180e0b004001ee04048080a07188020003f0881012020301c010000202404060281d62008000101202031400e0b0040002404048080c050d80200004048080c50038e4010002e8101202030140e008
  | 8, 0, 5 => 0x11e809030140e1000400008090112c0c050380200000048080c050387c00e002981012020301484008000444c04048080c0503c00008092c0c80c050380200000020240c050d84000e000202404010281c62008003980809010180a070040000809010ac0c5e0380200004049dc0406038003d000023f41202030140e0080001012020301c002a0f4001f8110202404060281e00004048080c0503bec01000023e81202030140e008
  | 8, 0, 6 => 0x101302010180a070040000809010180a07808020000404c0004060281c010000881012020281c62008000101202030140eff0040001277010180a070f80200004048080c0503b1c01000170101202030140e0080002404060281c3e001540002204048080c5c0281e00011021201202030140f000020240406029083e0080014c0809011480a070040000802008180a070e802000fe088101202030140f0000202404060281c00308
  | 8, 0, 7 => 0x101202030140e870040020c04048080c0503802000000202404050d80054e00020260a02030140e008000440809190080c0503c0000809010180a07002c200011020080c0503874010007b81012020301c001e80015408090104c0a070040000809010180a070800200053020240406028bc010000202476021d0140e008000980809010180a1b0040000809010180a078200200011020240406029400f0000240c1202030140e008
  | 8, 0, 8 => 0x3dc1202030140e1f0040016c04048080c05038020000486024040602908010000202404060382c3e008000101202030140f0b00400022047a02404060281e000040480a14060281c010000001012020e0180e0070014c0809030140e100040000809014240c050380200004048080c050380211000000440809010180a1b7000101202168180a420040020e04048080c0503802000000480832060281c00e002981012020301c16008
  | 8, 0, 9 => 0x240401030140e1f0040000809190080c68038020002e020245a060281c010000881012020301c001e80001012024a0180a070040021e04048080c050380200000020080c052107400e000202476020301484008004380809010180a070040000809168180a07000c200004048c804060286c0100002024050d030140e008000101202158180a4200400008092c00802060380200004048180a070807c010000001012020290862007
  | 8, 0, 10 => 0x809010180e001a380008eb048ec04050380200011298101202030140f000020080c05038c43a008000101202230180a070040000004048c80c05038c1c00048602404060382c01000020245a060281c20008000480802030140e1d0040000809010180a420003600004048080c050380155000000101202030146a007000101202168180e0b00400008f4048080c050d80200012020240405038c401000020240d100281c20008
  | 8, 0, 11 => 0x44c0809010180a07004000a804048080c050380200000020240a071884000e0002024041c030140e008004480809010180a0700400008092c0b40c0503802000040480856060382c010000243012060281c200080025c0809010180a070040000809010180a073380200011048080c050387c010000202404060281e220080001012060281c20da00400000040480802050d801c0000020240407058c400e00000101236030140e007
  | 8, 0, 12 => 0x101202770140e310040001202030140e1f002b200004048080c058b81c01000000100c05038403a00700010123b030140e100040000916048080c0503802000048a82404060281c01000021201214030140e0080000008090104c0a070038000004048080c4200079c0004048ac0c0503840010000001004060382c3a00700010123b010180e0b00400008090101a280503802000110202404060281c3f000000fc2204048080c077
  | 8, 0, 13 => 0xa609011480a070038000809030140e100003600004049280c0503840010000202404060281e3a008000480809010180e000f40000802033b80a070e80200004048080d1c0290801000020263602030140e008000123409010180a070040000809010180e0b0003600004048080a071880143000022f01202030140e0080014c0809010180a1b0040000919048080c05210020000002024044c0281c00e000202404060281e30008
  | 8, 0, 14 => 0x1012028f8180a070040000848048080a07188020000404808560503800550001701012020301484008003dc08091b0180a0700400022048602404060281e00026020080c050387401000020263c02030140e0080001012020301484001840000809010180a1b0f8020001102024042d030140f000021201202033b80a0080001012020301c62000f40000009010180a420f801c0026020240405038c4010005d8101202030140e008
  | 8, 0, 15 => 0x4408091d8080c0503c000080901014a007188020003f088101202030140f0000202404060290820008000123209010180e0b0040024804048080c050380200009010180a071887c0100000010120603840001e700010120203016460700400022040480856060281e00012048080c050387c01000020240c0503ac420008004880809010180a070040000809010180a0700486000000881012020281c62e00020264002030140e008
  | 8, 1, 0 => 0x1012061d0140e100040000809010500c050380200004048080c0705800610000243012020301436008000100406029400e1d0040000009010180e0b0f801c0004049600406029080100004b8c04060281c3e008000101202030e80e0b00400008090149c0c0503802000048c8240c0503840010000202464020281c62008000101202168180a1b0040000809930080c050380200004048080c0503c9401000000440802030140e1d7
  | 8, 1, 1 => 0x125409010180a070040000004010180a1b0e801c0004048ec04060286c010000881012025a8180a078004a40809010180a070040000809650080c0503802000049402404060281c010001701012020301c1600800011e809010140e310040000809010ac0c050d80200004048180a070800061000000240c05038403e007000106402030140e1d0040000004048080a1b18801c00110202404060281c1b000020240d1c0281c20008
  | 8, 1, 2 => 0x10120203014360006c0025a04048080c0503802000110202404060281c010000202404060281da6008000101202030140f2c004000001102024040603879c0004240240406038003d0002a81012020301c16008000101202128180a070040000809010180e0b08002000049582404060281c01000000b8122d030140e007000240406770140e1f00400008eb048080c05210020002e020240c0503840010002e8440809010180a078
  | 8, 1, 3 => 0x44080901018740503c001cc110202404060281e00004048c80406038003d000988101202030140e008000101202031480e0b00400008092c0180a0708002000db0202404060281c0100002024040602cc00e008000101202031400e000f4001ee04048080c5b0380200011024641202030140f000020240406978140e008000981202030140e1f0040000809030140e10002c200055020240c050384001000024b81202030140e008
  | 8, 1, 4 => 0x809010a00a070038000809010191a050380200009010180a070fb3c01000090101202030140e0d800011d609010180e0b0040000004048080c1b00079c00110202404060281c61000020240c520281c20008000101202998180a07004000a604048080a0718802000000882404060281c3ee00020266402030140e008000101202030140e005640002409010180a070003600048048080c050387c01000088101202034700a078
  | 8, 1, 5 => 0x44aa04048080c0503c0002204048080c050384200004010180a070e87c010000202404068e01436008000000809010140e4500380008f404960040603802000049a02404060281c01000048c804060281c3e008000123209010180a1b00400008eb048180a070800200004048080a071887c01000088b80809010180a078000101202008180a5f004000a604010180a070e80200009010180a500387c010000202404060281c00a38
  | 8, 1, 6 => 0x809010ac0a071538002204048080c520281e0000404ba40c050384001000020240536030140e008000101202168140e310040005c04048080c050d8020001102024b002030140f0000202404e90301c16008000101202030140e6500400000040492c0c0503801c00040480a6a060281c010007a02404060281c3e008000480809010180a070040000809010180a1b000c200000048080c050d87c00e00048092a060281c3e008
  | 8, 1, 7 => 0x809030140e100038000809010ac0a071880200011023ac1202030140f00000010123b1d0140e00700010133a010180a070040000809010180a1b0800200139048080c050387c010002981012020301c001e800010042d030140e1d0040000809014e00c0503802000091900832060281c01000023ac12020281c002a8000121809010140e310040000809718080c0503802000b6088101202030140f000020266e02030140e008
  | 8, 1, 8 => 0x14c1202030140e1f00400008093b8180a070800200004048180a0708000550000200856060281c3a00800011ca09010180a0700400008090101a78050380200000020080a071887400e000202476020281c62008000101277010180e0b0040000809010ac0c0540002000040496004060286c010000202404060387c001e80001012020301c1600154001ee04048080c0521002000048b0240c050384001000024ec1202030140e008
  | 8, 1, 9 => 0x1004060281c3a0006c0000809010140e3170002000049f82404060281c0100002024042d0301c001e800010120200819dc07004000220404809d2060281e0013e0202404060281c01000023ac120203014360080002404060281c3ee2004000093d048080c0503802000040480802060290801000020240405038c4000d8003f00809010180a070040000809010180a0700286000041d8080c050387401000023ac1246030140e008
  | 8, 1, 10 => 0x240406740140e1f0040000809010180a073d80200000020240407188003ce00130101202008180e0080002404060281d5a1f0040002204048080c052100200000088101202030140ee000243012020301c001e8003dc0809010180e0b0040000809010180a4703802000fe0202404060281c01000020268402030140e0080001218090101920070040000809010180a470003600004048080d410281c010000202404060281c01408
  | 8, 1, 11 => 0x48080f010180a070040000004049180c0503801c0004048080c050380157000088101277010180a0780000008020301c3a000f380008091d8080c070007a00004048080c05a201c010000246412020281c62008000440809010180a0715400008eb240080c050380200009010b40c050387c010000250c1202030140e008000101202158180e000f40000832010f00c0503802000f7020240c050384001000023ac1202008140e008
  | 8, 1, 12 => 0x101202035180a070040000802034700a070e802000040101874050387401000020240406038001a1e800024042b030140e1f0040000809012540c050380200004048080a0718800610000202402060281c200080000012020281c621f00380008091900898050380200004048180a07081240100002024051c0281c62008004301202030140e1f0040028a04048080c0503802000000902404060281c1ae00020246402030140e008
  | 8, 1, 13 => 0xb80802030140e1d0040000809010140e318200200004048080c0503802930000881012060281c200080001012022c8180a070040000004048080c0533001c0004048086c060281c01000020246402030140e308000440809010180e0b0040000802030140e1d000c200004048080c0503802910001701012020281c62008000101347010180a070040000002030140e1d0f801c00091d8080c050387c010000202404060281cd6008
  | 8, 1, 14 => 0x24040602bd40e1f004000aa04010180a070e80200004049600405038c401000020080c05038403a0080036c0809030140e100040000809a50080c050380200004048180b3003840010000901012020301484008000127209010180a070040001202030140e1f0003600055020240405038c401000021603402030140e0080001012020281c62100040000809010180a070034a000117b8101202030140f000090101202140140e008
  | 8, 1, 15 => 0x1012020301c00300f40029804048080c0503802000f70202404060286c010000002404060387c001e7000480809258180a07004000a604048080c050380200004048c804060298801000020269602030140e00800010b002030140e1d00400008eb048080c053f002000000202404062102c00e000202404061d01c001e8000000809011d40c0700380022040480802060281e0005502120120203014010000246412020301c001e8
  | 8, 2, 0 => 0x2404061d0140e1f0040002404048080c0705802008092c0080c05038001b2001701012020301c001e8000101202030140e1f004000003f02024040603801c0119048080c050387c010000202404060281dc400800011d609010140e31004000094e048080c05038020000401018a40503874010002a810120203014a00080004808090101858070040000004048180a4208001c014d0202404060281c01000048085a060281c000d8
  | 8, 2, 1 => 0x1540809010180e000f400008090101a20050380200004048080c07080003d000048080c050387c00308000000809010146a310038002404048180a0708002001500202404060281c0100002024040103014360080001012020301c16310040000004048500c0503801c00090101a38050387c010000253c1202030140e008
  | 9, 0, 0 => 0x2a8101202030140e0080202404060281c20008170101202030140e0080202404060281c003080002404060281c3e0070202404068e0140e0080202404061d0140e008024641202030140e0080001012020301c001e70202404060281c000d80001004060281c3a007020247602030140e00802024042b030140e0080001012020281c62007024301202030140e00802024042d030140e008
  | 9, 0, 1 => 0x20240406770140e0080001012060281c200070001012020301c160070202404060281c62008090101202030140e0080001012020301484007088101202030140e008020240401030140e0087b8101202030140e00802024ee02030140e0080202404060281c002a8000101202030140e0070202404e9030140e008023ac1202030140e008020240406290140e00802024b002030140e008
  | 9, 0, 2 => 0x202404060281c3e008298101202030140e008023d01202030140e0080001012020301436007020246402030140e008020240406029400e008000440809010180a077021201202030140e008130101202030140e008
  | 10, 0, 0 => 0x101202030140e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xe38c0e01cc0e7332039b6b3332df8000783f00f81fe07e01f9fe01cfc000001c7c73ef0f38f8e3f0f0de5fffe000000007ffffffff80000000000000000003f3c000363ffffff81f8003fff0000007ffe01fffe0f00003c1ffc7fefff3ff8fffff0fffffffffffffff8000000000000000
  | 0, 1 => 0xfc00ff8000003fff00000000000071c60700e607399901cdb40000003fffc00000000000000000000000000000000000066000006c660053fffffff8e0e3043c31c1c703c3c8681f87fc000ffe0007ffe000001f0ff003fe000000fffc00000fffff80000000ffe39f0001f80007fff83c
  | 0, 2 => 0xfc0f0ffe000fc03ffc000ffc007e7e07ffc000ffe0007ffe01fffe0f000003e07f83fff03f00fc00ff1800700000398000000073007fff83c0000000000003fc0fc03f330029ffffffffffffffffffffffe0000000000000000000fffffffffffffffff81fff0003fffffe0007f80007c3
  | 0, 3 => 0xffffffffc000000003ffffff80000038f8e7c00000000000000000ffc01ffffff0003fffff000007e000000e3e39f7ff9ffc7ff8786f2000000000000330000036330029f8000000000001e1e000001ffffb03fffc000000000003fff0000000000001fffffffffffffffff8000000
  | 0, 4 => 0xfc0f007ffe003fff0003fffffc1e7fff8038f8e7dfffffffffe1e1bc8000000000000fff3ff8ff0000001fffe000000000000000007ffffff0000f07e01f0003f03fc0c03fc607fffffc707182001800e001e1e4340fc001fff800fffc000ff0000f86000000e3e39f7f81f807e0000000
  | 0, 5 => 0xe38c000000003332039b6b30029fffff803fff001ffffffffffffe0f00fc0000000000003fff000000000000000e3e39f7879c7c718000000ffffffffffffffc0fc03f3fc039f8000783f00f800000000000000000000001c7c73e00000000000000000001e0fc03e07f81f807e0000000
  | 0, 6 => 0xe3fc0e01fe0e733203ff6b33fedf81f80000000000007ffe01fffe003fffc3e07f83fccfc0ffdbccffbffffffff1c1c608000000000000000ffff0f81fe0fc0320398080330407fffffffffffe0007ffe01fffe0f3fffc3e07f83f00fc0ff0300ff18007e000fffc000000000000000000
  | 0, 7 => 0x71f1cfbfffffffffffffffffffffc0000001e18e0e381e1e4038e303e07f83fccc80e6daccffbfff801ff0000000000000007fff80003f0f07ffff03fc0fffff3ffff9f8000003f000000007e0001fe000f0000001c7c73ec0c00e0c2c0c0965ffffff1c1c6086040030c060610d
  | 0, 8 => 0xffff0e01cc0e7332039b6b3332df8000003f000000007e0001fffe0f00003c1f807c0cc00000d8cc00a7e000000ffe39f7879ffc71ffffefe0070f07e33f00cc0fc6490cccd000e39f8ff19f8c666fe324a6666900000001c7c73ef0f38f8e3ffffffe000000e3e39f7fffffffff8786f2
  | 0, 9 => 0xfffffffe01f0000000000000000001ff803fff07e0007ffe07fffe0f3fffc3e07f83f00fc0ff0300000000001e0fc03e00001f80007f8003c03f0007ffe000000fffc000000007e07ffff00fffffffe01fffe01ffc0003c00007c0ff00000fc0000e07ff19ff03981cfffe0736d7ffffff
  | 0, 10 => 0x3800001cc003300039b6333329fffff800000001ffffffe000000003fffc38073039fffffffffccccb7e0001fffffffffffffffffffffffffffff07e01f03ffffffffffc039f8000000000001fe07e01f80000003fffffe07fffffffc0ffff0000f87ffffffffffffe6640736d66665bf
  | 0, 11 => 0x1c00e333003836b3302df80000038f8e7de007001c1e0018c80003c1f807c0fffffffffffffffe0000000000007f81f807e7f8073f0000000000003c3ce3e38fc3c3607fffffc0071821e1800e38001e404000001ffc0000003ff800fff007807e000ffff9f7879ffff1ffffefe
  | 0, 12 => 0xffff0f800e004003001c00003c000000783f00f806607e00486600800000000000000fffc000ff0000f87ffffff1c1c6087803800e078010d0000007fffcfbc3ce3e38fffff7f71c60700e607200001cc0199980f071cfc1f807c03337f19253300401f81ffffffffffffe0007f80007ff
  | 0, 13 => 0xfc00ff8001f03fff0003f00003e181c0003fe60000007fcc01fffe0f0000001c7c73ef0f3ffffff0f0dfe000000e3e39f7ff9ffc7ffff87ffffff000000003332039b680000000e39f8ff19f8c0007e32006666003fe3c38073039fffc0e6ffccccb7e000000e3e39f0001c7c007878030
  | 0, 14 => 0xe3fc0e7ffe0e7332ffff6bfffedf80007fc000000000000001fffff00000001ffc73ef0f3ff8e3fff0dfc000000e3e39f7879ffff1ffffefee38c0e01cc0e7fff039bff3333ff81f8003fffffe0007ffe01fffe0fc0fc001ffff3e0000000000000001f800000000007fffffc7f8000000
  | 0, 15 => 0xe3fc0e01cc0e7332039b6b3332dff0000700000019990001b199996fffffc3e07f83fccc80e6daccccb7fc7fe1c03fc1fe66407fede6665bffc0fffffffffffff0003ffffffff80000700e60739800001b199996fc0fc001f800000003fff00ffff0780001e3fc67e3199bf8c929999a40
  | 1, 0 => 0x3ffffff80000038f8e7c000000001e1e1bc80fcc01ffffc60003fff25ffff078000000e3e39f7fffc7c7ff8787f3ffff00000000330000036330029fffff8700e607399f81ffb799996fffffc00000000f0f3fffe30000001c7181c03981ce6000006c660053f
  | 1, 1 => 0xffffff8e0e3043c30000003c3c807fff800000001fff81cdb400000000003c1ffc7fef0f38f8e3f0f0de5f81fff0003fffffe0007ffffffffffff0f81fe0fc00003fc0003fc007e067fc000073fff8001b40001f0c0ffc01ffffff0003fff00000007807e000fffc000000073007fff83c
  | 1, 2 => 0xfc0fff8001ffffffffffffffffffffffffc0e607200000000000000000003ffffffffff03f00fcfffffffffffffffffff8001fff80000000003800071fc000000e3f803fffc1e7fffffc7071820000e0e001e1e033f03ffe000000fffc000fffffff80000000e3e39f78780000078786c0
  | 1, 3 => 0xf07e01f03fcdfc67f7fccfbffe007fc000001fff800001ffffffc00003e07f83f00000000000ff18000000000000066640736d66665bf0000007ff0000000ffe003fffc1e7e007fc000001fff8001fffffff0ffe3c3e07303fccfc0e6dbccccbfe0001e0fc03e07ffff807fff807ff
  | 1, 4 => 0xfc0fff8000307fff000073ffffe0ffff800000001ffffe01f800000000fc001fff8000003fff00f0f0061c0181c00001ce6640006d66005bf03f0f07ffff0000000000000000000007fffffffe000000001fffe0f3fffc3e07f83f00000000000000000000000000000001fff807fff83c
  | 1, 5 => 0x71f1cfbcfdffe79fcfcf790e39f8ff19f8c6607e00486600803ffffffffffff000000000ffffffe0001ffffffff80000000000000000000f07ff1ff80000000000000007fff803fff00000000000000000000fc000000000fff3fffff0000001fffe1c03981c807e07f818066080
  | 1, 6 => 0x71f1cfbc3c00038c00036101f8003fff001fffffffffffffffc0000000000000003fff00ffff079fffe000000007ffffffff80007c303f0007ffe000000fc0003fffc1e00000038f8e7de1ff1ffc7e1ffbcbfffffffffffffffc000ff0000f87f81fff0003ff8000000000000000
  | 1, 7 => 0x7ff1cf800000000000000001f8003fffe7c0007fffc600000fbfffc00000000ff03ffffc0000001ff18000000007ffe0736d0000000ffff007ffe003ffffffffc0000007e0787c00007e01f80000600003000fc001fff8000003fff00ffffffffffe000000006665fffed0000000
  | 1, 8 => 0x3f03fc0c03fc6001f8003fff0000007ffe0199980f00fc3c1fffffe0000000000000001fffe1c03981cfffe0736d66665bf0000007ffffffc3ce3e38fc3c37f81f80000e60000007ffe01fffe0f00003c1f807c0ff03f00fcffffffe38e7e3fc67e3199bf8c928000000
  | 1, 9 => 0xf07e01f00000000003fc039ff1c60700e607399901cdb5ffffffc7003c7f807c03337f002433334800001e0fc63e31999f8c129998240ffffff8e0e3043c31c1c700000007fff803fff0000007ffe01fffe0f00fc001fff8000003fff00ffff001f81fff0000007ffe0007f80007c0
  | 1, 10 => 0x3ff007fffffc000fffffc0000007e07ffc000ffffff8001fe000000000000000073ef0f38f8e30000d85c7181c03981ce67e07fede67fdff0000ff8001ffc0000000000003e1fe007fff00f800000000000000003fffc3e073839cccc0e7dacccfb7e07e000e3e0000001fff807fff830
  | 1, 11 => 0xffffffffffff0003ffffffff800078ff19f8dfe07e01f9fe67dfff1fffff8cffffffff19ff0000f8607e000fffc000001fff807f8003cffffff8001fffffffffffc0003e1fe07800000001fff8001fe00000000000000000000003f0000ffff00007001c03981c80000730066665bf
  | 1, 12 => 0xfc00fffff1ff80000000000000007fff800000001fffffffffffffffc000000000000fffffffff0000000000000ffe39f0001f80007f8003c03f0ffffffffc000fffc03ffffff8000003fff000000000001fffe0f3fffc380730390000000000000001fffe00000000007e07f818000000
  | 1, 13 => 0xfff0ffffffcfbfffffff8fffffff71c60738fee7ff9f71fdf7f9f9ffc0000000000000003fffff000007ffffe1ce3fb9fffffffffffe7e7fffc00fffe01f03ffffc03f3ffffff81f8783fffffdffe7ffffffffffff8e33f9ff37f9ffcbfe6feffccf7e0001fffffffff879c7c71fffffff
  | 1, 14 => 0xffffff8000003fffffffffffffe07fff8038f8e7de1e71f1c7e1e1bcb8e33ffffffffccc80e6daffffffff801ffe3e39f7fffc7c71ffffff2e3fc0e7ffe0e4000000000000000000078ff19f8c0000000006666903fffffe0000000000000000000000000000000000199bf8c929999a40
  | 1, 15 => 0x3ff0001fe0fc00003fc0c00000071c60700e6073fffffffffffffffffff3fffff839fffffffdaffffffff801ff0000007fffffffffffffff0000ff8e0e3040000000003c3c86ffffffffffffffff81cdb5ffffffffffffffffffffcfb8fefbfcfcffff801fffc00007ffff80007fffffc
  | 2, 0 => 0xffff007fffcfbfffffffffffff7f7ffff83ffff81fffffffffffffcfc0fc3c1ffffc00003fff00ffff07807e00003fc00000007f80007f800fff0ff8000003ffffffc03ffffe071fe073fffe7ff9f7ffff7ffffffc0fc001fff80000000e600cccc07807e1e0fc03e07f81ffffe7f8073f
  | 2, 1 => 0xfffffffffffffffffffffffc039ffffffffffffffffffffffffffe0f38e33f9fff7fffffbffefffffcffffffffffffffffffe000007ffffc00000007fffffc00000000000001ffffffffffffffff97fcdfdff99effffffc1f807c0ff03f00fcff00e7fff19ff03981c8000000000000000
  | 2, 2 => 0x3f0007ffe000000e3e003c3c0187e07ffc000ffffff8001fffffff0ff003fe000000fffff00fcfffff81fffe000000007f81f807e0000000fffffff1f1cfbffffffffffffff97fffffc0e6073fffffffffffffffc0000000000000f0c7071c0f0f21bf81fffe3e3ffffffc7c7ff8787f3
  | 2, 3 => 0x3f00001cc000000fffc0333301e01f8000000001fe07ffff80000003f03ffe0000c10f0c0001c0000203fffffffffffff879c7c71f8786f2e3fc0e01cc0e7332ffff6b3332dffe007ffff8ffdffffff1fffffffffffc3fffff800fffffff00ffffff8001e000003ff80000007f8000003
  | 2, 4 => 0xfffffffffffffffcffe3ffffc3ff81f8000000001e1e7fffc60000000700fc60007c63334000250000481fffe1cfffc1cfffffffffffffdbfffff000000003c3ce3e38c0000007fffff3fe6ff3fffffffffff99effffc3fffff8000000000000000001ffffffffffffe665fffed7fffdbf
  | 2, 5 => 0x3f0007fffcfbc3ce3e38fc3c3797ff87fffff001fff800001fffff03fffc01f80000fffffffffff0007800e600fc67e30001f8c928000000fc00000000003ffffc03f00000007fc67fffe6ff3fffffcdfdffffffffffffffffffffffffffffccccb7fffffffffffffffffc7c71ffffff2
  | 2, 6 => 0xffff000000003fff00000000000001f8783ffff81fe07e01f9fe01cfc0fc001f800000003fff00ff00079ffe1ffffffe07fffffffe7ffffff03f00071f0000000fffc03c3c0187ffffffffffffe1e7fffc7ffffbfbfffffffff800fffffffffffffff9ff1fff039bfffffe0737fe6667ff
  | 2, 7 => 0xfff0000000003ffffffc000000007ffffffffffffffffffffffffff03fe33ffc7f73fffff8fefbffffffe07e000fffc000001f80007f8003cfffffffffffffffffc03f3ffffff81f8003fff001fe07ffff9fffe0f3f003fffffffffffc00000ffffffe07e000fffc000000000007fff800
  | 2, 8 => 0x3f00071f1cfbc3cffff8fc3c3797fffffffffffe0007e0001fe000f3ffffc1ffc7feffffffffffff0fffc7f81cfffc1ce6640736d66665bfffffff8000003fff000003ffffe07fffffffffffffe07ffff9ffffcffffffffffffffff03f00fc0000001ffffe0fc03e00000000000000000
  | 2, 9 => 0xfc00fffe01f03fff000003ffffe07ffffffffffffffffffe01ffffff3ffffc1f807c0fffffffff0000001fffffffc03e07fffffffffffffffe3fc000000003332ffff6800000071fe7f3fffff3ff97ffffdffffefffffc01c7c73e000000000000000007e0000000000000000000000000
  | 2, 10 => 0x1ffffffffffffffffffffff8786f2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38c1e13cc5e7332279b6b3332dfa4957a3f22f93fe07e45f9fe01cfc92548bc7c73ef0f38f8e3f0f0de5ffff009242527ffffffffaaaa814f7487fb6ded6ff7f6dbf63ffffffc9f824bfff000aabfffe91fffe0f1b6ffdbffd7fffff3ffafffff0fffffffffffffffd5512485bd5557eb
  | 0, 1 => 0xfe40ffa49a84bfff493403ffffe071c60f09e62f399913cdb599996fffffe012484a4aaa2490b70000000925528b48ae4f7016917e660053fdb6add0e0e3043c31c1c703c3c86c9f81b64906b6aabfffe90aaabf5ff903fe926a12fffd24d00fffff816fead7ffff9f7affffff5ffffefe
  | 0, 2 => 0x252542fe440d9568fc892ffc007e3607db4000ffffffb6dffeaaabf5d24aa2f226c92ff03f22fc55aa1a92780926fbc002aaedf7a47fff83c492a945a45727fc0fc8bf374029fffffffffffffffffffffffffffffc000000000000555db6f485555028d81f6d0003ffd5500005b80007c3
  | 0, 3 => 0x7fb6ded6c000000002aaabf5924a9178f8e7d4144121474141b8806fc016d95ed0002db2ff000007edb7f45f3e3df7ff9ffd7ffaf86f64108141244527300248b6330029fdb2035d24d425ebfa49a01ffffb03fffe012484a4fffffffff55550280000ff6dbdadaaaedb7a47ffffff
  | 0, 4 => 0x6c0fc936df292aa80002deaaa8147fffd17cf8f7dfffffffffebebbd9b6fe012484a4fff3ffaff5550029ffff0092425255512485b8000000492af47e45f26a979136d2a95795c9202e8307082001800a00141e4264fc125fff800000249000aaaa050db7f45f3e3df7fd1fd97ffad06f6
  | 0, 5 => 0xe38c1413445a7332279b6b31129fffffe4bfff949ffffffffffffe0f24fc001248000555ffff485555028492a45e3e39f7879c7c71f8786f2ffffffffffffffe8fecbfffeabffa4957a3f22f935404801695401cadb6fe8be7c7beaaa2490b7a0a0dc49255e8fc8be4ff81f917e7f8073f
  | 0, 6 => 0xf3dc1f13fe5e733727ff6b33fedfc9f824b6dd000aabfffe91fffe053df747e4ff97fccfc9ffdbccffbffb6d5ba1c1c6085002000a0505109b6d50b81ba0d803a03500c03b8607fffffffffffffffffffffffffffedb542e06e83600fc0dd0300ff18127e092fffc000001248005555028
  | 0, 7 => 0x249522f1f1cfbd7fefffafd7d77b6db56e86051001e18e0e381e1e4138e307e4f797bccc89e6dacceebfffc81ff4935097ffe926807ffffc0dbfafd7ffff27fd7fffff3ffff9f8090203f22000aa07e4491fe000f092548bc7c73ee0e28f0e3e0e0de5b6d5ba1c1c6087042830e070710d
  | 0, 8 => 0xffff9e5bed7f7bbab7dbff3332dfc9b024bf6f000aabfede91fffe0f124abd1f917c9ee02d22fcee00e7f6fead7ffff9f7affffff5ffffefe1872e16c33a00cc5d86490cccd000e39f0f619d0c666ec324a666690092548bc7c73ef0f38f8e3f0f0de4492a45e3e39f7affdfff5fafaef6
  | 0, 9 => 0xffffffffffffeaa89242deaaabf5c9faa4bfff048aabfffe97fffe0f2db542e06e83600fc0dd0300ff1809255e8fc8be4ff81f917e7f8073f93f0497ffe001557fffd23fffc1e3697fb7f22fffff47e45fffe01ffd202ad00007c9aa00000b40000e07ff99ff6fbdbdfffedf7ed7ffffff
  | 0, 10 => 0xc3881c13cc527312279b6333329fffffc02490949ffffffffeaaaa053fffe796fb5fdfffffffffddddb7e0000ff6dbdadaaaedb7a47fffffffffff47f65fb7ffffffffffd579fa495402400901fe07e45f8aa00051b27eda0487ffaaa0090b70000f87fffffffffffff7756fb7ff7777ff
  | 0, 11 => 0x618c1613c45e7330278b6b3302df924a9178f8e7de147161c7e141bc924abd1f917c9ff5ff6ffcff55e7e0000000000002a80d91242a80014249522e1b18dbc3ce3e38fc3c3686d254e8005182141800a28001e40406c101ffd0005553ffa48fff00796fead7ffff9f7affffff5ffffefe
  | 0, 12 => 0x924009000a000003001400003c000411703600d006606c004866008000000000000000000000000000001b6d5ba1c1c6087803810e078510d24956bf7ffcfbc3ce3e38febeb7d71c60f09e62f399913cdb599996fc71cf81b086843337619253311400d81f6d248bffd5500005b80007eb
  | 0, 13 => 0x6c0ab68001f6eaa80002d00003e1c9f024bfef000aabffde91fffe0f092548bc7c73ef0f39faebf0f0dec492a45e3e39f7af9dfd75faf86f6ffff804921293bbab7dbfd11100a0e39f0f619d0c666ec324a6666903be3e784f35fdeee89e6ffccccb7e492a45e3e39f7879c7c71f8786f2
  | 0, 14 => 0xf3fc5f7ffe5e7777ffff6bfffedfc9203fd24d424aaba49a01fffff0096d58bffd73ef5f3ffaebfff0dfc492a45e3e39f7affdfff5fafaef6e38c1e13cc5e7332279b6b3332dfc9f824bfff292aabfffe91fffe0fedfd5afffff3ea0a2490a3aaaadd5ffff009242527ffffffffaaaa814
  | 0, 15 => 0xf3fc1e5bec5e7332b7db6b3332dff1840f09662b399912cdb199996ffdf747e4ff97fcce89f6dbcceebffc73a3c27d8bee6644fb6de6665bf6c0fffb6dfffeaa80002deaaabf5a0840f09662b39801245b199116fe4fc125fff800555ffff48ffff0780000c3482501088a904801999a40
  | 1, 0 => 0x124a9178f8e7d4144121474141b8a4fcd25fffc84555ffff6dffff078492a45e3e39f7879c7c71f8786f2ffff945b657b7ba8b6cbff30029ffbee8f09f62fb99f93ffb799bb6fffffe012484a4fffffffff5555029c7183c2798bce6404d16d66445bf
  | 1, 1 => 0xdb6add0e0e3043c31814503c3c84ffffc02490949ffffffffeaaaa051b6ffdbffd7fffaf3cf8f7faf0ff6d81f6d0003ffd5500005b80007c3b6d50b81ba0d803f03740c03fc6036065b40006f75540001240001f0c06fc016d95ed0002db2ff000007f27e092fffc002aaffffa47fff83c
  | 1, 2 => 0x6c0fb68001ffffff6dbffd5557ebfffffffffffff55449216f5555fad24abfffb7fdbff03f22fcffaafffffffffffffffffffffffffffffff93d04977fe001557effd23fffc1e6db56e87071821e18e0e381e1e437f93ffe926eb6fffd24db7fffff80492a45e3e39f787986c51f8786e2
  | 1, 3 => 0x492af47e45f27fc5fcaff3fc479fff207fd24d425fffa49a01fffff0000002e02681200000000000aa1808210282488a4e6244b36c662253f93f0497ffe001557fffd23fffc1e7f207fd24d425fffa49a01fffff039e347a4f317fcce89e6dbccccbfe9255e8fc8be4ff81f917e7f8073f
  | 1, 4 => 0xfe4affa49ab4ffff493453ffffe0ffffc02490949ffffffffeaaaa0524fc125fff800555ffff48ffff078c2182c2488bce6404916d66005bfdbfafd7ffff26a809242d2aaab9580003fdb6f6b60000000015555faedb542e06e83600a00900300aa1812480924934002aaedb7a47fff814
  | 1, 5 => 0x249522f1f1cfbc7debe78fc7c7790e39f0f619d0c6646c204a6644903ffffffffffffaaa2490b7aaaafd60000ff6dbdad80000000055557eb6dbff6fff5ffeaa89242deaa83f5ffffe4bfff94955449216f55540a3fffe012484a4fffffffff55550296daa1403501a007e06e81806e880
  | 1, 6 => 0x249522f1f1cfa82882428e82837149f824bfff000aabfffe91fffe0f0000000000000555db6f485555029ffff009242527ffffffffaaaa81493f0497ffe001557fffd23fffc1e124a9178f8e7de1ff1fbc7e1ebbcbffffffffffffaaa2490b7aaaafd6d81f6d0003ffd5500005b80007c3
  | 1, 7 => 0x25b562fff5cfa82892428eaa837500da802db2a580005b65d600000fbfffe012484a4fffffffff5555029ff99000200107ffedf7ed2aaa814ffffc97fff293ffffffffffffc1e120281400006c01400000600003024fc125fff800555ffff48ffff079ffff009242527ffffffffaaaa814
  | 1, 8 => 0x1701340001540049f824bfff000aabfffe91fffe0f3ffffffffffffaaa2490b7aaaafd7ffff3cb7dafefffffffffeeeedbf249522f3f5dffc3ce3e38fc3c37dc9f824bfff000aabfffe91fffe0f124abd1f917c9ff03f22fcff00e7e38e7c3d86743199bb0c929999a40
  | 1, 9 => 0x743644d24000000002a80395f1c60f09e62f399913cdb599996fc718b87b04e8233376092433334801867c1d863431999b0c129998240db6add0e0e3043c31c1c703c3c86ffffe4bfff949ffffffffffffe0f24fc125fff800555ffff48ffff078d81f6d00035b55500005b80007c0
  | 1, 10 => 0x1bf005b657b4000b6cbfc00001fb607db4000fff55400016e0001f0c92548b04873ef0f38f8e35050da5c7183c2798bce66e4f7ed666edbf0000368000d6c0000000000003e1ffb57fff6ffb75544801695555fafcf307c4f3979cccc9e7dacccfb7f27e092fbf4002aaffffa47fff834
  | 1, 11 => 0x7fb6ded6c000000002aaabf5a4957aff2bf97fe07e45f9fe45dfdb0fedb2087ffaaa2410b70000f8727e092fffc002aaffffa47fff83cffffb6c921fffffffffffd5557ebb607c0000094955400016e00000024d8125b26800555ff6f48ffff02907003c2798aca2244f32466665bf
  | 1, 12 => 0xffffffffffffeaa89242deaaabf5ffffc02490949ffffffffeaaaa050000000000000555db6f4855550284b6ac5ffeb9f7ad1fd975ffd06fe93f07ffffed6d557fffd23ffffff8000249b6f00000000000155540a3fffe796fb5fdaaa2490b78888b576daa00024012007e06e81802a800
  | 1, 13 => 0xfff5ffffffcfbfffffffafffffff73ce9f79feefff9f73fdf7f9f9ffc0000000000000000922480000029ffff7df7fbffffffffffffefefffff6afffedff6fffffdbff3fffffffffffffffffffffffffffffffffffaebbf9ff37f9ffcbfe6feffccf7e492affefffbff879c7c71fd7d7fb
  | 1, 14 => 0xffffffedbbadbfffffffffffffea7fffd17cf8f7df5e79f1efe1e1bcb8e31fedf7b7bccc89e6daeeeeffffdabffebf79f7fffd7ef1ffffff2f3fc5f7ffe5e622092424aaaaad5800030d2094040000000004444903ffffffb6eeb6aaa2490b7aaaaf80000000000000088a904800888800
  | 1, 15 => 0x9500012009000002400c00000071c60f09e62f3bbbb7dfb5bbbb6fffff3fffffb7bfffffffdaffffffffc81ff4935097ffedb7a47ffffd400005d060e104000000000282884ffffffffffffffffffffffffffffffffffffffffffefbdfefffefeffffec1fffdbd097ffffb7a47fffffc
  | 2, 0 => 0xffffebffffefbfffffffffffff7f7ffffebffffdbfffffffffffffcff6febf5ffffc9ff5fffffcffffe7f25a012037400002e06e80007f800fff0ffedba84bffffffd23ffffea7bfebfffffefffbffffff7ffffffe4fc125fff800444adf648eeee079b7f5e8fecbe4ffafffffe7faaf3f
  | 2, 1 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffbfff7fffffbffefffffcfffffffffffffffffffb6edbfffffeb0000001244524000000000000015fffffffffffffffd7fedffffddfffffffd1fd97edffa3fb2ffff00e7fff99ff6fbdbdd5500404955557eb
  | 2, 2 => 0x93f0497ffe001414f3e103ebe81c7f27ffd24dffffffa49b6ffffff0ffdabffb26e92fffff6ffcfffffa9ffff009242527fd1fd97faa80014fffffffdfbefbffffffffffffffb7fffffffffffffffffffffffffffc000000000000050c307080505008d93f6de3e3fffd79c7c7bf8787f3
  | 2, 3 => 0x93f0085bec001557fffd2377741e6dfd402490901febfffff8aaaa051202a500000c10a00000140000203fffffffffffffd79e7c7bfd7d7fbf3fc1e5bec5e7777ffff6b7776dffffffffffffffffffffffffffffffffc3fffffa12fffffff48ffffff8001e000002f680000005b8000003
  | 2, 4 => 0xfffffffffffffffcffebffffebffdbfa802490849ebfffffd6aaaa050300e820006862220000250000481ffffbefffefefffffffffffffdbfffff804921293ebcf3e3dd4140087fffff3ff6ffbfffffffffffbbeffffc3fffffa12aaa249000aaaafd1ffffffffffffffffffffffffffff
  | 2, 5 => 0xb7f56bffffcfbc3cf3e38febeb7d7ff87fffff425fffedba01fffffa3ffff01fd94a4fffffffffff550780066009042420001208128000000ff6a804801203ffffdbff155540a7ff77fffefff7fffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffff7efbffffffb
  | 2, 6 => 0xffff804921293fffdb76dd5554006dfd7ebffff93fe07f65f9ff55cfe4fc101fd9000555ffff48ff55079fff5ffffffedffffffffe7ffffff93f00079f0001557fffd23d7d41a7fffffffffffffffffffffffffffffffffffffeb6fffffffffffffff9df1f7d279bfff7744f37fe6667ff
  | 2, 7 => 0xfff0804920003ffffffd2155540a7ffffffffffffffffffffffffffffff77ffdfff7fffffbfffbfffffff27e092fffc002a81fd9247fd503cffffffffffffffffffffffffffffedfd64bfff901febfffff9fffe0f3f903fedb7b5bfffd24d00fffffd727e092fffc002aafb6e807fff828
  | 2, 8 => 0xb7f522f9f1cfbd7fffffafd7d77b7ffffffffffffff47f65ffff55fffffffdbffd7ffffffffffffff5fffe7f8befffcbce6656fb6d77775bfffffffedbbadbfffdb76dfffffe07ffffffffffffffffffffffffffffffffffffffffffa3fb2ffffaafffffffe8fecbf6d5512485bd50072b
  | 2, 9 => 0xff6afffedff6ffffd936d3fffff5fffffffffffffffffffffffffffffffffd1fd97edfffffffffff55e7ffffffffffffffffffffffffffffff3fc004920083777ffff6955540a7dff7fbfffff3ffbfffffdffffefffffe8be7c7beaaa2490b7a0a0dc527e0009240000001248000000000
  | 2, 10 => 0x1ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 337 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 337 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 337 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 337 then wireAt i else 0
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
  | 6 => 9
  | 7 => 456
  | 8 => 492
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfd6120c4d92db466d15c95a3c4eb3adda0beb7f07e0dd384276d3fc91c7b67a50f70282d
  | 7, 0 => 0x2ae907422a9d14172a06d64b29689b0729018c1128a985ec28727a4428124cda278a8ea827658a0526cf67d326bde4b626668a432650a4c825b09a14252993fe22ee679722c1d5fb2277646120daacc3204a2fe5202c095d1e61d3371e4bb9171cf51ab41cbc460c1caf01861cadccc41ba3207c1aa030a6193520121931313f19011df918905bcb175808f0173e0bcc16f60d7916d9da461557faf4153e33c312f79db51297dbf812373fbc12244500120d0f3e1105c6a5101631ce0ffd77280f3ad1d20d69f8b30d3721ed0c51f0e90a6e173a0a15f3e709380fd40937917808c240fe077c0398076ca8b5072f7f9a04597f0c02dd72760285c8da01c0a2e7
  | 7, 1 => 0x56b5173b566cd1dc56650c995627727b55e5f96d549072755205269551b27c0b51413f6d50216f3b4fbbe0534f794c924e04f6154bb054c54ad8304c4a1cc89e4982a83a494dc8ea48eba98648d1af4748a074f0487a7262485aadf0468b8dc145d30e8d45553f884424224d43c02be14345d1d141d1236f4128b8584062af313e06d4c33da1925e3d6d90453c1464d73a98b8af393e2975390fc9263791136936e9b4de347febe233fed9d1331534613293c93d32607e9c325fc72430ea050630e893b330cc821c30be63352f3605002f2ce4cc2e5e87332e51cea52e44bd4a2e17c79a2d9f33e42d9ef2452d3c4e342c76e7bc2be875e42b6264c42b46e281
  | 7, 2 => 0x7d0061bb7bc4c7417b6994847b4e07a07a4dbe1a79478440760eb67b7567283f74ae44da7318b35072c5d43972311bb1722f1a60719afeef70e818fb705096566f4173fa6f32ed236ed685a06e295eb96def1a866dc9ac696d33b51a6cc2c48c6c3955c36bdbbe3f6bc734426b7f01cc6af397156ab70fe66a77f3216a739801691b674b679e9220679d2e7c6770f1946754fd5867506bad65a3f96a64e7d4c563e0daa362ccf2c46107235260b4ef9f5fc444005ef28c9d5ee901c75e7a70745e12bb1c5d81b6995d2738d75c9213c65c8581a55c6f06355c09abb45be9bf4c5bd7019d5bc1c96e5b5bdba759a76ea15801c42a57896fd0577cac4657070c4f
  | 7, 3 => 0x9abd2e659a9a9c9d9a552cae98df513a98d5e95c97acbdb197457b0a96dbb8389598196692f18f69928f37499113a2ba907799548ff1716e8ff0f3128f58542e8f4736618f1c361b8f0d1f5a8ec5d16a8e51afca8da15e9c8d87d9978d44168d8c53eb798c11c3b18abe55c88a6c67b389a815928958e8bf8919c84388b7e00c87ef607b87e64047868e905285ab29b385325e8685070f14848f9194846045eb8422344c83bdb7d783b3d109837e504a83134f628303c5de82bdd06b82af60f182649a20816145a28159c9f0811dfcd68114bdd580b0623380761e00800163fe7fefb15a7f9880df7f7740317f34ac6f7f16c98d7ed72b9e7e36f1407e09bf00
  | 7, 4 => 0xbcb9d0f1bb8b5491ba7e2584ba389469b966b376b9012b50b7ae08a2b7abe818b7a1f54db7599c14b6b87180b5f12616b398956eb2de4f3db2a1d77eb1d6f7a8b17be717b12b8a76b03607c1afc067caaf18598aaec2a81dae42d19aae322b3fadc0bf04ac9d4b7eac5bd2c7ac52b293ac49ce91aafa63baaa1f6845aa0b4670a7df69cca7d3d57ba7a52599a5efcd55a5b70c88a5b68e2ca5b5c75aa53e5d47a4cde5cda4c3c76aa4a9a228a249654ba1cd7beea14e09a6a144e972a13bc272a11191f4a0aa0458a00a0aa49f73db939ee8402f9e9ddfd89e57715f9dede79d9d75008d9d693aad9d54cd779cf576d99c797e4c9c542b6c9c16ef6f9c115c8e
  | 7, 5 => 0xdeea97d0dedfcd84de83f0e0de096a95dda7b50cdc9f5b07dc8733d7dc3ecb7bdbef145fdbb49797db8828b0db640746db38df51db126aabdb125583daf1cd85dac79d07da600f6bda208f12d9ec8cf9d969bdaed8c02ba6d8b3a6c1d69e9c4fd633f60ad4e71ac7d4a27a0dd4740a49d3d6b20ed1d9204fd154c6f5d10a9143d02833bacfb91ec9ce8cb071ce860bb7ce21b05ace143b7dcd88a925cd679067ccf611f9c9d6be69c994b0ecc952a32ec91f10f5c8677298c639282cc61e73d1c5734682c506b13dc47e605ac45af3f8c41ba014c3d239f0c1e6d52bc16ce0f6c11c134cc07bc497c047c27ec03691f8bfee87bcbf6134c6bea24833be247fa5
  | 7, 6 => 0xfddb0856fd5d2f32fd3b8b21fcef2995fc5978d2fbb3eaeffba17b77fb7b65c8fb762a92fb48ea22faa06856fa98be21fa0eb0fff9ff19d6f9a492cff905cab7f6a6a6fdf6819ca5f55246cef4c76597f4a87c20f494a606f4182a96f3e928d1f31cbe89f2c866d9f28e22a6f264f621f256d183f1cc1a80f16413b5f10f8f43f0efa983f0eb88a8f0af8180f06e3af4eefdf988ee5c41c7ee4424d3eddb5429ec3446d8eb7388ebeb5b6847eb31f22aeab87239ea86bbdde8881260e825346ae776ca17e5d3c32de4cb9d88e4cb1f2ce4b06ecde43165f4e42b15fce3d9d697e3ae8bf7e24d3f82e1ed1569e123dac1e11b01c6e0d56411e02ea024e01c9ac7
  | 7, 7 => 0xfff848eaffef333fffd52eb8ff8e117afeda9194fed01455fe9888c1fe29c857
  | 8, 0 => 0x1b5837d81b23c1681aea0a4d1a3c9bce19cec2211795e897168f19c1165c071915d593211526407d13ed5e2f13d5d67113753dcd13741cbf12afea6012859ef0120d0f3e1203cd3d11f56dd8113370610fc3b1df0f3fa5900f3ad1d20f0eb80d0e0815b50dcb36fc0d82bce40c773f860c0d30c80bfe0a830b0609310a944c7d0a7c280e0a79ceff0a39349c09d68ccf09cffd8209b19a3508f35af2089092cb084ce4640833f081082f42f207db97c807c4f17b074f518406d3b6a9069910f8068a022605dedabf053879fc04f8aa7204d9263804c063540449746d03b7b65302c61e3b01dbcf08012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3c5a08e63ab903833a93fdb63a5d6d8d39def1f9394fb8b438e13390386f3fd6375cae6736b8da2f367490733665029135758c3a353ad8eb351a71ab34fa3e95343d60ba3380ffa732f7a626326090e2321af59831e4c1ee31cd2cc230f8a7682efa42272eaf12402e8161812e4d59812e1d54c32dc2dfc42dbc729b2d85324f2c54b4db2b6edaf12a92cbe42a709c152a134ad929c14690299e18fb298a64c9294fefd22946da2728c93b4a281f543527b71d7425b09a14254a64ef24ebbc022406283b23d66c0123ba19b023771c992337f35b22a83ace227957f720fe59dd209f67771f3737ef1dedaf2f1cca14431cb620801c4f9d401bfa5e071baa89ce
  | 8, 2 => 0x5c4f4d0e5b642e40586cdc5d582c6ced57897d1857071c3856f6dacc56cab36255ca6f1f55b0691a547a381d53f2a6e153a138d5536d36bc5288adbf51e8ca485169f3c24fb656414f47666b4ea4dd984d8b8bdc4d654bd94d1f0d0a4c976bcf4b8bd0864979bcf248812873487a726248729a8748262bfc47b97a1f47aeab82475dbbe84732c7a14719203d4674aa7a46710d20455186bb44fac76444bce07c44a1f91243ef3faf4328eb0143007ac442a96605426ce24241bedf3841a5e61041579f7d4127055140fbaa51404f1c0b404bf1993ff68f7c3f3c68383f2081f13ef803273e95daab3dd5d1c13d64d1663d5b38783d4653de3cecc7523c5a8742
  | 8, 3 => 0x7b0689127a7d51517a73dcc579eed83c789c2ad677cb535676f5200b769239d87610422375835276757c98e975799391744b2fc673f5bfea73c806ee72973ea3723112c2722f1a60716e180b712eded370c409cc709f29e0709007b3706ee5426ff842d26fe334a96fdeeb236ecbe70b6db13d6a6c7230226be59fe46bdfc9916bd100ab6b6945db6aa6156169a020e96992b6f7696c7d4d68cac957687be4eb686b79bd67fd978d670c27f96673a3f3661c891c658d4dec653f8376650d018564ea79b1640b0b2163e0daa3632cf89862e4a824623d59bb615fcb71611f4c95606bdc575faa0f485f0aed525f0070025efc72495e7a70745e46c38d5d931383
  | 8, 4 => 0x9ed6f20d9ea809f79e2ebeaa9d99e6009d5b548d9c702a6a9c2db8489a2e810c99e605dd9980045f99601a5b988a940b96d0746a95a5e4029422854893ed392e92e0a5cc92b76c1d92271bc39222e77090bdf7528fd5b8278e6174548e51afca8dbb17a38d4cfa1f8c564a1f8bfe1f158bf9ac1f8bd5dd3d8a80765f896c6154890870db87d44ae6878bfb77873e4523873abcfc86ca8c4985e9baae85096e7584c7ef06848e7339847d64f584515c6282bdd06b8162dfe380f86743805cdfa1800163fe7fe33ba27fd0a08c7f3218677eb1fcf27df89e587ddf8e827d7af2fe7cd1c3137c5139427c35fc257be7163e7be224367ba151157b9511f57b34b1e6
  | 8, 5 => 0xc1c7c6d9c1a17268c11ea7c2c0aa5105bffa6377bf932072bf604b5fbf203be4bf043721beaa9bedbe46a967be447e4cbe137c31bc61b383bc493651bbe65413bb3c7291baf6b536b8d96746b8a6039ab873dd03b6b9fdb8b6074455b5f3d32ab54ee1f2b4bc9425b398956eb2f317fab2b08fa7b288bb04b1c03c6dafb0ccd5af18598aae42d19aad5b52d7ad2b887facd12ef0ac905a35ac03c689aba72f48ab24231eaa8f5ebaaa179779a9dcb0daa9167427a87d0737a854886da8249728a7d6ccb2a7b45779a787170ba6c36e48a641cd3da595d4a4a4219285a31aba40a2856c09a1f93924a11191f4a0996627a02f27be9f9d36f59f665d639f1e214a
  | 8, 6 => 0xe2699555e1daa23be18cd7c5e11b01c6e079795be052c65fdf7e4a35df752a01df632782dec9a6b6ddcd7784dd4e61d9dcae7700dbe4cf51db22e5a3dac79d07da3e4308d8bf007fd85ec19bd7a55292d7202886d70629ebd6d9413cd5a17579d5785759d56e1b5dd5615f69d544fd3ed4555e61d3770f2dd3360f72d2ef6187d292fa8ed170931fd0a04b2ccfa4eee7cf2bfc21cd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb56f0a8cb4cccc0caea6e3dcacc134fca247a61c88e04d1c87dfbd2c7b2b977c749d4ecc6961c3bc665ab70c5d12534c56e85b2c4fea445c401c7bcc3fbbc62c3c94e1ec2f82f95c28895cfc2838668c25b793ec1c961a3
  | 8, 7 => 0xff1600c5fe27bbcafdcbb131fdae81a5fbb7c077fbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3fa15893bf98822def9305a69f8213c27f7965a78f6b1a46cf65a6128f50052a3f4ea3e47f4d53b27f3f7ad9df3b5d1abf3481209f2d2750bf2becd6af2721ab8f110d2ecf0cb414af0ca0198efced22eef56e089ed4cb68ced407379ea52f08fe9c11186e9b0e5b2e7919837e7484ecae6c5ad87e682d354e5b9d19ce4f1973be4491768e2b31bb3
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6cd087d4bc2f82f95b2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x242060001840c00400818000a1000000420000104400000a080000000050008020400018408000108180054100000142060000001000640810008c10300024204000384080000001800161020000000000038400000b0800010c103000242000032040000030800000a102000000040003840f028210000000001
  | 1 => 0x1aa2060045040c000608180144103c41aa4060005840c0064081c60d52030000420400410400008208180054103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x41040000
  | 7, 0 => 0x4ca4914033c02cd38034034c2c02802481c71850040030c2
  | 7, 1 => 0x35c30020e0002cb2db3400d259a39960b5d2316552500140
  | 7, 2 => 0xc77d60d81972ca4826438183c37de6dc2c0480003747240
  | 7, 3 => 0x3597407cd3430d800334d80b16124950334001f2430123c9
  | 7, 4 => 0x58000300d0a32cb4982d288d8802da0185880cc70d4806d2
  | 7, 5 => 0x3599840c40000131922c04807003951c00c094000d8e40c3
  | 7, 6 => 0x4c572328908b2c01004000db9881142de3cb0221430cb017
  | 7, 7 => 0x48798064b0030c000c9dc70d60031234a3cd2db00b2d7480
  | 7, 8 => 0x7431cd24900d00b5e25206632e20e82d700468b6940096c4
  | 7, 9 => 0x4c34808c010b00a0c770c8c01402db0d85427c75c05e9
  | 7, 10 => 0x59200d58400c2ca64048954f2c051c1624800db78b4972da
  | 7, 11 => 0x7c001830200b39800b0cb8972e22664de6225a51d704d112
  | 7, 12 => 0x2d67000000002d22d70ca1c076614500014ca4b50a0da3cc
  | 7, 13 => 0x8c348b7c00c02cb3d440048038071970f1804a03e60005cd
  | 7, 14 => 0x1d1cd0d2019
  | 8, 0 => 0x34d8d22d22c30c30c02cb34a7002c30c00c060d00f2cb155
  | 8, 1 => 0x2d934308d2c368d2cc78d3400c32c32ca0030090cf343
  | 8, 2 => 0x98d34734a34b00d34b0c31cb1430c00c035710b00b00954b
  | 8, 3 => 0x2d814075f8cb2e32cc2cb2cb0e62c254d2cd0c078b2032c3
  | 8, 4 => 0x35830c000b7970c02cd34334300a0c03432c02d90030cb
  | 8, 5 => 0x2c52cb94300d2dd7192cd58d01510034d10d14b0831e60cd
  | 8, 6 => 0x7532cd01c34b00070b09b2cc6432db31e48a2d52c72cd98b
  | 8, 7 => 0x2c334d30b3c308b0160c34d778b8cd2c33571c02c048d340
  | 8, 8 => 0x3440c34cb0c08002cb0c33982c31c90cb2c32630cd98d2ce
  | 8, 9 => 0x32cc4cd0c33cb7402c30030c400b6df2cd0cb2cd36635d
  | 8, 10 => 0x2c32cb00071f5cd0ce34c25b2ce00000058b3562e0003003
  | 8, 11 => 0x7ca0c30030cb00b1402c20050130cd0205c034b0cb0c32d2
  | 8, 12 => 0x2cd0197032c00cb35b4cb34fa8334b3c00c328b00d0cb349
  | 8, 13 => 0x39b2c300734b7cd0c358b10b14d0d900b2c300f8998032cb
  | 8, 14 => 0x60d51c34334b2cb0db0cb2cd0c07ce0cb00d5a32c3709807
  | 8, 15 => 0x2b0c434324b0c30c3
  | 9, 0 => 0xc334d0cd2c32cb2cb0c334b2cd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_109 roots_109 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7 : ∀ i, 0 ≤ i → i < 528 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 540 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 540 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340266728945426140514783612075195236352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109435__k11_aux

theorem PEqualNP.Outside.V_meta_109435__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266728945426140514783612075195236352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266728945426140514783612075195236352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109435__k11_aux.upper, PEqualNP.Outside.V_meta_109435__k11_aux.lower⟩
