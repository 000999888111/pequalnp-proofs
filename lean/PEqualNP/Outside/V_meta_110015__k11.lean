import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110015__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffa0ffa0ffa0ffa0f0000000f0000000ffa0ffa0ffa0ffa0f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0ff00ffc0ff00f0000000f0000000ffc0ff00ffc0ff00f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000fcfc000000000000ffffffffc0c00000fcfc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffa0a0a0a0f0f0000000000000ffffffffa0a0a0a0f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffe0ffa0ffe0ffa0f0000000f0000000ffe0ffa0ffe0ffa0f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e0a0a0fcfc000000000000ffffffffe0e0a0a0fcfc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa0ffa0f0f00000f0000000ffffffffffa0ffa0f0f00000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0ff00fcfc0000f0000000ffffffffffc0ff00fcfc0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0ffa0fcfc0000f0000000ffffffffffe0ffa0fcfc0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_93
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (20, 28), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 20, 21, 21, 24, 24, 25, 25, 64, 65, 65, 68, 68, 80, 81, 81, 84, 84]
def r2sG : List Nat := [69, 72, 73, 28, 76, 29, 77, 28, 29, 85, 28, 88, 29, 89, 72, 69, 73, 69, 76, 88, 85, 89, 85, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [89116633275464, 27579348502556, 89116697708613]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83f80003c7ec603f931b365ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fa8ad7dfed697f973b365ffea57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (22, 30), (22, 86), (24, 28), (24, 88), (26, 30), (26, 90), (64, 72), (66, 74), (68, 76), (70, 78), (70, 86), (80, 88), (82, 86), (82, 90), (84, 86), (84, 92)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 20, 22, 22, 24, 24, 26, 26, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [72, 74, 28, 76, 30, 78, 28, 30, 86, 28, 88, 30, 90, 72, 74, 76, 78, 86, 88, 86, 90, 86, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [77026318228552, 24250565412892]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcf3f1346
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa8000000000002aaa8000505050500000000050505050aa00aa0000000000aa00aa0141400000000000014140000222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe06381fc003c7f800700dacd97fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0fea6b8bfcabfdffa82f51dacd97ff52b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(18, 50), (20, 52), (22, 54), (22, 86), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 50), (48, 52), (48, 112), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [18, 20, 22, 22, 32, 34, 34, 36, 36, 38, 38, 48, 48, 48, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [50, 52, 54, 86, 96, 50, 98, 52, 100, 54, 102, 50, 52, 112, 96, 98, 100, 86, 102, 112, 86, 114, 86, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77129397449312, 52872462349362, 92454274621526, 90324342300722, 37735957410912]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xca589084
  | 5, 0 => 0xd7cad21ba2c26e8c8bc3d1d67dc3edd60acab954083fb1d3
  | 6, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022000055000000550000005500000055aa00aa0000000000aa00aa0000000140000001400000014000000140000220000002200000022000000220000550055005500550000000000000000
  | 0, 1 => 0x44004400440044004400440044004400000002a802a80000000002a802a800000000000000055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x376a05376505765905372505837655365405
  | 6, 0, 0 => 0x376505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8380fc7078e36866d07c7f0003ff0c0000e30000dffc000
  | 0, 1 => 0xc97992ffc00f003fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3aafd7178e768e6d05c550adfff7d2128e720a2dffe558
  | 0, 1 => 0x897192520008001aa7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 7 := S_118.noCircuit

def isoMv_117 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

namespace S_95
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (64, 72), (65, 69), (65, 73), (66, 74), (67, 71), (67, 75), (68, 69), (68, 76), (70, 71), (70, 78), (70, 86), (80, 88), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 85), (84, 86), (84, 92)]
def r1sG : List Nat := [5, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70, 70, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [69, 71, 72, 73, 74, 75, 28, 76, 29, 77, 30, 78, 31, 79, 28, 29, 85, 30, 86, 31, 87, 28, 88, 29, 89, 30, 90, 31, 91, 72, 69, 73, 74, 71, 75, 69, 76, 71, 78, 86, 88, 85, 89, 86, 90, 87, 91, 85, 86, 92]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [91375819627592, 25354372007964, 77064854379606, 92476337899548, 77026331280712, 89116666961480, 91324344453189]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xacf78d2
  | 6, 0 => 0xf614cee4b6d73b30a70abb4d83d52acc755dd77050f5b8612045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000cccccccc00000000cccccccc0f0f0f0f000000000f0f0f0fffcc000000000000ffcc0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffaaffaa00000000ffaaffaa0000ffff000000000000ffffffccffcc00000000ffccffcc0000000000000000ffffffff00ff00ff0000000000ff00fff0f0000000000000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7d326063261c067b32106a732616726190632861067361506
  | 7, 0, 0 => 0x7326106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fff000078e71e1e3c321fc1fff8000f078001ffe0000000007f80fff380f8001fffc31981b6666ccafffffe0000000
  | 0, 1 => 0x1981b7fe6fffc00ffe0003fff1e39c7ff8fff800001ffffffffffff807f000f8000001fc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe007fff550178e71e1e3c3215416d50000f37d801ffed54095556ffabfff3aafa4abfffc3398bb6666ccaffffff5552abf
  | 0, 1 => 0xbddffffeffffc007fe0002abfdf7defffbfff800000aaad5406aaa90054000faa800abfd540
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2023698
  | 6, 0 => 0xfe90c564f9cd726adc0183aa981c673a8babdc23818b23da321c2a842e5a382208bdcc87
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x25669
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (18, 50), (19, 51), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (64, 96), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (68, 100), (70, 71), (70, 86), (70, 102), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [5, 7, 18, 19, 20, 21, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 48, 48, 48, 49, 49, 49, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70, 70, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [69, 71, 50, 51, 52, 53, 85, 54, 86, 55, 87, 96, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 50, 52, 112, 51, 53, 113, 96, 69, 97, 98, 71, 99, 69, 100, 71, 86, 102, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [92458586366038, 53976251052596, 42980917796914, 73835608301637, 73835174244960, 53976268944434, 92527660523572, 77065255805014, 54233966993458, 77129411937632]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 3
  | 6 => 55
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xab33e63b650896a944732698
  | 6, 0 => 0xfe32368efcb86c3deddc9ef6eb787581e7adb4d4e69571d9e46cd0d5e422cd46dc9ca83ada2b37cdd895eedad2e2d68ad255aca2d20785f6d1b30fc8d01adeb4c2d74281c1245bdec120e3dfc077cac1b91d70d1a7844403a76764ac9ea0b56b9d85a9549b19da83886f96a685c3903d7fd99f4e7af90c4c77eb383f7527128e738e1ee76bfe2a8469c48d6568f3b81d66c8fe75664b454762ffda155c9173975abe33c85391843a507a9e874f126b384e7510c549d7b28a45318ca43b0fcc94267ce3671835c6cb135bf4211001225c0f722d4a04fc2eb801739f52
  | 7, 0 => 0xfee325e5fe93ff06eda32f29dcd4d7f1d3ddc970c5580fd0ae8b2317ab989b5c92f883ab87baa2dc7fb503087751cc367364ddb36ad3d4086981f9dd6502e0db64980b2963548af55fbc4a4a5b22024755bc3de24c026c32292c55cc200bb9b715eddc020e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff000000000000f000f000f000f000f0000000f00000cc000000cc000000cc000000cc0000ff00ff0000000000ff00ff00000000fc000000cc000000fc000000cc0000f000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff000000ff00000000000000000000f000f000f000f000f000f000000000ff00ff00aa00aa00ff00ff00aa00aa0f000f000f000f000f000f000f000ffc00fc00cc00cc00fc00fc00cc00ccff000000ff000000ff000000ff0000ff00ff00f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 2 => 0xf0000000f0000000f0000000f00000af00af00af00af00af00af00af00af3300330033003300330033003300330000ff000000ff000000ff000000ffff00ff00ff00ff00f000f000f000f0f000f000f000f00000000000000000ff00ff00aa00aa0000000000000000ff00ff00ff00ff00ff000000ff0000
  | 0, 3 => 0xf000f000a000a000f000f000a000a0330000003300000033000000330000ff00000000000000ff000000000000cc00ff00cc00ff00cc00ff00cc00ffaa00aa00aa00aa00ff00ff00ff00ff0000000000000000ff00ff00ff00ff00000000ff00ff0000000000ff00ffff00ff00aa00aa00aa00aa00aa00aa
  | 0, 4 => 0xf000f00000000000f000f000000000ff00ff00f000f00000000000000000ff00ff00cc00cc00cc00cc00cc00ccff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00ff00ff00000000ff00ff000000000000000000000000ff00aa00aa00aa00ff00aa00aa00aafc000000fc000000fc000000fc0000
  | 0, 5 => 0xff000000f0000000ff000000f00000ff000000cc000000ff000000cc0000fa00fa00aa00aa00fa00fa00aa00aaff00ff00ff000000ff000000ff0000ff00ff00ff000000ff00ff00ff0000000000005500550000000000550055ff000000ff000000ff000000000000ff00ff00f000f000ff00ff00f000f0
  | 0, 6 => 0xfc00fc00fc00fc00fc00fc00fc00fcff00cc00ff00cc00ff00cc00ff00ccff00ff00ff00ff00cc00cc00cc00ccff00ff00cc00cc00ff00ff00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x7085040510614101440c20405
  | 6, 0, 0 => 0xd10a095018068a0880596004085054018010a0886006004097141018010a088580600408155401801100850406004293201498d10a0880127004282200458011008804f600428e2010180344288300600428b081018010a2480406
  | 6, 0, 1 => 0x428294101801245c804060232822018980121282200600a20131901801200880406004286201018010a09f200600d102214018010a081780601a10a201318011d08504060042827010180102701500600d10a08501806c42822006
  | 6, 0, 2 => 0x428154c01802821416406004b82201018010ab42200600a081559018012c088040602b7422010180684088054601b6842822180684282141600a1c2201018010a088a806004a42201018068428205560282a7201018010a0880666
  | 6, 0, 3 => 0x34a0886406004201314018010a1413006002201519018012f088040600428858c018068d10a0886
  | 7, 0, 0 => 0xd10a08801a310a088040713228220101c4282201500710a09720101c01022015006ac428220101c4282c48040711028220101c010a085040600428205501a810a088040710a08804c01c4282201012710a08804089f010a0880407
  | 7, 0, 1 => 0x10a201300610a0880403dc0282201640610acc220101c0684282201612428220101da10a088040710a0a720101c4282201640710a4c220101c429d0880407
  | 8, 0, 0 => 0x10a0880406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e000000e03e0000007f01e0000000078c000007ffff8001e0000000078ce03e001fe07f31981b7199966bfffff80000000
  | 0, 1 => 0xffc0000000000e03e001fe00001981b7ffffe6b1fc1ffe01f80c1e39c01ffe78effc007e0007fce03e001fe07f31e39c01e1e78e
  | 0, 2 => 0xe0000000007f01fc1fff99fe6fe1c63fe1e1871003ff81fff803fffff81fe07f3e03e0000000001981b00000000ffffffe0007fc
  | 0, 3 => 0x1fe0663e1c007e000070000007e0000001e3ff81ffff8f1981b7fffffff000007ffffffffffff800007ff1981b7199966b
  | 0, 4 => 0x1fe0000e03e0000000001e39c01e1e78efffe07ffe07ffffffffffff80000000000000001981b7f99966bfe000000007fc
  | 0, 5 => 0xe00007e0007f01e0007e00078c1981b71ff966bffc007e0007fcffc007ffffffce67e480000194ffc007e000000e03e07ffffff3
  | 0, 6 => 0xfe3fc01ffe7fffff9c7fe1e7fefffff81e1e78e1e39c7fffff8e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x95656fffffabceabe925fe07f35e10012a0a78c95656fffffabcde10036aaa7bceabe925fe07f3398bb7199966bfffffc9555d43
  | 0, 1 => 0xffd0048000540eabe925fe07f3bdefffffffeff15416da01f80cde3dc37ffe7beffd007eaaa7fcfffffedff5ff35e39c13e1e78e
  | 0, 2 => 0xea90024aa07f03dcbffb99fe6fa1c63ec1e1871002ff81555803fffffedff5ff3eabe901540543bdeffc9555c43fffffffffffff
  | 0, 3 => 0xa8ae925fe06f3a1c006c0a0070954007eaaa2bc5e3ff93f5ff8f398bb77bbb6ff0000036aaa2bc6a9a900000543bdefff9ddde6b
  | 0, 4 => 0x8024025fe02b0fffffc9555d43df7dedbf5ff8efffe97ffea7fffffffffffffff95656c9555800bdcbb7fbbb6fffe90036aaa7fc
  | 0, 5 => 0xffd007eaaa7fcdf5007eaaa7bcb9afb75ff96fbfff56fffffffcfff56fffffffc4210000000100ffd007eaaa7fcfffffffffffff
  | 0, 6 => 0xfebfd37ffe7fffff9c7febe7fefffffdbf5ffcfdf7deffffffbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 41
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd9f3b0a
  | 6, 0 => 0xfa3cc45cf20161d9ec4a942ee7ff289fe1d11418df952a18de988989d52f0985d0b95cd1cd5892cdc9410d48c6ff8b21b726baddb4b96cceb3932d14b149e093a3d89463a3797612a265307497b443109283a9868f4cbc8c89b4105979e044d46f50da2968a04e1866c2c4d15fce0b3554e35e654edae85f47f3807d444d6ecd3571a1862bb7cfd62a69763b238fb0ad1b88201e1a6e52120e0204c60b9284cb01d8b31b
  | 7, 0 => 0xfdf919b2f8ad5c21f8739231e37a9bc3e1bfe3c0da8dfe87b99b7f08b81bd132b16773e69c3a8c3985e85c638381e5777ec2570e79675eb66fad8d066c19aef866c2c4d1467828751c990bba14543f84
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18400000e10000048400008410000000000000a100000000040080100000084021080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x83139783855357938533734215654321
  | 6, 1 => 0x535554932
  | 7, 0 => 0x55555355553353355555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 20, 28)] (by decide +kernel) (by decide +kernel) low_117

namespace S_126
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (22, 86), (24, 28), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 52), (48, 112), (56, 58), (56, 60), (56, 120), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 32, 34, 34, 36, 36, 38, 38, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 56, 56, 56, 64, 64, 66, 66, 68, 68, 70, 70, 70, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [72, 74, 28, 76, 30, 78, 50, 28, 52, 30, 54, 86, 28, 88, 30, 58, 90, 96, 50, 98, 52, 100, 54, 102, 104, 58, 106, 60, 108, 62, 110, 50, 52, 112, 58, 60, 120, 72, 96, 74, 98, 76, 100, 78, 86, 102, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77077857836104, 92712106859606, 61668555382834, 28683172988956, 24388004366364, 77163821942880, 77061076830294]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 14
  | 6 => 57
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd2c3f9dc694a9dcc675e249bb76070997af37297da91a7d74da5fb6639baa70585027a3573827a24e5e7f4744cb320d2ebd532518be7e1d
  | 6, 0 => 0xfdfd1678fba11f5bfb8257c8f8bc6304f0caa90ff0827c88e6641d04e630d416e0379701da632fedcf097fc5ccbbaca8cbfa0de6bd6a906fb4ef6a46adb1ba19abe7c392a7c69533a419e321a0e7e8529b2adbaa995690ca96551587941b813090e8d0e18d5c9d22891ba5f08870eb7678a8109f7829dace72d8795166e4770a6554d610638ee1825e9aa09259c88df7572f81a65204903b4704b4fb427ffe9d39e4b901365b98903238b51c31349e7b2eee3eef2cc3c1982b5bbd5029bc494728dd5a3c233de51b21c3e65820b6c2f51e7f40b41c041e2e0b71c0cb0b71a2b90794ed70
  | 7, 0 => 0xffa47019ef1d8f74dd5a9d66d37497c9ce630649ce5d6c26c9dcc0d1c4b9451abe7047f69eb586be989b57019629d1cc8ed503767d93125077c76deb6cc792ab63fab46e60b05f565f4485974900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692faee1db17d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142222222220202020222222222020202055555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0141400001414000014140000141400000888aaaa8888aaaa8888aaaa8888aaaad5555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a00000a0a0000111100001111000011110000111100002aaaaaaa800000002aaa800000000000444444444444444444444444444444448888888888888888888800008888000151500001515000015150000151500002020202020202020202020202020202055555555550055005555555555005500
  | 0, 2 => 0x2222222222222222222222222222222341410101414101014141010141410100282aaaa8282aaaa8282aaaa8282aaaa800000005555555500000000555555550000000000000000aaaaaaaaaaaaaaab11111111111111111111111000000002222202022222020222220202222202055550000505000005555000050500000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000001111111111110000111111111111000002828282828282828282828282828282d5555555555555555555000055550000aaaa0000aaaa00000000000000000001111155551111555511115555111155568282aaaa8282aaaa8282aaaa8282aaa80005555000055550000555500005555
  | 0, 4 => 0xa0a0a0a0a0a0a0a00000000000000001515151515151515151515151515151502828000028280000282800002828000555555555050505055555555505050502222000022220000222200002222000155554141555541415555414155554142828282828280000282828282828000055554444555544445555444455554444
  | 0, 5 => 0x2aaaaaaaaaaa80002aaaaaaaaaaa800055555555444444445555555544444444aaaaaaaaaaaaaaaa8888888888888889111111111111111000000000000000000000000002a802a80000000002a802ad5555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10358e01440ce54050c2394014810238054c40c239481c64805103091014840630051033ce014d0c2300510308b01440ca240520718501440c20405
  | 6, 0, 0 => 0x1c319750061070d630061070d9300611c0c638061c331d50062041c65c061070c614061070c678064c40c631862041cc740611c0c631b61070c668061070c62c0610364c600610318e60064c41c31976
  | 6, 0, 1 => 0x1070cf30062041c638061070d774061070c648061220c2300610308c60061070e130064c41c318e60040c238051100c630061200c638061070c25c060c6318500620418c60061070c6440621f1c63006
  | 6, 0, 2 => 0x10718ca4061070e832764c41c308c61070e6240610328630061070c2380610319760064c70c631461070cc940610331d60064c810718c62241c63006103182380611c0c230061c318e50061070c68c06
  | 6, 0, 3 => 0x4c41c331d61070cc54061c308c500610319a600610308c38062041c230061070c604061070ce74061070c6aea6
  | 7, 0, 0 => 0x1201c318c01c41c318c02770070c631401802041c6300611c1c318c01c41c318c5c071070c630901c04c41c318c61221c318c01c41c398630071070c631801ec1070c630077c41c318c01c01070c638061070c6300a9c41c3a063007
  | 7, 0, 1 => 0x1070c631d01c010318c6006b441c318c01c01070c65c061070c608c01c41c31ab30070041c331d01931070c630071070c630e01c41c318c01b70041c308c01a41070c63007
  | 8, 0, 0 => 0x1070c63006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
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
  | 0, 0 => 0xff007e0007ff0383e0078f00fbc00e0019b3038c00001ffffe0000000071fc07c0ff8000000000f80e3fffffff8c6fffffe000000000
  | 0, 1 => 0xe0f80000003e00700000001ce4000007e000000007398066cdce721ce60000073903f00000001cfc000e001830038c00001ffffff03f
  | 0, 2 => 0xe319fe64c8c6378380060c00fb01fffffffffc1fffffe00001ffff00007ffffffffc7398066cc00001ce001830739c38001f80000f80
  | 0, 3 => 0xfffffffff800007000066cdce401f07fe1c3fc10ffffff8001ffc0ff00000000000073fe07fffce7fe0ff81fff83efc03fe07ffe003f
  | 0, 4 => 0xe0f80000000003f3f807efdcffe1f007e0007c10383e1ffffe0fbce3007e0000c603ffe1ff8f1fffce00001e3c03e03ff99fe6cdfff2
  | 0, 5 => 0xff007fffffff007399fffffce72ffff819b3739c87398000000000ffff8000003f03fffe078f00fbc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff407ea957ff5393e0978f05fbc34e4139b3339c24a55ffffe8540492af1fc07caff9100928505f94c3bfed76e8c6bfffff255ab282b
  | 0, 1 => 0xe4f825e3c17ef0f1004a245ce5092957ffffa1500f3984e6cdce723ce6139b3739cbf100daa55dfd424e001830138c36effffffff7ff
  | 0, 2 => 0xc319ec64c8c6379380968d05fb41bbfdb5ebe81adb5aa000017abf000036a9535f50f3984e6cd8c623ce0138b1739c3d901faa54dfd4
  | 0, 3 => 0xfffffffffeb5acf3104e6cdce501b07da1c3e810ffffffffffffffff40480004a000f3fe4f7efce7be4ffa5f7e97efc02fe055aa002b
  | 0, 4 => 0xe4f801428020a3f3f8dfefddffe1b005a08168103dbf5ffffedffcc3006c2040c613ffe1ffaf5fffce4d025e3c17e53ff99feeddfff6
  | 0, 5 => 0xffd57fffffff52fbddfffffcf72ffffdbdfbfb9ecf39804489082224400000002003ffffb7dfb7fbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 46 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 46 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 46 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 20
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc9491aef49b0a42c
  | 6, 0 => 0xf14685fad53f521ecfae9372c4481111b9965a73b6213bcdaffe837bac59e2bf9db399e096eeb9d68329b9df7ebd19ab74da41bc5de9309533bca7132f22857524ddc6891756431314e06d240114de3f
  | 7, 0 => 0xfb022fcecaad8994afb03a38a95904f9a6db65159f0900429ea5623e91edaff88a8e2028743552236b3ea211635d6ed12ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10000008400000610000210400000e100000484000080100000000000000001003104061080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10
  | 6, 0 => 0x3a219283622726252432
  | 7, 0 => 0x322333322333233333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 96), (65, 69), (65, 73), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 69), (68, 76), (68, 100), (70, 71), (70, 78), (70, 86), (70, 102), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [5, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 70, 70, 70, 70, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [69, 71, 72, 73, 74, 75, 28, 76, 29, 77, 30, 78, 31, 79, 50, 51, 28, 52, 29, 53, 85, 30, 54, 86, 31, 55, 87, 28, 88, 29, 89, 30, 58, 90, 31, 59, 91, 96, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 52, 112, 51, 53, 113, 58, 60, 120, 59, 61, 121, 72, 96, 69, 73, 97, 74, 98, 71, 75, 99, 69, 76, 100, 71, 78, 86, 102, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [90272010421576, 92716418604118, 25491810968114, 91504734521440, 25491810961436, 92458720577622, 89116666961480, 77065391256150, 91505693188146, 29786996299804, 91462286723141, 91461784848453, 77163773893960, 62772361966642, 77163838785888, 91376843037784, 77163771676000, 25491810962460, 23335955748380, 28683188913436, 51879703234632, 25491087170612, 92548343220040]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 76
  | 7 => 412
  | 8 => 324
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf5276697d4b3ef39c5215295b7f99013b796547d8b1a812664d1ad44619bfa2f
  | 6, 0 => 0xde7ffcb5ddde3ea8dd68d160dca23d2cd8d7a800d4d48484d3f34b61d33058fad223c418d12d4ba0cdd634bcc841b7aec5f6fadac439742db96ee6cdb6b3bcdbb4a025e2b36cc8c7b1c02771b11be74faf8a1763af262ef5adf4fb33ab3dc0a7a9d20151a6efdd61a4cf5bb1a4b886c7a1488e5ba01ae0389d8dac2c92dfc67e918d9f928d85a2408d463d338cf978fa8888a00d7f4045a47c679ff5789afcba7018acf56e50634b6dacae8d6a7f6a7268f365bd5ddce08f5c7e6d1454bc23b54f9d9c2742e907db3701c3713604021432408aa12dd1a09e2c856c4c2840b03e1eed5afa1cf2cfa818f9aea018e69ca9152a0349142ee7e50ec6df79096244b2
  | 6, 1 => 0xfca1016ef5d78a13f1e52553ef0c2e15ed70db4ceaacc5f3e5723185e55358bae508611de2c2f59ee25d5b81dfe5d873
  | 7, 0 => 0x259602d125615580251ff9a024a7126b2457c973243b38fc23daaaca2378220f231151c22304fb0d22bed4602140fd812101881520b3f9e72095c482205d165a201334c11ef00a5a1c9de1971c98c68b1b5a390f1a2c8aec19a372361931313f185335d2179f56e0165ad6cc1558409a14d4142d140e205113f3707213cca60e12e937ef12c994d31294c72412373fbc11e7449210d0e7411090d493107ee145107118590d69f8b30c451f2e0bb16cc90b4507a70b37ca880ac3c2f00a35e04f09e4096709cf7e11098f4acd089a90f107bbcbb207950f8f0765b01d06e6a5af05f64e7405566afd04892bf40453a7160254a7ee02225ac90217f6ea00e34541
  | 7, 1 => 0x4fabcb124f85a9594e50438c4e04f6154d7ce0cc4cafc42b4c37c6724bd606374baf72cc498c6bec492912ae4907286c48471d16472c79c2471b1eed46163cbf45ec0c4145901eb44537fad1428bfec14287753c424d1e5141551bd74080d437406732c94019330d3ff1c1783f8ec7693ed3e4373e4b1ee13e09836d3c74cccf3c6d393f3c1464d73b8d52153af7f12a39f0b0df394086793878e26b380bdca037235dc3371315013547af68343126e63380918132d37e4c32bdc416327dfa052f3605002f04c9732ea2529b2c9534402bf73dc12b895bc02b5f5dba2adb17f52a6230c02a23f4e028e734462879f2b52831dca6265d765725f79ed725ce5316
  | 7, 2 => 0x7907e9167902e98c78a16cad76fd21a476f257057481b96273a8c54e7318b35072df9ee872b2e13a723ce1a7715367b16fed80256e93a4626c91e0be6b8c44976ad058666ab67ff26a0c04bf693ba1c868fadfa06885b8f667f50e07678286006732415f65f834e665a07173630a18df6307464162ba1d8c616d90ec6069481f604625b95f5e1f115f57bf115ea905645d38e23f5c6f06355bcfa0de5bc1c96e5bb272975b128f205ab8ede75a03fad359f78327593190ac57efe95c575ee86b572a366256b3e7e056ab2ee356522feb56383373563011c756230bbf55e5f96d556ef3b35540c7ae54c5c3a1546374ef5410e65d53b74a9a51f0ba764fc880af
  | 7, 3 => 0xa0c320039f73db939e1a3caa9e0b91d79e0341399dbd96649d577f529c1426b59b92527f9b69b2ca9ad31b8499ce928c999572f698c5d5839886f9ef984822e497047a5c95fc328395a3c70c9555839593da54a19302f64c92cbdb9a9267466c913362cd9113a2ba8f20acde8f1981a38efcaa9c8ebddac68e09cf738d32f1478beace428ba885288a4cadd089c688a088d88a2d883a1e2887ef607b875bae16862fafed858fcc768563dec38550838c845e76be841b1ca48414560682ee477482e6b64882cfe15e82649a20824213ce80d894d88029c8117f9565377ea358697e0913087d6aa5977d65569f7cc503b47be6b32d7ad4043d7a290868792340e3
  | 7, 4 => 0xc7248ca6c7183897c6e1bd74c616139fc56630fac44bc600c3246cf4c2c5603ac17e92afbf83f7c1bdd298e1bdbffa35bc6486b8bbc3745ab979e7f2b94cd0e8b9084571b895ebd7b87874a3b8177a8cb6595b28b5cf45d4b5b8f130b5582c3eb5371cfab2bd564eb2b75b7eb28597f4b2551fadb20a6775b11aa062b0e1f19db0125224af8a1763af489187aedbb414ae3a189dadbefb81ace65a85acc4bd5cac5bd2c7ac523555aba21d90a9de97f6a975b853a92095bfa830697da825fb50a6971700a5ecd2b1a5df2d46a56f79faa468f374a454e127a401d783a378b4b9a33e5c86a2754b28a20951b7a1d5c72da1d567b1a17a5efaa169b9cba1237dda
  | 7, 5 => 0xe744fa7de6c05901e5d3c32de5abbc3ae592816be4205b86e3fe676ce3aa4360e37075fbe13de105e0fea3c1e0e9f8b1e02fe6a6e01c9ac7de9e41e1de50faa1ddf25f6fdd455094dd17d239dc198727dbef145fdadd5fa0d9c529f5d8e3238cd8c02ba6d76397dbd7244ef1d682427ad650be13d63fe40cd63cf833d633f60ad61f5ae6d5c6b56fd5bf832dd503b50ad3c5372bd39c51fed240b5b8d230cccfd202a09cd1d670efd107ce69d0f699d5d0a2f2ecd0942b99d082c6b3d02833bacf1008b0cefcf6b9cd679067cc9c318dcc669e25cc478247cbaf31f0cb761153cb4ddb4bcb405d59cb214f4fc9c5cd65c8f9ff40c8807e8fc813193ec759d946
  | 7, 6 => 0xff91ba4cfe427481fd9c6aa0fcd48b35fa88a085fa06cc4ff9bdfba6f96c953af905cab7f90298b2f8b68fc1f7502fe2f71d341ff4e6690cf4cd8230f4628877f44badfaf3cdfd05f3a93316f264f621f0fd0ca1efd50b66ee5d2287eda63b9dec1a5c24ea2a57a9e9d2a346e854dd24
  | 8, 0 => 0x360b263135d682b234a6bbf33415ef493380ffa73271372f3158e5f730720d462eeb9d9e2ecb0af82e8161812e5ad0f42de250752dc2dfc42d85324f2d137bb42be090c12b61d0852ae4618f2a23fcd82a134ad92946da2728d33cda28c93b4a27b71d742617efd524582c8423d66c0122a83ace21b1134020d53b2f1e7a9e281dedaf2f1cf51ab41b5611741a69146e1a5449f419cec221191da05117beeb92179e92531783eafc15ecdf7b14e4c63813e03d4013741cbf13525e141203cd3d11a74fbc1134d98b10cf47f7100ddd370fa664460c3965cf0b907baf0a944c7d0a7c280e0a4c400805dedabf0449746d02c61e3b0163536b00af7f7900672439
  | 8, 1 => 0x61c4ca0960de9ed75f23f9495e76f40d5e46c38d5df314645d85382e5d220a4f5cf92bd15c09abb45bd6234d5bc117205b104e755abc8ed05a3189ca5968daf458afec955843cc145790b90a5627727b546374ef52f4ce4052c743405288adbf51e8ca485193eedc5169f3c24fd860234f402cf04c976bcf4c5c6bea4bda97b448262bfc47b97a1f4747e7a84729fcca4719203d467d24f345ec0c41451304ac44a1f9124201285241bedf38416b83fa4129e34b40fbaa51404bf1993fb6052e3fa2db913ed3e4373e95daab3e70b6583b860e3b3b7a38d33ab903833a5d6d8d3918c5e238b598033878e26b379bce513758d8c13740a3f836703f8936650291
  | 8, 2 => 0x8cf5db518c5352438c2c63ac8bf9ac1f8bf8ef468bd5dd3d8a4cadd08a31c075890870db87eccaff873abcfc869920c3863e8dca85d2e5c4815e91d780f8674380761e007eb1fcf27e439ce07e29734e7caee35a7c6652a27c35fc257c112c327b6994847b34b1e67a915ed17a5260d57a4dbe1a796de2c7789c2ad6781bbe8877a21e7b7718055975ae762f757c98e9757993917546e97a7432ac4a73d6544573c806ee739aba4d737e3fee72f0848b723112c2712eded3702538916fe334a96f9042026ddf9bf86dd35ccc6c6fb5386c62fde76be59fe46ba28d866aad1ab5698745fb686b79bd67f4ec4c65a07173650d0185640b0b21629d57ab6252acaa
  | 8, 3 => 0xc93813c2c749d4ecc5d12534c4fea445c4c3a943c25b793ec2054b3fc1c7c6d9c1162fb5bffa6377bd0b56b6bceb6dddba7e2584b94a71c2b8a6039ab7f3667ab7304f88b6e81122b6a9a102b3415c51b2eae545b2de2e72b2b08fa7b12b8a76ae42d19aae13f666ad59fbe6aba72f48aaab0016aa2928b5a9dcb0daa9167427a8adeb37a8836763a87d0737a787170ba7149313a4219285a3d2fef5a3bc95ada2856c099fdffdca9fb759849ed6f20d9e6b37349ddc40279d5b548d9d4346a79c702a6a9c0fc3bf9ac5a49b9aa275e79a24df759a1ae87b999d40fd988a940b9856c76d973ed5bb96598bf0943c37c0925f47ca90f3b9b08f2793da8dd25d7f
  | 8, 4 => 0xfcfd74c7fc53be82fc481500fbd7cab9fbb7c077fba678c4faea3f8cfa3b72c5fa0434e2f9a74440f5fca222f54c801ef4e5aef1f43ab31cf2d80fa1f0cb414af0ca0198f09436ceefd70c9eef56e089ef463ff4ee936416ee43f5cfed4cb68cec7d476eeb693e5be7a23e5ee7919837e6351d4ae548998ee5439b84e4326305dffc3c88df7e4a35deea97d0ddbe99a7dd5b6bc8dd2d8388dd2676c2db9cc1d4d9572f2ed92f797bd76b586dd7575791d74a8cf3d744e4e4d7244ef1d6324223d5a17579d513ef94d4950c5cd300a4b9d2ef3c3dd2e7ae7fd170931fd0a58c92cf2a06eace077de0ccaea0ebcb9ed109cb56f0a8caea6e3dca6f605dca247a61
  | 8, 5 => 0xff1600c5fe9888c1fe2600bafdcbb131
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784cd3d5fe9cd087d4bc56e85b2b398956eb0f7c4aeac905a35aa83b7faaa17977990a7af9c904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc3f2081f130be63352efa4227227957f7120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfc0000fcfc0000fcfc0000fcfc0000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0ffffffffffffffff0000000000000000ffffffffff00ff00ffffffffff00ff00ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc00000000ffffffffffaaffaa0000000000000000
  | 0, 1 => 0xfffffffffffffffff0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00000000000000000fcfcf0f0ececa0a0fcfcf0f0ececa0a0f0f00000f0f00000f0f00000f0f00000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000fffffffff0f0f0f0ffffffff00000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffff0000f0f00000ffff0000f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ccccccccccccccccccccccccccccccccfffffffff0f0f0f0fffffffff0f0f0f0fcfc0000fccc0000fcfc0000fccc0000
  | 0, 3 => 0xffffffffff00ff00f0f0f0f0f000f000ffffffffff00ff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c00000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f00000f0f000003333ffff3333ffff3333ffff3333fffffffffffff0f0f0f0fffffffff000f000
  | 0, 4 => 0xffff0f0fffff0000ffff0f0ffffffcfcfcfcfcccfcccfcfcfcfcfcccfcccffffffffffffffffffffffff00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffff0000ffff00000000ffff0000ffffffffffff00000000ffff0000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 5 => 0xffffffffffaaffaaffffffffffaaffaa0000000000ff00ff0000000000ff00ffffffffffeeeeaaaacccc0000cccc0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fcccc0000cccc0000fcfc0000fcfc0000ffff0000ffff0000ffff0000ff00000000000000ffffffff00000000ffffffffcccc3333cccc3333cccc3333cccc3333
  | 0, 6 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333ffffffffff00ff00ffff0000ff000000f0f0f0f0f000f000f0f0f0f0f000f000fffffffffff0fff00000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccc0000c0c00000cccc0000c0c00000
  | 0, 7 => 0xfffffffffff0fff0ffffffffff00ff00ffff0000ffff0000ffff0000f0f00000ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f33333333333333333333333333333333ffffffffffffffffcccc0000cccc0000eeeeaaaaeeeeaaaa0000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 0, 8 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000fffffffffffffffff0f0f0f0f0f0f0f00000ffff0000ffffffff0000ffff0000fffff0f0aaaaa0a0fffff0f0aaaaa0a00f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 0, 9 => 0xffff0000ff000000ffff0000ff00000033333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafcccccccccccccccc0000000000000000ffffffff00000000ffffffff0000ffffccccffffccccffffccccffffccccffffffffffffffccffccccccccccccccccccafafafafafafafafafafafafafafafaf
  | 0, 10 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ccccc0c0ccccc0c0ccccc0c0ccccc0c00f0f0f0f0f0f0f0fffffffffffffffff11115555111155551111555511115555ccccccccccccccccccccccccffffffff00000000555555550000000055555555ffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffff00ffffffffffffff00
  | 0, 11 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffff000000000000000000000000cccc0000cccc0000cccc0000cccc0000000000000000ffff0000ffff0000afafafafafafafaf0000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffff0f0f0f00000000000000000
  | 0, 12 => 0xc0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0fffffffff0f00000fffffffff0f00000ffffffffffffff00ffff0000ffff0000ffff0000ffcc0000ffff0000ffcc0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 0, 13 => 0xf0f0f0f0f0f0f0f0ffff3333ffff3333ffff0000ffff0000cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcccccccccccc0000cccccccccccc0000afafaaaaafafaaaaafafaaaaafafaaaa33330000333300003333000033330000
  | 0, 14 => 0xfffff0f0fffff0f0ffff0000ffff0000cccc0c0ccccc0c0ccccc0c0ccccc0c0cffffffff0000ffffffffffff0000ffffffffffffffffffffcccccccccccccccc0f0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff
  | 0, 15 => 0xfcfc0000fcfc0000fcfc0000fcfcffff0000ffff0f0fffff0000ffff0f0fffff0000fafa0000ffff0000fafa000000000000ffffffff00000000ffff000003030303030303030303030303030303f0f00000f0f00000ffff0000ffff0000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfc
  | 1, 0 => 0xaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffffffffffff00003333000033330000333300003333ccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000cccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 1 => 0x303ffff0303ffff0303ffff0303ffff0000000000000000333333333333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0f0fffff0f0fffff0000ffff0000ccccfcfcccccfcfcccccfcfcccccfcfcfffffffffff0fff0fffffffffff0fff0afafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 2 => 0x3333333333333333333300003333000000000f0f00000f0f00000f0f00000f0ffffffffffffffffff0f0f0f0f000f000fffffffffff0fff0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaffffaaaafffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffff00ff00
  | 1, 3 => 0xffffffffccccccccffffffffccccccccffff0000ffff0000f0f00000f0f000000f0fffff0f0fffff0f0fffff0f0fffffffff0000ffff0000ffffffffffffffffffff0303ffff0303ffff0303ffff0303afafafafafafafafffffffffffffffff0000ffff0000f0f00000ffff0000f0f0ffffffffaaaaaaaa0000000000000000
  | 1, 4 => 0x5555555500000000000000000f0f00000f0f00000f0f00000f0f0000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeffffffffafafafafffffffffafafafaf000000000f0f0f0f000000000f0f0f0fffff0000fff00000ffff0000fff00000ffff0000fcfc0000ffff0000fcfc0000ffffccccffffccccffffccccffffcccc
  | 1, 5 => 0xffffffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ffffff00fffffcfcccccfcfcccccfcfcccccfcfcccccffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffff0000000000000000505050500000000050505050cccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 6 => 0x3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0fcccc0000cccc0000ccccccccccccccccfffffffffffffffffffffffff0f0f0f00000ffff0000ffffffffffffffffffffccccccccccccffffccccccccccccffffffffffffffffffffffffccccffffccccff00ff00ff00ff00ff0fff0fff0fff0f
  | 1, 7 => 0xffffaaaaffaaaaaaffffaaaaffaaaaaa00000000005500550000000000550055aaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 8 => 0xffff0000ffff0000cccc0000cccc00000000ffff0000ffff0000000000000000ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030fafafafafaaafaaafafafafafaaafaaaffff0000ffff0000ffff000000000000cccccccccccccccc0c0c0c0c0c0c0c0c
  | 1, 9 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffeeeeeeeeffffffffeeeeeeeeffffffff00000000ffffffffffffffffffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffff0000ffffffffffff0000ffffffff0f0f0f0fffffffff0f0f0f0ffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 1, 10 => 0x33333333333333330000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffcccc000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffccccffffcccc0000000000000000
  | 1, 11 => 0x30303030303030303030303030303030ffffffffffffffffffffffffaaaaaaaafcfcfcfcfcfcfcfcccccccccccccccccfffffffffafafafafffffffffafafafaffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffccffccffffffffffccffccffffffffffffaaaaffffffffffffaaaafffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 12 => 0xfffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | 1, 13 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1609080f0e0d600040313150550004141312055000411100d05504090f0e0d0c60009080b0a05500090807060550004030201005
  | 6, 0, 0 => 0x903080b0205600090807022305600090802120d2260021081a0e0d056000402150d200560011031f120d056000403150d1d05600090317120d1e604090a0e0d050c7000414120d1d0560009081c0e0d056001b09081a0e0d60409020f0e0d0570009081a0d1905600041402150d05604180317120d057
  | 6, 0, 1 => 0x40910020d056000302010d2e05600090308022d0560009082c120d0560009082b020d05604112a02120d05700081a0e0d2905600090802280d056000402120d27056000908240a230560409030f120d0c70009080f0e0d0c600041103260d0560004250302120061609080a0e0d057000903082406056
  | 6, 0, 2 => 0x908380a0e0560009030837120d600090308020d366000935020e0d0560009081a0e0d05600090334120d33600090308320d056160903080f120d70009031f120d0c6041603020e0d0570009030831060560009080a060e056000414020e0d05600041402300d056001b040302010d6002f04030201056
  | 6, 0, 3 => 0x908020f230e057001b041402120d6000302150d2e056000403010d1d0562f04160302120572f3f0903021205700043e02120d056002f04140212056003d09081a0e05600090308120d3c6001402120d2e0560004110313120560009081a230e056000414020d3b05600041107120d05600090308023a396
  | 6, 0, 4 => 0x4091a0e0d0560009430802120d6001b09082b020d604180302120d057001b040302150d63d0908020f0e057000942080a120560009080e0d41056000908120d40056002f04030215056000402010d200560004110a0e0d056
  | 7, 0, 0 => 0x95108020e0d0570050094f02120d05700090308020d4e0570009030802124d05700090807020d054c7000409120d1d20057000903021f120d057004b030802120d0570003080e0d1d290570008024a0d20290570004090302490d057000908021248200570004111402120d057001b0903080247127003d094608021245700090308440d3b0c7
  | 7, 0, 1 => 0x4110334120d05700080702120d29057160903080a120d05800090831590d200570004110302150d0570009030844120d587000957080a560d05700090802122052057001b09030802230e7005509030844120d700094608020e0d4570008020e0d2029057000903080212540570009030802530d05700090308121d520570009080d3b1d20057
  | 7, 0, 2 => 0x41103120d1d0570004096202120d057001b3d090308020e7003d090308611205700091408020e0d0570009140802300d05700090308600d5f057000903085e120d0570009460802120d5d7001b09030802010d7000908024a0d5c0572f0409030212050c80009080a0e0d1d05700095b08020e0d057000903080212055a70009081a120d20057
  | 7, 0, 3 => 0x903081a6d0d057000903086c0212057006b1b090308121d7000903086a0d1d0570009030812691d05700040903020d68057001b0908120d1d207001b09030802670d700090866120d65057000308021248290570009030823121d057004608020e0d2905716090308020e0d0580004640302120d057000903080f120d0c70004096302120d057
  | 7, 0, 4 => 0x94608020d3b45700047502120d200570008020d3b20290570004094602120d4570009030802237405700090308120d73057000903080e481d057006b1b09080212207000908026a0d2005700090308020d720570003080d3b1d29057000908022312200570009030802710d05700700903086f120d700096e08020d3b05700041102120d20057
  | 7, 0, 5 => 0x2f040903020e05700090308590d7b057001b097a0802120d70009030802790d057001b09030878020d70008020a0e0d29057000908024a0d2005700090308020e54057000977080a120d057000903020e0d2e05700090308760d1d0570000040302010d0560011090807120d05700090308240223057000903084a0d1d0570003081a120d29057
  | 7, 0, 6 => 0x9080702120d05700097708020e0d05700090802120d7f057001b0308120d1d2970004090326020d05700097e0802120d057003d097d080212057001b090308020d68700030802120d7c057006b090308020e05700094608026a0d057001b3d090308023b7000908020e0d2005700091408020d3b0570009460802231205700090308020612057
  | 7, 0, 7 => 0x3d160308021205700090308230e1d05700090308483b1d05700093e0802120d05700851b09030802127000908020e0d8405700090802830d200570009088202120d0570004090312481d057006b1b030802122970009810802120d0573f04090302120d058001b0802120d202970009030802800d057001b040903020e0d70009083107590d057
  | 7, 0, 8 => 0x308024a0d2905700090308010d1d05700098b08120d1d057000908028a0d200570089090334120d0570009030812881d057000946081a0e0d0570057080a120d290570009030802128705700090802230e20057001b09030802560d700094608020e0d057001b0903080286127001b03210802120d704090334120d050c8000908021a0e0d057
  | 7, 0, 9 => 0x4250302120d1e7002f040903023b05700090844120d200c7001b090308020d19700042503020e0d05700090802010d2005700090802120d8f05700090308020d8e4c7003d0903080e1d057003d0908024a20057000908020e0d8d057000903020d3b2e057001109080a0e0d057001b098c030802127001b09140802120d70004031402120d057
  | 7, 0, 10 => 0x9460802230e05700090308380a12057001b040903020d3b70009030802060e057002f090302122e057003d0908070212057001b09030812481d7001b09030802150d70009033502120d0570046210802120d457000903081a120d057006b090308023b057000908020e0d910579004110302120d058003d0908020e20057006b0409030212057
  | 7, 0, 11 => 0x90802120d99057001b2f0409030212700090308020e05987003d094608020e05700090308020d970570000041402120d056001b090302120d2e70009080a120d960570409030295120d05800090807020e0d0570004090394120d057000908240a120d0570009030802233a0570009030802129305700090802920e0d0570409030217120d058
  | 7, 0, 12 => 0x90308310223057000908020a230e057009c095b0802120d70004110344120d0570004750302120d05700042503020d3b057000903080d681d057003d0903083b1d05700030844120d290c7001b095b08020e0d700099b0802120d057009a0903080212057000903080212690570004250302010d0570004160302120d0570009030802380e057
  | 7, 0, 13 => 0x409020e0d20057000908029e0e0d05700090308024a0d05700250302120d2e0570009140802150d057003d0903081a1205700094608120d1d4570008120d1d2029057000409030e0d1d057000409024a0d20057000908020e0d9d057000908020d6820057003d0908023b20057000903080212053970000040302150d05600090308020e48057
  | 7, 0, 14 => 0x91408120d1d057000411030a120d05700090807020d3b057000409a202120d05700090308560d1d0570004090702120d05700032108120d1d057000903081a0e0d0570009a10802120d057001b09a008020e0d7002f042503021205700090308020e52057003d0908020a0e057001b0903086c02127009f090807020d057001b090308026d0d7
  | 7, 0, 15 => 0x3d090308020f1205800094608026d0d457000908240a0e0d0570009030802830d057001b3d09080212207000903080d191d05700a4090308121d0570009030802383b05700090308023b0598700090308120d4105700040302120da3057001b04250302120d700090802560d200570009030802471205700210802120d20057001b3d090308121d7
  | 7, 1, 0 => 0x90308150d1d0570009030802a80d0570009030802483b05700090308021205a7700041103020e0d05700095108120da6057000308020d6829057000908020d192005700040903021248057001b0903080e0d1d700095708120d9d05700040903021312057001b0908024a0d20700040946020e0d057000409030212050070009030812a51d057
  | 7, 1, 1 => 0x4aa0302120d057000009081a0e0d056001b09080702120d7000409020d3b2005700098b0802120d05700090308021288057003d090308024a05700090812481d2005700460802120d2945700090802150d20057003d0957080a12057000903080212a9057006b1b090308020e7000409030d3b1d057001b0908020e0d20700090308028a0d057
  | 7, 1, 2 => 0x94608020d190570004092a02120d057000902120d202e057002f040903121d057000908ac020e0d057000957080a0e0d057001b0903080238127000903081a0d3b057001b0903080212987000903120d1d2e057000409031a120d057001b09810802120d7000951080e0d1d05700090308023b52057000409030212ab05700090308020e05397
  | 7, 1, 3 => 0x908020a560d05700040302120daf057001b0308020e0d297002108020a120d057001b0903080d3b1d70009080702590d057000903080212ae057001b040903120d1d7006b0908021220057001b0903080212487002f0409021220057001b094608020e0d700090308121d055a7006b090308121d057000409020a0e0d057000903ad02120d057
  | 7, 1, 4 => 0x903081c120d057001b0903081a120d7001b09030831590d7000903b002120d057006b1b090308023b7000903086d0d1d057001b090308021252700030812481d290570004090317120d057040903020f120d058001b0908020d3b207006b1b040903021270009081a120e0d057001b040902120d207000908020f0e0d05700041103020d3b057
  | 7, 1, 5 => 0x409570a120d0570004b40302120d057001b0908020a0e0d70409030a120d050c8003d09030844120c700b309460802120d70009030802b20d05700097a0802120d057000908026d0d200570009080a0e0d050c7000908020a0d1905700110302120d2e05700090308710d1d0570009030878020d0570009b108020e0d0570009a0080e0d1d057
  | 7, 1, 6 => 0x90308440e0d0c700090308b8120d057003d0908121d2005700090308020db705700090802740d204c700462108020e0d05700090308120db60c700042503120d1d057000957080a0d3b05700040903024a0d05700090308020d68057001b09030802b50d7002f041103021205700096e0802120d0570004094f020e0d05700090308740d1d4c7
  | 7, 1, 7 => 0x9080e0d1d200570004090302120d33700090802120d8d457000903080212bd057001b090308026a0d700850903080212057000903080212bc057001b0903080223127040903020e0d050c8000946081a120d457001b04110302120d70009084a0d1d20057006b030802122905700bb09030802ba0d700042502120d20057000903080212b9057
  | 7, 1, 8 => 0x403c102120d05700a409030802120570009030838121d057000903080d1dc005700090308121d05987000409bf030212057001b090308024a0d7001b0957080a120d7000409030212be05700098c0308021205700090807120d1d057000908024a0e0d057000321081a120d05700090802120d27057001b0308020d3b297000908020e0d65057
  | 7, 1, 9 => 0x908020a6d0d0570004090344120d0c700090802120d91c67000946080e0d1d0570009080238122005700090802122005987003d09030802680570004110331120d05700090308120dc5c470090090302120d1e700090308020dc305700040903c20212057
  | 8, 0, 0 => 0x90308c802120d058bb09030802120d05809030802120d8d058110903080a120d058002f0409030212057094603081a120d058090308020e0d0545809a00308020e0d0580903080212c70d05800090302120d2e057090308021a120d0580903083102590d05809030802120d840583d09030802120545800040903020d3b0573d09a003080212058
  | 8, 0, 1 => 0xc9090308120d1d058001b090308020d3b7090308024a0d2005857030802120d29058001b04090302120d709086602120d2005809030802120d91058090802120d20050c809030802120d055d83d0903080212200581b09030802120d1d809030802120da30581b2509030802120d81b09030802120e0d8006b0903080212057090308120d1d050c8
  | 8, 0, 2 => 0x4090302120d054589c1b09030802120d80409a00302120d058aa09030802120d058ca090802120d20058095708020a120d05809030802cc120d0580903080702120d0580009a008020e0d0570903080212cb0d058ca090308120d1d05800090308026d0d0570903080292120d058090308020e0d200587009030802120d05811090308020e0d058
  | 8, 0, 3 => 0x1b090308026f120d80903082402120d058003d090802122005709083102120d200581b09035b0802120d8ce3d09030802120583d0903084402120580004250302120d057003d090308121d0571b9f09030802120d8090308020d3b0545809030831120d1d058cd09030802120d0580009030802740d4c709a00308020d3b0583d094603080212058
  | 8, 0, 4 => 0xca09460802120d058000908020e0d2005709030802d1120d0581b090802120d2005809030844020e0d05809030802120d9d05809030802120d05d080903080212cf0d058000903080e0d1d0571b090308120d1d058000908024a0d2005709030802120d9605809030802120db605809460308020e0d058030802120d29050c81b09030802120d3b8
  | 8, 0, 5 => 0x1b09030802120d45809030831020d054c809030802120dd30581b09a0030802120d8090308120d1d5f05809d2030802120d0580009080702120d0573d090308020a12058090308020d3b2005804090302120d20058090308029e120d05811090308020d3b05809030802120daf05809030860120d1d058090308020d3b680586b1b0903080212058
  | 8, 0, 6 => 0x25090802120d20058090802120e0d200580409460302120d0580009030802124805700094608020e0d05725090308120d1d05803083102120d29058090308120e0d1d0580908024a120d200583d0903080274120580903084402120d0c8b409030802120d058090308020a0e0d058090802120d20650580009030802381205700090308021205987
  | 8, 0, 7 => 0x908020d3b20057d409030802120d05800040902120d2005709030844020d3b0581b09030802120d20809030802120d7b058000308020e0d290571b030802120d2905809030802120d8e058000903080d3b1d0570409034402120d05809030802740e0d0581b1109030802120d8090802120d1d2005809460308020d3b05800040903120d1d057
  | 8, 0, 8 => 0x40903020a120d0589f090308120d1d05809460802120e0d058090308ac02120d058000908020a0e0d057095703080a120d0580903086602120d05809d5030802120d058090308120d1d05c4809510308120d1d0580908310702120d058000903081a120d0571b0903080212590d80009030831590d05709030824020e0d05800090308021252057
  | 8, 0, 9 => 0x4110302120d0579f09030802740d058001b090308120d1d7c909030802120d058090308120d3b1d05809030802120d05d7809030844120d050c81b0946030802120d8090308120d1da60589f090802120d200581109030831120d05809030802123a0d058090308020a0d3b0580903c10802120d0583d09570308021205809030802d6120d058
  | 8, 0, 10 => 0x308020d3b2905709030802740d3b058090308d802120d058090308020f120d058006b1b090308021271109140802120d05800090308026a0d0570409030274120d058001b090802120d207090802120d3b20058bb1b09030802120d809570308020e0d05800090308022312057030802120d1d290581b0903080212ba0d81b0903084402120d8
  | 8, 0, 11 => 0x90802120d20054580409034f02120d0583d0903080212050c809a00802120d200581109030802150d0581b090308020a120d800090308024a0d057701b09030802120d8000957080a120d0570903080a120d050c8090308120d1d0545809b1030802120d05809a00308120d1d0580908020a120e0d058d93d0903080212058090802120d205c058
  | 8, 0, 12 => 0x90802120d2005c689004090302120d0586409030802120d0580409570302120d05811090308120d1d058001b030802120d297dc3d09030802120580903080260120d0581b0903080274120d8cd1b09030802120d8090308020e0d050c8ca090308026a0d05809db030802120d0584603210802120d058da04090302120d0588904090302120d058
  | 8, 0, 13 => 0xca090308020e0d0583d0903083102120581b09030802120d4c8090308120dc51d0580009030802230e05709030812590d1d05804090302120d051e8090308024a120d05809460802120d0545811090802120d20058090308023a0e0d0580903080212481d05809030802120d6505809030802dd120d058090308120d1d2005809570308020d3b058
  | 8, 0, 14 => 0x9030844120d1d0581b0957030802120d804090302120d050c8003d090308020e05709460308120d1d0581b3d090308021205809030831020e0d0580009030844120d0c70009030802010d05709030802120ddf0580903080274590d058030802120d2905458a0030802120d29058de3d090308021205809080212590d2005875090802120d20058
  | 8, 0, 15 => 0x9030802120d05588090802120d91200585509030802120d058090308020d3b05d78e109030802120d0580946030802120d4589c09030802120d058030802120d202905809030802120d05c480951030802120d0581b090308020e0d05809084402120d20058000908120d1d20057090308020d3b050c809460802120d2005809e0030802120d058
  | 8, 1, 0 => 0x9030831020d3b0580957030802560d05809030802120d05e280409033102120d0581b09030802120d0c8b309030802120d0580903140802120d0580908020a120d200583d09030802121d0589f09030831020d058090308026f120d058ca090308020d3b05809030802120da60580903080a120d1d05809460308026d0d05809035b0802120d058
  | 8, 1, 1 => 0x1b090308020d3b0580009460802120d457000802120d202905700040903020e0d0571b04090302120d05804090302120d2e05809080274120d2005803084402120d29058090308020e0d1d058000308120d1d2905709030874120d1d05846030802120d2905825090308020e0d058e309030802120d05800090308020d68057003d090308023b057
  | 8, 1, 2 => 0x9030802740d054c809030802120d68058001b3d090308021270308020a120d290581b0903083102120d80009140802120d05709030802120d05c68090802120d20054c80409030234120d0580009030802560d057090308e502120d058090308120d1d054c8094608020a120d05809030802120d05e481bca09030802120d85004090302120d058
  | 8, 1, 3 => 0xe809030802120d0581109030844120d058090308020d3b1d05803080274120d2905809570802120d200580977030802120d0587509030802120d05825090308020d3b058001b090308020e0d704090302120d1d05809570308120d1d05800090308020d190572509030802010d0581609030802120d058e709030802120d05809030802120d05e68
  | 8, 1, 4 => 0x9030802120dc50580009030812481d0570009030802150d057090308020d3bdf058
  | 9, 0, 0 => 0x9030802120e0d05800090308020e0d0571b09030802120d058003d09030802120570903083102120d058ca09030802120d05809030802120d050c80957030802120d05809030802120d054c800030802120d290570903080274120d058090308020a120d05800090802120d200570903084402120d05800090308120d1d0570946030802120d058
  | 9, 0, 1 => 0x903080212590d05809030802120d200581109030802120d05809030802120d0545809a0030802120d058001b09030802120d709030802120d3b0589f09030802120d05800090308020d3b0570004090302120d05709030802120d1d0582509030802120d058
  | 10, 0, 0 => 0x9030802120d057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000000000000000fc3ffe000000000000006601980001ff0cc0ffffffffc000000000000000000000000001ffffffffffff8003ffcfffe0000fff0000000fffffe0007800fe000007f81fe0001ffcff0c3f078f80003c3cf0f00000000001c7007380000000000000000000
  | 0, 1 => 0xffffffff0000000000003ff800007e0000000000000007e1f83000038e00e738e3332cccb8ce396657e003f80000000000000000000000fc00000000ff03fc0fc3fe7981f80000000000000000001ffc000000000003fffffffffc00000000000000001f81fff8001ff8003ffc
  | 0, 2 => 0xf001fc00000ff03fc0000001fe07800fe007fffffffff800000000000078000003c3cf0f000fc07805e0000001ffe0000000007ff000000000000000ff03fc00038e1fe187e0f1f00007879e1e7e1f83f0cbc007f003fffffffffc00ffe7f861f8000000000000001f87e0c000
  | 0, 3 => 0xff03fc0000001fe000000000000000000000000000003ff80fffffc03f00ffff0018079e003f800001e007800007ff3c0200000000ffffffffffffffffffff800fe000000000000001ffc0003c0fffffffffffffffc0f03e7fffe003f801fffffffffe000003fc0
  | 0, 4 => 0xfffffff000fffffffffc007fff87e0f1f00007ff9ffe7e1f83ffcbfffffffffffffffffc000000001ff83f800001fe07f81f87ffffc30ff8039ce38cccb332ff3fe7995ffff00000007ffffff800000fffc00000003ffc00000000000000000003fffe001ffffffe000003fff
  | 0, 5 => 0xe38039cfffffffffffff8e5fffffffffff8000000000001fff000c3fe00e700000000003f0fc18001e00007fe00001f807e007ff003c0fc000000000000000fc3ffe0007fff00007ff80000007fe0000003fffffffc0000000003ffffffffe1f80383e0001e18787f87e0c3cd
  | 0, 6 => 0xffe03ff000ff03fc0003ff9fe187e0f1f07ff87861e181e07c0f3400000003ffc0000003ff000000000000000001fe07f80000003fc0f001fc000000000000000000000001ff00fffff807e0181ff80f03bff07ff80003ffcfff3f0fffffe6000000000000000000007e00000
  | 0, 7 => 0xf001fc00ffffffffffffc001ffe7fff00007ff8000000001ffc000038e00e73ffffffffff8ce396657e003f801ffe01f807fff800c03cf03e1c1ffff0f0c3c303c0f81e6ffffffff80000000007e1f8300003fe00e70000000000000000000000000000001fe07f800071c3303
  | 0, 8 => 0xff03fc0003ff9fe1fffffffffff80000007fffff0003fff800000000000000000000001fffffffe001fe07f80007ff3fc30001fffffff0000000fffffe000071c00007ffff81fe0719c72cc0c3ff80fffffffffffffff001fffe1ffff801ffffe07f81ff800ffc3
  | 0, 9 => 0xfff0000000ffc000000781f00007ff87861e181e07c00003ff80fff8e3332cccbffe39e67e1f83c7c0000000000000000000000000000ffffffffff000001fff87e0ffff8007fffffffe1f83fffc3f078f80003c3cf0f3f0fc1f8641ffc07fffff99fe67ffff1cf33f
  | 0, 10 => 0xfffffc00fffff03fc0fffffffe187e0f0000007801e007e1f83f0083ff80ffffffffffffffffffffffe00ff8c638e666999a018030cd40fc1e3e0000f0f3c3cffffffffff8e3fe3180000000000e638d3353fff80fffffc03f00fffffff8079fffc0001ffffffffffffffffffc
  | 0, 11 => 0xfc003e000000f003cfc00060187800fe000007f81fe0001ffc0003fff8000000000000000000000000003c7c0001e1e7878000003c3200000000fff0000000fffffe00007ff01ff8000000000000000000000078000003c00f00000fc07805e003f8000000000000000000000
  | 0, 12 => 0x1e000000f0f3c3cfc3f07e197800ffff8007ffffff801ffcfffc0007f000003fc0ff00000007f87e0000001fffffffffe007ff0000fffe0000fff0000000fffffe00007e000007ff80000007fff830003c0000000003fc0ff0000ffe66061fffc7fffffe1ff87ffffe0fc3e
  | 0, 13 => 0xff03fc0003ff9fe1ffff0e0ffff80000007fffff00003f078f800000000003f0fc180001c700739c71ff97fe5c67ffbfeb0e38039cfffffffffffffffffff87e000000007879e1e7e1f8300003ff80e73fff332cccbffe39e657e07c0001ffe00000000781f0000
  | 0, 14 => 0xfffffc00fff0000000fffffe00007e001f0000007801e7e1f8300c00007fffffffffffffc000007ffffffffffe001e1e7879f87e0fc320ffe03fffff0000000ffc006000781f0e007ff87801e001e07c0f043fff8ffc003c3cf0f3f0fc1f865e003f801fffffffffffffffffff
  | 0, 15 => 0x1ffe0000fff3ffc000001ff9ffff01fffff80000007fffff00f3f8e00003ffc00000038cfff0001fffffffe0000000001fffffc000003e001ffff000c00303c000006780000007ff80000007fffff00003f078f80003ffffffff0fc1fffe1f83c7c0001ffe7ff9f87fffff3
  | 1, 0 => 0xe3803ffe38ccff33fe338e599f871c01ce71c7e7df9f7f9ff3fcec38e00e73ffffffffffffffffffe0000383e0001e187860000003cd0fc1ffff000f0f3c3cfc3f07e197fff000000000000007e1fff00003f000003ffc0000003fffff80001f83c7fe001e1ff87ff87e0fc3e
  | 1, 1 => 0x3fffffffffffffff03c001fff800000007ff87861e181e07c0f3400000000003ffffffc000007ffe1c700739fff9996665ffffff32bfffe03fffff0000000fffffe00007e0fff00007ff9ffe7e1f83ffcfc007f003ffffffffffffffe7ffe1ffc07ffc719996665c671cb32b
  | 1, 2 => 0xf03e1c1ffff000000003c0f8000000001ff800007e01f80000000f3fffffffc003fc0ff00000007f81e003f800001fe07f80007ff3fc30e38039ce38fffffffe338e5ffff800f0000007801e00001ffcf00bfffffffc003ffffffc000007fffffffffffffffffffffff8003ffc
  | 1, 3 => 0xfc1e3e0fffffffffffc3f07e197fff00000000000000001ffc00003fffffffffffffffffff001fffffffc0001ffffffffffffffffffffffe001ffff000c003fffffe00607ff01fffffffffffffffffffffc0007f000003ffffffc000007f861c7007380000000000000000000
  | 1, 4 => 0xf1c7fc63000000000000000000007ff00007ff80000007fe00300003fe00ff38e333eccfbfce39e6761ffc07fffffffffffffff1cf33f0ffe03ff0000000000ffc00601e780000007ff80000007ffffc0003ff000003ffc0000003f0fff8001ffffc7c1fffe1e7879ffffffc32
  | 1, 5 => 0xfffffffff871c01ce7ffe7e79f9f1fc7ecfbc00000003f03fffffffff0007fffff83c7c0001e1e7879f87fffc320e38039ce38cccb332e338e5995ffff00007fffffffff8000000003c007f0000000000000001c619801fffc7fe001e1e7879fffe0fc3e
  | 1, 6 => 0xf03e1c1ffff0f0c3c3000000000000000007ff807e01fffe00300f03f000000003c3cf0f3f0fc1f865fffffffffffffffffe007ff3fc30001fffffffffffffffffffffff87e0ffff8007879e1e7e1f83fffffffffffffffc3cf0f3ffffff86400000001ffffff807fff800fffc
  | 1, 7 => 0xe38039cfffcccb332fff8e5995f8e3fe31800000000000038d000038e00e73fff33fccffffe39e67e1c7c073ffff999e667c7f1cb32f0fc1e3e0fffffffffffffffffff800000000007879e1e7e1f83f0c838e00e738e3332cccbfffffffffe003f800001ffffffe007ff3fff
  | 1, 8 => 0xfffe00000000000000fc3f060000000ffff80000000000000000003ffffffffffc03f00ffff00180781ffc07fe0000000000000000000f0001c00fff0f0c3c30000f81e0871c01ce71c7fe5ff9719c72ffaffff80003ffc00000000000000001f83c7c000001e0079f8000c030
  | 1, 9 => 0xf001fc00000f003c00003f01e0107fcf1fe7fffffffffff9ff3fcec00000003fffffffffffffffffffffffc7c0001e1e7879f87e0fc32ffffffff000f003c00003f01e017fff00007fffffffffffffff00003ff80fffffffffffffff0018079ff83ffc0001fe07f80007ff3fc3
  | 1, 10 => 0xf03e1c1f0000000000000000000780000000007f81fe0001ffc0003ffffff83fffffcfff3fffffffe7ffffc7c1ffffffffffffffffc320001ffff0000000000000001ffffffff1f07ff80000007fffff0003c007f000003fc0ff00000000001ffffc7c00000000000000000000
  | 1, 11 => 0xf0001c000000f003c00000f81e0fffffffffffffffffff19c72ccafff07ff80003c3cf0f3f0fc1f865fc73ff39ffffffffffc67ffbfebffffe000ffff003c00ffffffe0107e0f1f07fffffffffffff83fffbfff80e73fffffffffffffffe657fffffffe001ffe7ff9f87fffff3
  | 1, 12 => 0xfffffc00fffffffffffffffffe1f800000000000000000000000003fffff000003fc0ff0000ffe7f87fffff8000000000000000000000ffc1ffe0fffffffffffc3fffff9ffe0fff000000000000000000003fffffffffffffffffffffff8001ffffffffffffe07f81fffffffc3
  | 1, 13 => 0x1fffffffffffffffffff87e0fc32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc880006db5551554fd7ffeaa0192452422086e01b80129ff0dc0ffffffffe492aabaaae4a920557f9b6eb6f7ffffffffffffb6ffffcfffe8000fff5551554fffffeaa07924fe422497f81fe012bffcff0cbf078f80927c3cf0f360d81d065bf7effff249555d557254102abf
  | 0, 1 => 0xffffffffdb6ffaffebb7fff9fff97e04000124a828a0a7e1f83500078e09e738e3332cccb8ce396657e493f9080015405500004902a83bfc9b4846dbff53fd4fd3ff7b81f92440002492a80aa012bffc55022494494bfffffffffd20495800089249253f81fff8001ff9253ffc
  | 0, 2 => 0xf249fc84492ff03fc0257ff9fe1fdb6ff6b7fffffffffa41b6baa0cad078b00927c3cf0f1b0fc1f805f6d90001ffeaaa2aa8dafffd540d2097c84492ff03fc0257bf9fe197e0f1f0124f879e1e7e1f83f0cbedb7fb5bfffffffffdb5fffff87df810000db6aaa2aa9fafefd540
  | 0, 3 => 0xcdb75b7bdb6ffaffebb7db79ffe66dbadbdc925557555c94000aaf036d80deedb403f00ff6a0018079e493f908925fe07f804afff3fc3000000006db55515546d5b7eaa07924fe422497f81fe012bffcff0f40fdffff6dabebafac0f03e57fff6dbfdadfffffffffedafffffc3
  | 0, 4 => 0x4937fff000aaaeaab92800155ff7e0fdf036dfff9ffe7ebfbfffcbffffffffffffffffff6adb5d57fff93f908db7fea7fa9fafffffc33ff8a79ce79dcdb736ff3fe7b95ffff4000492000000049524000022494494bfffffffffd2049580000002fffe001555d556000002abf
  | 0, 5 => 0xdfbf7ffffffffffffffffbfffff992452420000000000001240000efff6df7adb7ebffafff8fe1ec57e49106f6924ab5aad64afff157c2fc080006db5551554fd7f7eaa07fff40007ffaaa8aaa7fffff5501db6bb6b40000000002dfb6a7ffe5f81383e492b4bad2ff87e0d68d
  | 0, 6 => 0xdb6037bdb655ad56bb7db78abe17e0f1f024952d14b448b23ca5cb36dd6defffffffffffff6dffff98002b000925fe07f804ab6f3fc0ffffffff924aaaeaab92a48155f913bf04dc927807e01935f80f03bff27ff91b6fffcfff3f5fffffe656810000492a0a2828d87e0d400
  | 0, 7 => 0xfffffffffffffffffffffffffffffff40007ffaaa8aaa7fffff55027cf4df7bffffffffffacebde657e493f90849354a552890490ea83d03e1c1fdb60f0c3c303c0f81e6ffffffffdb6fd7ff5fff5fc3fafcffe29e72082222888a48920445724126908925fe07f804275e3303
  | 0, 8 => 0x12082484492dd03740257bf9ba1fffffffffffffffffffffffffffffffa000249000000024a9200001ffffffffb6dff5ffd76ffff3fff00017fff6dbfffffff6d5b7ffffcf9e9a427ffffa9fea759d7bcc0c36d80deedb403f00ff6a00180781b6ef9096db54a5529b5000ea83
  | 0, 9 => 0xcdb60000fff5551554ffdb7eaa0681f08096db07861e181e07c05007ae89ef78e3332cccbcee39667e5f83c7c0001414505120480283289251252ffffffffff48125600017e0ffff924fd7ff5ffe1f83faffbfdfefeedb7ebffafffafc1fd7c3f7c4fffefb99fe67ff771cf33f
  | 0, 10 => 0xfffffc84fffff53fd4fffffffe197e0f040124f829e0a7e1f83f00836d80defffd57f55ffff6dfaaf9800eb0c630c46491920180308d42fc1e3e0249f0f3c3cfd7f2feb93061641080000000000a62843353fffa0defffd57f55fffffffaaf9ffffb6f7ffffffffffffffffffc
  | 0, 11 => 0xd80036024900f003cd800060187924fe422497f81fe012bffcff0ffffe494a492aabaaae4a92000000002c7c00014145050000002832000000006db55515546d5b7eaa00fdf13ffc924457115c9504088fc89078200003c00f00090fc07805f6dbfdad249555d556004902a83
  | 0, 12 => 0x2241e080249f053c146c3f07e017924ffffa497fd7ff592bffcfffc0005f210002a80aa00000005507f6db24a5fffffffffedafffd540ffffdb7bffffffffffffffffffe77fb40007ffaaa8aaa7fffbf5503c926d21124bfc0ff0095ffe6e865fefc7f76dbe1ff87ffd7e0fc3e
  | 0, 13 => 0x4925501540255b78aa07fff4e0ffffafaebebffffff5f34bf078f80927c3cf0f3f0fc1f8643c704f39d75bb96ee5cef7fb76b1e38279cefbdddb776ef7bffbb597e0c120124f879e1e7e1f8350007ef89e73df7336ccdbeee39e657a07c0001b6c0a002800781f0140
  | 0, 14 => 0xfffffc84fffff53fd4fffffffe197e041b0124a878a1e7e1f8350c22495fffffffffffffd20495d57fffffffff6dbf5ffd7ffd7f0febf0db6037bb6d00fc03fda800601e681f0e026db07801e001e07c0f04bfdf8feedb7c3ff0fffafc1f87de493f908db7fea7fa8dafffffc3
  | 0, 15 => 0x17fe4000aaa2aa8000001559ffff4094fffaaa8aaa7fffff55f3fdf20003ffd5545553bdfffaa80edb5db5a00000000016fdb53fff0036001b924000c0030280000067924400036daaa8aaa36bfff5500bf078f80927c3cf0f3f0fc1f8645f83c7c0db7ebe7af9fafeffd72
  | 1, 0 => 0x1e3827ffe38ccef33be338e599f8f1c13ce73cee6db9b779df3dcae7cf4df7bffffffffffbdeffeed60000383e000141850600000028d2fc1ffff249faffebffc3f07f5fffff40007ffaaa8aaa7fffff5500bf020001b6d5545553f5fdfaa805f83c7f6493e1ff87ff87e0fc3e
  | 1, 1 => 0x377fff924aaaeaab02800155f8000000024902800a000a03c05000000000000000000000000000003c704f39df7bbb6eeddef7ff76bfffe837bfff55fd57ffffffeabe17e0fff2124fd79f5e7e1f83facfffffffffffffffffffffffffffe3f7c4fffe7999de677e771cb33f
  | 1, 2 => 0xd03e1c1fdb60f0c3c303c0f81e6800001bd800005601580000000f3ffffffff6dbfebffaedfffe7fffffffffffb6dff5ffd76ffff3fff1e38279ce38cccb332e338e5995f924f0402497a81ea012bffcf50bfffffffe492aabaaae4a920557ffffffffffffffffffffffffffff
  | 1, 3 => 0xafe5f3f2fffffffffffc3f57e197fff40006db2a80aa05bfffc550036ddfffedb6abfaaff6a001d57ffffd0001ffeaaa2aa9fffffd540fffe801bfff555d557fffffeaa60fdf13fffffeeffbbffffdffddfc0005fb58002aabaaac0000055073e7a6fbd249555d55704410222b
  | 1, 4 => 0x60c2c821000000000010840044a06db00005b6802800a6d400300007ee09ff39e733eccfbece39e6773f7e6ffffffffffffff775ef33f04920129000000000092800001e7fff40007ffaaa8aaa7fffff5503ffb20003ffd5545553f5fffaa81ffffc7c1fffebe7af9ffffffd72
  | 1, 5 => 0x254928aa00f1c13ce75d66e59b971bc7ecdad124924a7f03fff0003ff24a7ff9ff93c7c0db7ebe7af9faffffd72dfbf7ffff3ceeefbbbf3b8e5ddfffffc9297fffffffffed5b6b00018103200000000000001114219805fa7c7d2493e1e7879fd7e0fc3e
  | 1, 6 => 0xd03e1c1fdb60f0c3c30280d014680000000124802800a2400030000bf0200009254145053f0fc1a801fffffffffffffffffffffffffff00017fff6dbfffffff6d5b7ffff97e0f7f6924f879e1e7e1f83faffffffffffffffffffffffffffffe89249253f93fff8029ff925fffc
  | 1, 7 => 0xdfbe279cfffdddb776fffbffbb5902040000000000000000200000078e09e739e7336ccdbace39e6563c7c4f3fe79999e667c771cb32f2fc1e3e06dbf5f3d7cfd7f7feb900000000124a828a0a360d83500078e09e738e3332cccb9de7b6ed7e493f908925fe07f804afff3fc3
  | 1, 8 => 0xfffe8000b6d5051414febf86a000000bfff8005557555800000aafffffffffedb6abfaaff6a921d57e1b6c06f7248015805725000003cd02c1c16db60f0c3c30140f81e0ef1cbfce75d7fe5ff973bdfeffaffffa0003ffd55455536adb580005f83c7c049341e5079b0480e832
  | 1, 9 => 0xf249fc84000fa03e80243f81f41dffefbff7fffffffffff9ffbfcee2494494bfffffffffdb56dfaa81ffffc7c16dbe1e7879fd7f0fc32ffffffff924faafeabb6bf81f5fffffc9297fffffffffffffff550236dc4defffffffffff6a4958079ff93ffc8925ff47fd16afff3ff3
  | 1, 10 => 0xd03e1c1f9240a0c283028080146f924c8002497f81fe012bffc5503ffffff93fffffcfff3fffffffe7ffffe7e5ffffffffffffffffd7200006dad000000000000000155ffffff1f07fffaf9ebe7ffffff5cbc927f21124bfc0ff0000db45507ffffc7c12494145051254902832
  | 1, 11 => 0xd0081c044920f003c00140f81e0fffffffffffffffffffddf7beeffff27ff90927ebcfaf3f0fe1fd67fefbffbdffffffffffdefffffebffffe080ffff553d54ffffffea177fbfdfdffffffffffffffbffffbfffedf7bfffffffffffffffeed7fffffffffffffffffffffffffff
  | 1, 12 => 0xfffffed6fffffffffffffffffe1f924400000000000000012400003fffff2136dbfc0ff02dfffe7f87fffff9092495405501254902a83ffedfff6fffffffffffd7fffff9ffe4fff20005551554481240aacfffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 13 => 0x1fffffffffffffffffffd7fafebf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 233 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 233 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 233 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 233 then wireAt i else 0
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
  | 5 => 1
  | 6 => 61
  | 7 => 631
  | 8 => 606
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcf05b04b
  | 6, 0 => 0xfef407b8fdf334b8fafb186aed588fd4ecbaceb4ec46a98feb687bc6e75d0002dc2c3ea5d90ad2d3d63a1364d3fed5f9cf4bd4edcd0d6619ca549a3bc1450d57bfb93849ba1d4829b84ed3e8b6ec0ae4b1b270b3ac67dc45ab17e94aa7c33024a7b02781a3bf5aca9dcce5be9d465e3c9cbe6cb79af41f1897dbbcc79388cb4c9022410a87e3e4d68300b0fe7c4d6ec77bb0db347938e0d77481b9627161de3770a5f90b6f930b7c6cbad22366f8971d5c0c37db54626e4053a440d6433a39d63e0c10933a399be43304c47d2f3162922c6a3fa72b464d2f2670d9c725453155175c1382156856c50fe8df9105deccc50321018f
  | 7, 0 => 0x1e123e631d74b63d1caf01861cadccc41c9b82401c1b4f211c0f84c21bf5e1041be46c4e1b8667f21aef50f81abab8251939f47c18b820461874ded017e62cd317bf34b4175808f017219a4d16a9b446166030cc152e33751455064213f7d32513db80c4135ea56c13525e14128ee42e128d62b512473506122291eb120d0f3e11ed677b112d10cb1101aadf102bbd8d0e657e930e262e370e150fb00e02eb100cf472090c51f0e90bc434c20bb963950b20270b09e815d909deaf7b08ff05a5080ed280072b8fbc0703f3cf06d8467d064b34ed04c274a204bc78390313334202df34f9028558c901db182601d9bbc6018444850133703400957acb0058465c
  | 7, 1 => 0x3416267d341521d833153461328d461d328181fc327d376f32607e9c31e7888831e429143164e7e83151dea330fdb59830e893b330be633530ba657c30b1fb2c2f4f3ae72f30353c2ee83a8a2e5488252dc2b55f2da2acc52d457aa52ce5ecbd2cc663a72c76e7bc2c0bc31d2c0181db2bebff812bc41b672abb391d29d8b8d129c92c4f2993a3d428ab260728a985ec2899f5ac289969d0283e1289282954b628124cda27e78e70278a5c5027658a05268e3f462650a4c8264663862604191425fe02b425fbf88525e8860825a9658c25771f2b252993fe24a1d32c23d66c0123492c2e22ee67972141864720bfad6f20ae55402086e9f01ff036351f83d1e6
  | 7, 2 => 0x4d5727714c9c8db04bf6ce9c4bf172314b3ceac54b02bea24abd17144a50ca2949dd75b7496e2537495d7fa1494dc8ea491384b748e684e148e36a4a48d96bda477cf75947575b0e472b46ac471f10cd468b8dc1467018b646389b1a45d30e8d44b6707344365f7943c02be143a4a371436df6ca430b56ff4295c21342636a29424ae69e422a4e4242281bed4033e5453f0028873ec585cf3e2525023e2400eb3dfd546b3de036ca3cedf6a93c01a6cb3baa4e213b8dcaae3b7ba0d23b56b80b3ad32eb03a7ddcbe3a12801f39f0f12a39cae2fd3927368d39170b0e3880286637e6fc043771af5f3757743e3734ec33370cfcf83652973f35d2ac59342ef2dd
  | 7, 3 => 0x6cd6c8606c5f0b096c3342826b0090816af397156a9449cd684275cb66e94840657a267a64e7d4c5649c16a863e67dd563e0daa362ccf2c4627e3655625000bf61c4648d610723525feac0205fc444005ef28c9d5dd98a345dbf7c615d8b50955d448e255d2738d75c8581a55c7b3edc5c51bbdd5c4423e25c19f3645a5679105a459efd5a3f1ea55a25d20559fde2ca58ff5b2157e9e98357973c4957896fd057850145575d120a57070c4f56650c995627727b55d15a3455be50ef54a55c0b54663b8f5442c4755374d844522f72ed51bceae651a1f3b5508cb812505c8c79502950cc50163bdf4fd735c54e0b11554da10ec34d9b1f0e4d8ff10f4d7d4e85
  | 7, 4 => 0x837e504a8338b34d831cc3928285c691828287ca82483f6781bda5fe8159c9f08141899c8133026c8114bdd58110468180b06233801ee4e37ff077797ebd748f7e09bf007de4305f7d475ee27d2cd0197caee35a7c049b887c0287a97b87862a7b4e07a07b2246947b205a2c7ad9c9cf7aa4048c7a36b69c79a807f878af36c17897571878273e62779641dd776d562d77210dc976497d3375ad59da75a999bc7567283f754e146e7538e7a8750cc31e74ce077f746f14e6744c28c0741e300773f21ba573a2ad4573405c56732ec8c571b9222870f2bb8470ed560c70eaf74670bbaed670abd6ca708c04e06fdb373c6de78ef06da2c4976d25bd346cf2899a
  | 7, 5 => 0x9ff356169fdc26a59f7181e09f22ad409ef5815a9ecfa8da9e9ddfd89e5a14da9d94ea5e9d843de39d735a129d5e80fc9c54b09a9af4199e9abd2e659ab5ef7f9a9081629a552cae9987449c9982f66d997355f5993a630598f181bf989e3fac97acbdb196ec295d969992459555fc9693f2783893dbdd18926ace639254013c919a97cf91942c40913b0c5890faa97290c20f4b90a7af9c9066cae38f7a01798f5a87fa8f212ce38ed7b53c8e3dd48c8e2cdb3d8d852f9f8cd699228cafb00e8c5bedf68c0fcc978b4205528afb01f28abe55c88a6c67b38a2888ea8882b637883da61f880948ff87e2d2c086aec5f286a4b7d6867a875884b54a5f847892e4
  | 7, 6 => 0xb88be143b846c6edb7abe818b7a1f54db78e6097b739b4d9b5e996d6b5baa69bb57b861fb55bb435b50a61c8b4eb7551b4d2d5ccb487db9fb44b4698b4098ec8b3dc40a1b39a1a57b398956eb374fb76b2df2d80b2b73e45b2430a27b12eba5eb121f52cb11c225ab0f7c4aeafff8846afc067caafa095e0af6996b5af5fa4cfacef2883ac82173dabf24759abe01b03ab739c09aaa6637baa9c2239aa908ed3aa5056b2a9f54c86a9be5ca7a993b538a964a337a9430d46a92d13a9a7fa5f1ba7952479a758cfaaa74de5aaa729fa1aa7149313a67bea5ba50c383fa4dddfcfa4a9a228a3cd6544a30fcab5a2d128c4a23b003ba1ff49c0a1bba7cca13bc272
  | 7, 7 => 0xd0dc7e4fd04f9d58d045cd86cfe00e55cfcce651cf765337cf5d67b2cf007eb0ced100d5ce9ae0cdce7418f4cdf784aecde4a846cdb5eb8acd97494dcd8d080bcd726d92cd3d5fe9cc63f5ddcc303015cc2db398cb9fec7acb4a3753cb37e1d1cb03894ccaf6788dcad384d9ca0578e5c952a32ec94ce630c945605bc77d6521c764a825c639282cc5ff39a1c57678aac5321e52c5186684c2d99d62c2cd0c77c22a08b0c1ae50e5c11c134cc03691f8bff9e813bf40bc43bda6d551bd816734bd67066dbd3de92cbcdd7662bcd2cea5bcb49530bc9c0c5fbbccee3cbbc864ccbb70eca8ba286b0cba28122bba1b9cc9b9fb805bb966b376b9375b9fb89a4bd5
  | 7, 8 => 0xeca9b022ec953893ebff2a3aebf9a96feb7388ebeb693e5beb5b6847eab87239ea993233e984d8d0e973ebefe8d2fd70e875cb50e73c13c8e731d286e6cc7cd7e63e8b1ae42b15fce3d9d697e3a2571ce349c04be329c42fe24d3f82de2517c2dde397fcdd6ea5dadd1950dedc9f5b07dc8733d7dc83ecd8dc71d6f2dc48edbadc185a64dbdf2e83dbbbd8b2db89aee9db57c61adafe5c63daf1cd85dac79d07da78801ed9b69e25d969bdaed8caf384d8ab8c6dd8726130d7eff94dd7b762f6d75763ccd74b9fccd729c89ad72631afd723b091d6be730cd60abbadd600ba5dd5f7b268d46bfa92d42cda16d40d082cd2f06e18d28a48fcd168923cd108534d
  | 7, 9 => 0xfff361ddffef333fffdf9f6affa51c9eff3346a6fed01455feaa472bfe9888c1fdacc1effcef2995fcd4e632fc792c06fc5978d2fc09642efbc92630fb59bba5faab7d3ffaa06856fa6d2ca9fa66a168fa4c12d7f9bce6f2f9b12052f95093e6f8e8983af87c35dcf7aedcd5f75ce064f72cb833f712b97cf6be1b59f6851e78f65f197bf64e45d9f5636062f54c801ef494a606f42b7d1ef3cd8e67f31cbe89f25056e8f23d4da3f1579b27f0efa983f0b3f493f0771b39ef564f34ee9f484bee936416ee88e0dfee5c41c7ee573222edb1d2a7ed8598dfed853575
  | 8, 0 => 0x1a1f675619056fde18f6971718d98dac18d249fc1795e897165c07191526407d14d87607144d75e413d5d6711398ef5013172ba712afea6012856fbd12034bf411f56dd8100f19a0100673930fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40c773f860c5d09e50bfe0a830b2a663c0b0609310a7b81a90a6e173a0a4627ff0a39349c0a1fa6d6091c80090833f08107d6e69c078e7200074f616d074f5184072f7f9a072b442106f85203069910f8053879fc04d9263804c06354048b09aa030285c302b2e7c002aad2c5029f3d0302364b0c021425eb01dbcf08011ae94c00ddf2a300274461000a0205
  | 8, 1 => 0x3209bee431cd2cc231a90883316461b03157935130f8a76830ef0df9304d10ac2efd20052ee480802e33970b2d8fa4172d3767d92c54b4db2c15bd4a2b6edaf12b1fd4852adb030f2a7f57d22a709c152a4383fa29c1469029bd37e2299e18fb292cd5a028f77bf62877513827de871227dc96a02770017727335ae826516308264ef7d72603f20d25cf8ed2254a64ef25050bbd24ebbc0224adcced2406283b23771c992337f35b224ab559216a7a5e20fe59dd20e76f1520d44a15209f67771fa9e4991f233dd11f1de2f31e4a28f41ca7503e1c92f1f71c726da01c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ab270b81a80a4a9
  | 8, 2 => 0x48e684e148c7664a48c49ed048812873485d335647aa8650479eb2bf4732c7a146a00c7e469f0ce9465f8381460f732745c4a49d454ab35b4518904744fde1ff44bce07c44542e9c4424224d43ef3faf43007ac4429c681a4210a9cf41a5e61041270551411db98441063c8740bb7374404f1c0b403c12c63f6bf1183f4c73e93ef803273ecab33a3eb9d19d3ea9d6383e27bcf73dcd74d43d4653de3ceb48163c73fa773c72e43a3c5548163c47a3c83c1a0eb13bef7fd43b833cf43a93fdb6394fb8b438e13390378e462f37839df337599ab236749073353ad8eb351f4ba5351f28e734fd8f9434f24128348ca959340a2dc333fa8a6f326090e2321af598
  | 8, 3 => 0x658d4dec64fe0ced64551b2863e0daa36388f31c632cf89862e4a8246256236e623d59bb61ea5a3f61cbcfb861ba2ea661aab76f619d587e6176ff9361437d3a611f4c95610435b360e28372608c27d85fe8db155fdbcaf95faa0f485f0070025ed814615ec4e5225e9179445e6fdd7c5e2929975e10b92b5cd9d4965bbbe13e5b75e7395b642e405ab1743c59e3bf54595bcad859241ad35759a0dd57071c3856d70d6f56cab36255b0691a54faa4b654b439e85464510053af9a6d53580fea5148bef55146eedb4f47666b4f3dc68f4ef8d9b44ddd2f934d2c78994c197ce34beff0934bc1e32f4b8bd0864b68370a4b1a6c944a3e12424982a83a493fdda9
  | 8, 4 => 0x80bf2f29805cdfa18028538a7fd0a08c7f76782a7f4e6f717f3218677f19460a7e66cd0b7e64327c7e22d36f7ddf8e827dd54d407dbe67387d7af2fe7cd1c3137c5139427be224367b71e4607b4f81ea7b0410d47a7d51517a73dcc57a4a86af79eed83c78bbf1df77e7dc9d7761408c7703944876f5200b761042237433b9e7742490e174202eff731551ac72973ea371e3484c71df654071246430709f29e06ff842d26fefbffa6fbcfbd86e9f6f316def1a866dc9ac696c3fb0cc6c2af9786be756ea6bd100ab6b6945db6a9ca6ba6a08f33d69f7689d69a020e96990f250689a8b9366f02190668492776673a3f36633c4bb65c297b665a9e55465a3f96a
  | 8, 5 => 0x9e80c2f39d99e6009d88b8ae9d7dd3be9d74f3089cf57c319c8471599c2db8489b2729919a6fb15599f3538199e605dd99601a5b9953801d98a02c33980b978697a08bf0976cea5a971b78fa971576b395a5e4029474a5f393ef512a93ed392e92e93b1e92e0a5cc92b76c1d924c0e4490bdf752904481bd8f7e68f48ed83cbc8e8a72468d8d8c8c8d7050208d6196138cf9d90f8ca08ee28c564a1f8c376bfc8af104c38aecbbcc8abc432d891d8b738916220788f3d1a288e0c85d887fc317887d9a7e878f7c008679d8ee85a5fba68533b15684cb225e84a4eb0984554d6184515c6283f51b858379858d8338b34d8335bccb82912c5381825f1681609163
  | 8, 6 => 0xbca76cc7bc493651bbe65413bb73ec4ebb57e24fbaf6b536bac7e909ba6412eaba5dd02cba193071b917cd8fb8fca74cb8d96746b87c35b6b63c66bbb6074455b5f3d32ab3a73663b36f1e86b359fd8cb1b9b89cb1835a13b0ba412eb07cfb78af18598aae97cbcaadb40031ac905a35ac857047ac0707d9abd1ae2fab8343f3aa8f5ebaa9663719a930dd6fa85be6eea854886da8249728a7b45779a7a52599a7451c10a7325707a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba583c668a54897d8a4c972f6a390573ea2dc573ea2bcd0bba250b03aa22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fe86e8d9f7083209eb37de09ea809f7
  | 8, 7 => 0xd8bf007fd85ec19bd7202886d702bf77d64c5e49d6069045d56e1b5dd553ab03d4289873d4029aa7d3917163d3803890d303e22ad2cc32a8d12c9509cfe18f39cf7e006acee4c0d7cdfdc547cdd866edcd94c6eecd75390ecd1d64afcd087d4bccf611f9ccb1442ecb510693cb4cccc0caada87dcaa8a944c8fe0049c8abfc00c88e04d1c8056c20c7b2b977c78ef939c701aeafc6ac745fc6961c3bc5abd254c57678aac541960cc4724e40c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc28f7a3bc28895cfc24a4dcbc23db30dc1c961a3c1a17268c0b1d38bc0847af0c01f313fbf932072bee9bc69beaa9bedbe9151c1be46a967bda79e73bd29a123
  | 8, 8 => 0xf3e99500f3481209f2d2750bf2cdd8a2f2355aabf1551f9cf0fd7c3cf0fa02bdf0c94cbff031a44befced22eefbf048eefa22a00ef8f5aa1ee9ef714ee4e9137ee287bffed407379ed235708ec49cb77ec02065ceb9a0147eb6e52dfeada512aea5ac554e9ece1f0e9c11186e8083267e7b46f4be7484ecae646e807e5b3348ae591dc4ae4f1973be4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e079795be052c65fe0119ff1dff6d8e6dfdbee33dfb9ecf3dfae7212df632782df39d17bdf333469ded08536dd4e61d9dcdb46dbdcae7700db1011a3da3e4308da3bba91da117184d9ce1a0cd980a4da
  | 8, 9 => 0xff59cf87ff4ee851fea82cddfe1aa226fe02d276fdf36a02fdae81a5fd6c77f0fcd07d12fbfa4a8afb8c9ad2fb7f6cb6f9eda84ff9cf5244f98187cef9305a69f921b10ff889789af8213c27f7e6fda7f7e6f7f4f79aa205f7705476f72e8184f5d284e5f589f083f50052a3f4ea3e47f4d53b27f4d26aa8
  | 9, 0 => 0xf98822def7e6f7f4dac79d07d54d50f2d292fa8ecbc2a3a1c2f82f95be137c31b777c4cfb34acaf8b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d475dbbe84328eb013dd5d1c13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe419d9378515d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x621802a1800019430080188c01aa60000640c52020000000001058c4300c01880d18060059310c03006230062980470d5310c00002c18040109310c03000000062082c2580414c00000021020400054c020062988601804258c414c00000009820ac0068c43000000042081710c1300c01b82088060109601153000008260100710d5300c00000000000705310c0300621800918000000000007906a988608c4160c0300
  | 1 => 0x2a0a10000180454800000b0044000036002200002306a90000000058400008482c400004040620400034621000000e048800000012020400058122000000000002800000000180003024400003608520400000000038000a03881000c221240800354d4200000b20710000101310810000d2124000025412204003088a90200000048408000c81c40000254942040000082081470d5310c1000000000080000000000
  | 2 => 0x3106a90200000048400006a9a840800038122040001c2a10000000038408002081c400000590120400318829000010945480000c018a40000028122040032a849000005515080000030a84000036006204000820310000181058810006218040000314c4200000000308100000028408000028820400304c0200001aa621020011500880000c01aa40000424c02000002a091000000002040800000282040005905200
  | 3 => 0x1aa6010000012150800002082440000058c42040000086082000c400880000c0988408006110d20000212621000001a310810000018a2040046494204001b0209000018c42481000848044000000016102000aa60100000d503880000c020a40000610c92040032a071000018435480000ca98040000058c0200001800710000016454800006a80c40000314c020000032051020001a300800000301c4000030006200
  | 4 => 0x2c0710000184354810000021220e00000c01000020207102000163148000084a0a40000058062000002c0310200101028810006202440800164c02000002c6210000095310810002a804400004140e200002122a90000041100800006a824400000080e200002024a90200105018800000b212400004240e2000018a0110000000018400006002440000424c520000004031000001a404810008480c40000404d5204
  | 5 => 0xc07102000c5018800000000420400300542000000c0510200000304408006201c4000005812204001b00310000194404810000b12a4080005402200001882a10000109054800000b1aa408006141620000188071020000604881000c4202408003100a204000b20710200095018810006a80c40800154542040022a07100000c8310810000102440000058552000018a62102001150188000000024208006010d200
  | 6 => 0x302821010001501880000c2a1240000654062000002c2a10000016104800004a81c408002540a204001aa01100000550488000082980400003540e204002126a900000c9320810006a8144080031412200000042a1000004100880000829884000042454200003088690200109104800000b01c40800310122000002c0510200055038800006a98840000154062000002c0a900000c5038800008c1aa4080021484204
  | 7 => 0xa08000000320410000020a20000000d410400000200800000003841000002022080000016104000004a88200000350400000018220000000c4100000000a88000000414410000022a20000000c5104000004288200000154400000000c20800000d51000000001080000004044000000188208000000e1000000005082000004244000082804400000540e200001aa091020011530080000c218240000058d5200
  | 8 => 0xa820400000c910400000868820000015041000000aa2080000054100000008688000000354410000022a208000004110000000420820000031440000002122080000094104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x48082a14098182405008441010078381a0c058081409010140408038180a040100c0401
  | 6, 1 => 0x1110484206100383e1e0307438120105c240e0d808040e0d0200c190c05c1016
  | 7, 0 => 0x178d468210d8cc5c320d8c4602f100b85a2c058ac362a0d8904023100a45027130944823
  | 7, 1 => 0x238cc5846178d88a26108c488432110480321f8f86421188f4782f1d86c741b1c8e06e36
  | 7, 2 => 0x1c0ccac262a950405329128a2202813c944b270fc9a4c190f8222f259286c0b24884901b
  | 7, 3 => 0x320bcba632e1885e2f10184c02f190d840252f978ba5c10098b65a2a130b2262c15ca02f
  | 7, 4 => 0x159c84033360cce62f391c4e06f1a9b8406d360bc64422b9acd4323486c406833998ca1b
  | 7, 5 => 0x229fcfc2f058c8fa32131f0da23119ecec7a149e4642f3c0c8ee1b3b1d45e742c1343632
  | 7, 6 => 0x14a347a8c100c9168a44a210e2c430d90a444220d046316a045e32400c4223c011f05a4a
  | 7, 7 => 0x1025cc4961fa55284e2b9209a2f10081265549114e620489a8462f48080a44d47a384047
  | 7, 8 => 0x520bce29e519804625510cd426d1928064791927d3c9d17a7064684da692e994c1585e70
  | 7, 9 => 0x19218e6254b0904ca8260a4402f2588c5e4a471fd52a81d19c942151a9c92320829842a5
  | 7, 10 => 0x1d1fd124a582145e2f271a8aaaf102b85eac17aac4020430815aac4d86d5673190815426
  | 7, 11 => 0x56a156c2f4608c90b55a0096633442c88a85119c0ac302120c824b102c50230310f55e34
  | 7, 12 => 0x4a8cce0bc5d81c4632190ccc64d290bcba475d15972b84e0f8361b1f91c966a2d2dc368e
  | 7, 13 => 0x100c988c010b0d0467612fcbe234c8c85ec10d8a54ac04c184e0bf1925452605f2ed7a25
  | 7, 14 => 0x19131903a0db1d32a5190cc5e20530cd4a4b632d98a73381794c1b1a9fc402f13a80be9f
  | 7, 15 => 0x24a049cae6590478c9678c816203c8bd9c4b668d0a4cc1932cfe3305b29922f2508d8e25
  | 7, 16 => 0x6b355a8201098d1c2069aac945a463485e2c190d142701b0cd10d122215a0ae418c86233
  | 7, 17 => 0x19a61ba5c1f0bc402f6e2e05e706db68e0572a218e05526b6440ba55b61aed2352e8682f
  | 7, 18 => 0x709c46a61528bc4ce06f9b5bc32178c864215027cd04a100c8562a1084532520dae0c49e
  | 7, 19 => 0x1d0983a1037dca1b4309c402038099c84a249e464e3269c9c41b
  | 8, 0 => 0x73099d03a743ad4233768c938eb103b474ee740805e86433b5d8eb7506dd2e850a19cee6
  | 8, 1 => 0x193c9e6e6740bc36327906c36f14312c36f01786d42ea178bc40e81786c40eb430e9de32
  | 8, 2 => 0x119c0665e768804686430bdd6f14e06df0ed7308436327c3ddda3a0dbd9d6e7193d5e81b
  | 8, 3 => 0x7488138f01086c64fe11bf5f821781c05e21193b1d65e79ba1f6fa2f1785ee67c8e9e633
  | 8, 4 => 0x1006dd2f8732845efd8006dd433108e85e860dbec425e7f88040f91d08436f91d3b1f8e8
  | 8, 5 => 0xd8c836fa7c3b0962f1186dfeee81404401b103e874eb10a71e41b17c0441017427200e9
  | 8, 6 => 0x74a1843067c8c9d2eb7c8c9eced7abe5d01b7cba206e882881f304773bd0c2f81c0d0c4b
  | 8, 7 => 0x75881d22074bace0f7768be10327686df470743a440e673be5e85e7e41dd29c7bc1836e7
  | 8, 8 => 0x11c1cbcfb7f2704c4b2f3a5e6f82f06dd0f317ba0949c7486df44b7e86d0c200dbe442fa
  | 8, 9 => 0x7406d425e0da84742076c2608200db9c5e3a7fbe1f4f84306c42ed7406c161b7e8c9fc86
  | 8, 10 => 0x853ac36207686c40322f39a05024e3a138f81d3c5daee4e42214a1103b5f48638425daec
  | 8, 11 => 0xdbe05e1b0dc31f22f7c08612327a06cbcf87ca72164b1786df01b103b6141b758e9d82f
  | 8, 12 => 0xdb99cc9c1d3ac4c5e0d8ea10f884099e6e610a185f0c78a71424a863a494f882178222f
  | 8, 13 => 0xd86d0c2186b9c42e775bba0f0010bb60aff4306df4217c06ce0f4100cdce867c3add621
  | 8, 14 => 0x190985e4a73410403a1d3ae04e873a85eb047c86c942f1d3a1f42f7d08538200da19d500
  | 8, 15 => 0x7d0bdcef60dbd436ef830e8362f738bc5e9c8586c369c748e836eb100ca16eb1d3dc36e6
  | 8, 16 => 0xd8e9f4e7748c9f0212f3e9d62184179d2fa7ba71f0a17339d421b7d39c648673be440ef
  | 8, 17 => 0x7d8bdd707193e9e90275b989423190c9fd06730bdd05e7439df49c0dbf50c1b78a710ce7
  | 8, 18 => 0x1382f50c15ec2f74c0608e7508ea0a2f74885e89c0dbe4bc1b508ca0c2676ba04109
  | 9, 0 => 0x10880401b1008442201008040201008040201006c4220108844221108843620100844221
  | 9, 1 => 0x6c3620
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 5 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 6 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 412 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 412 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 324 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 324 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900985010308568246950821888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110015__k11_aux

theorem PEqualNP.Outside.V_meta_110015__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985010308568246950821888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985010308568246950821888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110015__k11_aux.upper, PEqualNP.Outside.V_meta_110015__k11_aux.lower⟩
