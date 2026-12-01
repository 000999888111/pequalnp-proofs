import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95531__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1357135f1357135f1357135f1357135f1357135f1357135f1357135f1357135f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x15151f1f57575f5f15151f1f57575f5f15151f1f57575f5f15151f1f57575f5f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x115533ff337733ff115533ff337733ff115533ff337733ff115533ff337733ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x131f131f135f135f131f131f135f135f131f131f135f135f131f131f135f135f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0x115533ff115533ff337733ff337733ff115533ff115533ff337733ff337733ff
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0x30f030f33ff33ff333f333f33ff33ff030f030f33ff33ff333f333f33ff33ff
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0x5050f0f55555f5f55555f5f5f5f5f5f05050f0f55555f5f55555f5f5f5f5f5f
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1115131f1357135f1115131f1357135f1115131f1357135f1115131f1357135f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1155135f1155135f1357135f1357135f1155135f1155135f1357135f1357135f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x5050f0f55555f5f15151f1f57575f5f05050f0f55555f5f15151f1f57575f5f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x115533ff115533ff115533ff337733ff115533ff115533ff115533ff337733ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x30f030f135f135f131f131f135f135f030f030f135f135f131f131f135f135f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x105030f1155135f1115131f1357135f0105030f1155135f1115131f1357135f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 1), (10, 2), (7, 3), (11, 3), (19, 3), (5, 4), (7, 6), (14, 6), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12), (19, 17), (21, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28)]
def r1sG : List Nat := [5, 10, 7, 11, 19, 5, 7, 14, 10, 11, 13, 13, 14, 19, 21, 19, 26, 21, 23, 30, 26, 27, 29, 29, 30]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 6, 6, 8, 9, 9, 12, 12, 17, 17, 18, 18, 20, 22, 22, 24, 25, 25, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe010fc8fc573973967b67bce6ee7d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe000f80f8063863801b01bc60661d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (5, 4), (7, 6), (38, 6), (19, 17), (21, 17), (49, 17), (19, 18), (21, 20), (23, 22), (54, 22), (37, 33), (49, 33), (38, 34), (39, 35), (51, 35), (37, 36), (38, 36), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52)]
def r1sG : List Nat := [5, 7, 19, 5, 7, 38, 19, 21, 49, 19, 21, 23, 54, 37, 49, 38, 39, 51, 37, 38, 49, 51, 54, 53, 54]
def r2sG : List Nat := [1, 3, 3, 4, 6, 6, 17, 17, 17, 18, 20, 22, 22, 33, 33, 34, 35, 35, 36, 36, 48, 50, 50, 52, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf890b0ee
  | 5, 0 => 0xfc6186b5cffad924a5e2e6eb236d2b7b2352f7d61fde185d11927a61
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa0000ff000000ff0000aa00aa00aa00aa33003300330033ff00ff00000000f000f000f000f0cc00cc00cc00ccaa00a000aa00a0
  | 0, 1 => 0x55005500550055ff00f000ff00f00f000f000f000f0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3621b53a2155362155361595321585321575362545
  | 6, 0, 0 => 0x362155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5927e27c97f116edfbe946589fff890736f2eed734ecb76fdf
  | 0, 1 => 0xa448107fffffc6486880da03b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe07c07f0006c38f9c65c9fff00063070e0c7346c0001c0
  | 0, 1 => 0xfe4f1c7f07fe0e7c78e0fe03f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(10, 2), (11, 3), (19, 3), (10, 8), (11, 9), (19, 17), (49, 17), (19, 18), (26, 18), (26, 24), (27, 25), (57, 25), (49, 33), (42, 34), (43, 35), (51, 35), (42, 40), (43, 41), (57, 41), (49, 48), (51, 50), (58, 50), (57, 56), (58, 56)]
def r1sG : List Nat := [10, 11, 19, 10, 11, 19, 49, 19, 26, 26, 27, 57, 49, 42, 43, 51, 42, 43, 57, 49, 51, 58, 57, 58]
def r2sG : List Nat := [2, 3, 3, 8, 9, 17, 17, 18, 18, 24, 25, 25, 33, 34, 35, 35, 40, 41, 41, 48, 50, 50, 56, 56]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5b1436d
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000a0a0a0a0a0a0a0af0f0f0f00000000f000f000f000f00c0c0c0c0c0c0c0ca0a00000a0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc9fe45edcf6fff840e76f1bb3e7bf5c9ce4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe006dc76fff000c70e1830e187000c60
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_91 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_91 : Lower dom_91 roots_91 goal_91 6 :=
  lower_iso isoMv_91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

def isoMv_110 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

def isoMv_117 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_117 : Lower dom_117 roots_117 goal_117 7 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 1), (10, 2), (7, 3), (11, 3), (19, 3), (5, 4), (7, 6), (14, 6), (38, 6), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12), (19, 17), (21, 17), (49, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (54, 22), (26, 24), (27, 25), (29, 25), (57, 25), (29, 28), (30, 28), (37, 33), (49, 33), (38, 34), (42, 34), (39, 35), (43, 35), (51, 35), (37, 36), (38, 36), (42, 40), (43, 41), (45, 41), (57, 41), (45, 44), (46, 44), (49, 48), (51, 50), (54, 50), (58, 50), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [5, 10, 7, 11, 19, 5, 7, 14, 38, 10, 11, 13, 13, 14, 19, 21, 49, 19, 26, 21, 23, 30, 54, 26, 27, 29, 57, 29, 30, 37, 49, 38, 42, 39, 43, 51, 37, 38, 42, 43, 45, 57, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 6, 6, 6, 8, 9, 9, 12, 12, 17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 25, 25, 25, 28, 28, 33, 33, 34, 34, 35, 35, 35, 36, 36, 40, 41, 41, 41, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 5
  | 6 => 31
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf97fb56cc3d93364a20277969e0bfeec8d104321
  | 6, 0 => 0xfdf4a2a0f02ec572e27a972bde6748a4db3264edd3e57a00ce8e225cc8a2587dc2d474bfbc908cd6abb1a6e8a8fc3611a79e5861a59a5c9ea2753f3195eedff58c0b847c84fccbd176b2c08a58bcfd233f56bce03bcc4b8e34bd92e332b9d0192ea6819221f40ce01ae554351a6de5640eccb74006e4120e0670b57b
  | 7, 0 => 0xf92dd199ee12c54de5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab03b1c5f8f8b65ae62a89ff75df820a75d017f5159e4d220448b58423ef2c9303e51fe3b358f846f242a74e0196926bf
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f000000000ffaaffa0ffaaffa0ccccccccccccccccffffffff00000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0aaaaa0a0aaaaa0a03333333333333333
  | 0, 1 => 0xeeeeeeeeeeeeeeee8888888888888888ffffffff88888888ffff0000ffff0000ffff5555ffff5555aaaaaaaaaaaaaaaa55555f5f55555f5f00000000ffffffff
  | 0, 2 => 0xaaaa0000aaaaff33ff33ff33ff33fafaf0f0fafaf0f0aaaa0000aaaa0000fffff0f0fffff0f055555555555555550f0f0f0f0f0f0f0f0000ffff0000ffff
  | 0, 3 => 0xfffffffff0f0f0f0ffffffffffff0000fafafafafafafafaffffffffccccccccffffccccffffccccffffffffaaaaaaaaffffaaaaffffaaaa00000f0f00000f0f
  | 0, 4 => 0xfcfcfcfcfcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c214950c214121470c2141510608505440c20405
  | 6, 0, 0 => 0x1130c2141610c0c24806103085490610354214a630314a44860040c2141530308a00860c214a408610308551261130c2152610c0ca011610314a4506103085281610c0c23ce634c0c214a610b0c214a6
  | 6, 0, 1 => 0x10308a010610c58228060c214a50864c3085288610b0c215261030852986103085297610314a511630308548864c70c214a610308a500610c0c549161130c2280610c0c2141610c58214a6
  | 7, 0, 0 => 0x11330308529de10c0c214a710c0c23c529c010c0c228060040c214a418430374214a710c0c214a01c0103085294670430308529c01130c214a610c0c214a39c46cc0c214a7004303085499a10c0c214a711930308529c43030852927
  | 7, 0, 1 => 0x10c0e008529c030308528867c430308529c010c0c52916
  | 8, 0, 0 => 0x10c0c214a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffceb91040403dbfdf7fbffeffaba3be47d99f7bfffffe4410100f23f147e90fa2b34d32ba78b9e554dc69bc6f61d5517106e099821
  | 0, 1 => 0xfffffffffffffc0208e0112445cffffff954d1573ff2085fffc010ffe9a77fff8e495379e6f1bdc7dab239643909e28000001bbefeff
  | 0, 2 => 0x1658800071b7d9fd57fadbeabddfcebfdefe7d5532084f1bc010fffcebffffe7d6ac86190e4238232cb35161d186800df7a0003fef
  | 0, 3 => 0xfffffff9e6e797fffffffffc110ddfefbfdeff7f7ffffff5f767deffebbf7fff9f7bfffffef5bdd7dffde79ffff71f4000c50000060a
  | 0, 4 => 0x3bedffbbfeffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0c000000003c0fc01f81fe0003803e01d8077bfffffe0000000f03f007e00f80330c30187831e00000001c070003f1ff07f89fe21
  | 0, 1 => 0x38e3f9ddf377c0000e0000001cffffff80000073ff0001fffc000fff1c67fffcf880038e6701cc1dffffffe3f8fffc000001fffffff
  | 0, 2 => 0xe3980003077f1ff07f89fe21cc30c07de7c780000000701c000fff0c07fffc783ffc7198fe33e233cf3f9e1f387c00fffe0003fff
  | 0, 3 => 0xffffffe1e0c783fffffffffc000cc3ef9fde7f7f7fffffe07601deffc03e7fff077bfffffe701cc1dffce39ffff3074003cfe0000e1f
  | 0, 4 => 0x33ec3f987e31fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 44
  | 7 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdb2d4c5bcbdcb7f8aa00f4b65d7498913f56bce0
  | 6, 0 => 0xfb6d2ecff9ceb022f80adb2cf5bb619bebed4b1aea7e1bbfe66acd38e6527f1ce5116fb3e4e004deda288db6cc3c097fcad7f953c48f09f6c060a091bd15572db9653685ad87bef6acd99b96902d5b0c8e6a852089e954c87a98c065764d3db57011161a69904ec96897507560c081b75d3edab7532064854c11abda43cfd0223d7b1e3a3cc117773a36cad53387c5c42268795720c3fe2c2039fdd71f601c511e586d1a178028051658ec5600f8abef
  | 7, 0 => 0xfe971ab2f9554771f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec94e31041e46d9577144efaef63d084ce73ba453601957081117a485a0167ebc1d0566de44
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x500c9201a0192402003004000060080000c0100
  | 6, 0 => 0x42020000000000000000000000200000000003004000000001000000030000000600048404000908080000000000142020000000400000000000a1010000000400018404000708080006101000000040003840400000010000000100000004000000040000000800000020000000000000000000000180000003
  | 6, 1 => 0x4003004040000001000c910100000000003004040064880800000030000000400000004000108080000003
  | 7, 0 => 0x200000002000000040000000800000010000000400000004000000080000001000000020000000c000000000000000000000020000000400000008000000300000006000000000000000000000010000000400000004000000100000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_91

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (19, 3), (5, 4), (7, 6), (38, 6), (19, 17), (21, 17), (49, 17), (81, 17), (19, 18), (21, 20), (23, 22), (54, 22), (37, 33), (49, 33), (38, 34), (39, 35), (51, 35), (37, 36), (38, 36), (100, 36), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52), (116, 52), (69, 65), (81, 65), (71, 67), (83, 67), (69, 68), (100, 68), (71, 70), (102, 70), (81, 80), (83, 82), (85, 84), (116, 84), (87, 86), (118, 86), (100, 96), (101, 97), (113, 97), (102, 98), (103, 99), (115, 99), (113, 112), (116, 112), (115, 114), (118, 114)]
def r1sG : List Nat := [5, 7, 19, 5, 7, 38, 19, 21, 49, 81, 19, 21, 23, 54, 37, 49, 38, 39, 51, 37, 38, 100, 49, 51, 54, 53, 54, 116, 69, 81, 71, 83, 69, 100, 71, 102, 81, 83, 85, 116, 87, 118, 100, 101, 113, 102, 103, 115, 113, 116, 115, 118]
def r2sG : List Nat := [1, 3, 3, 4, 6, 6, 17, 17, 17, 17, 18, 20, 22, 22, 33, 33, 34, 35, 35, 36, 36, 36, 48, 50, 50, 52, 52, 52, 65, 65, 67, 67, 68, 68, 70, 70, 80, 82, 84, 84, 86, 86, 96, 97, 97, 98, 99, 99, 112, 112, 114, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [96032633454849]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 12
  | 5 => 71
  | 6 => 75
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd829a0b8ca9becf6c96cde62a95f9d7c9b95aee7981fa6c08c81d4887fd5e5d86138f7d45a4874122f678cd7113f3c68
  | 5, 0 => 0xe91d325ee85e900ee7e38f4de619807fdf0e8dcede2fbeadda363516d9377c89d36599a0ce6cd4a8cca890f4c5a68561c1491606b1db36f1b15d8b3baebe927eae41afb6a2254f01a002dfac9e045cab9d7e9bc29826b45291e0c98a8bd0971088f8020386327c548534dada83daa36280649b3b7f8c203e7e06a87b7a90a05474814fd2729aaca66fd487676ead54eb6ea4f35e6dc75e2d6cb62ee569339a7066b7613d634159165598148c5372fbb8532f8d2e45659e994289885d41ef967237618555360c4b0934c681d934a4636533cea16f2eac12fd27c11e182119def11df68f131b8b3a01169e316a16292b1c113f3c680ed8b5120b08e78603f520f2
  | 5, 1 => 0xf8140fadf759773bf69a8342ee6622b9eb957911eb935ccce98f88a6
  | 6, 0 => 0xebba424eeb787581e8443a27e71ed0a2e4b3c7c7e46d82d0df952a18de96718bde1ba6c1dc60eebed8c48ea2d20785f6cb057a63c6a80b08bff91acebb0f2c1ab73a2bf3b3a0a4b8b2bcdc30ad944e2ba7844403a639a65aa36351ad9d85a954912f8c129042e3908e56f7058d998ea98b91715685ecfd0e85c3903d84eb15407fef95567f5a6a0c7a560e0679e044d4797492647963620c75337c69740c49ed7403e8607326532f721523e768a04e18642304db5fa3ebd95f3916275df595f358d1f0ba588e8230485516fb474e8b743bfdc31d3b6b400b3a0358672678d3f323cd60ca235584151b88201e1aacc4b5169e316a0ef54a82095415f4000f5f5f
  | 6, 1 => 0xfcb86c3df98430e3f89a24b0f43f8ebbf3c517bbf3b035fcf34e671ff3149d2ff0f251ceedbd8510ed42844f
  | 7, 0 => 0xfee325e5fdf919b2f90f2afef8ad5c21f8739231eda32f29e37a9bc3e1bfe3c0c5580fd0c06e211cb81bd132ab989b5c92f883ab7fb503087ec2570e6981f9dd6502e0db64980b2963548af56163cfcf292c55cc200bb9b714543f84
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff000000000000ff00ff00ff000000cc00cc00cc0000aa00aa00aa00aa00aa00aa00aa00aaff00f00000000000ff00f000000000ff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0ff00ff00ff00ff00cc00cc00cc00ccaa00a000aa00a000aa00a000aa00a0
  | 0, 1 => 0xff00ff0000000000cc00cc000000000f000f000f000f000f000f000f000f00000000000000003300330033003300000000ff00ff0000000000ff00ff55005f0055005f0055005f0055005ffa00f000fa00f000fa00f000fa00f0a000a000a000a000a000a000a000a0ff00f000ff00f000cc00c000cc00c0
  | 0, 2 => 0xff000000ff000000ff000000ff0000ff00ff00aa00aa00cc00cc00880088ff00f000ff00f000ff00f000ff00f0ff005500ff005500ff005500ff0055550055005500550055005500550055ff00ff0000000000ff00cc00000000ff000000ff000000cc000000cc0000ff000000ff000000ff000000cc0000
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00cc00ccff00ff00aa00aa00ff00ff00880088fa00fa00fa00fa00c800c800c800c80000aa000000aa000000aa000000aaff00ff00aa00aa00ff00ff00aa00aaaa00aa0000000000aa00aa00000000cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 4 => 0xfa00fa0000000000fa00fa00000000ff00ff00a000a000ff00ff00a000a0ff00ff00ff00ff00ee00ee00ee00eeaa00aa00aa00aa0088008800880088ff00ff00ff00ff00ec00ec00ec00ec0f0000000f0000000f0000000f0000ff000000ff000000ee000000ee00005500ff005500ff005500ff005500ff
  | 0, 5 => 0xff00ff00f000f000ff00ff00f000f0f000f00000000000f000f000000000ff00ff0000000000ee00ee00000000fa000000fa000000fa000000fa0000f0000000f0000000f0000000f00000ff00a000ff00a000ff00a000ff00a0aa000000aa000000aa000000aa0000ff00f000ff000000ff00f000ff0000
  | 0, 6 => 0xf000ff00f000ff00f000ff00f000ff00000f0000000f0000000f0000000fff00f000ff00f000ff00c000ff00c00000ff000000ff000000ff000000fff000f000f000f000e000e000e000e0ff00ff00ff000000ff00ff00ff0000ff000000aa000000ff000000aa0000fa00fa00fa00fa00fa00fa00fa00fa
  | 0, 7 => 0xff00ff00ff00ff00a000a000a000a0ff00ff00ff00ff00aa00aa00000000ff00ff00ff00ff00fc00fc00fc00fcf000f000f000f000c000c000c000c0ff00ff00ff00ff00ee00ee00cc00ccf000f000a000a000f000f000a000a0ff00ff00ff00ff00ff00cc00ff00ccff00aa00ff00aa00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x482445410220544023c540c100e40c200d408100c40c204b40ca04940c220041c2185410204040c20404
  | 5, 0, 0 => 0x49708115435420535102640614308116057d708f155e5c204550d709d154308115c56d7081694340204550c264061435c2040500308101035c258550d508815435020535
  | 5, 0, 1 => 0xd7053395708534c50d50810143081a5350e808115579c2045599708115435c296450d709335570814cc50d70a3154308116250d5045394354214d50c2841155508114c5
  | 5, 0, 2 => 0xc2045016f5ee04555c2b411543b02045509900c614356b04550c264b6143045a4e50d40811543a8204550ca64961435c534e55c114e31445c204550c21693542045a4c5
  | 5, 0, 3 => 0xf90911543e0206950f70811542045d0c50c2045d943d4204550c2053d15510204550c206925435f30455c870811543c4204550ca08115435f004950d708815436403985
  | 5, 0, 4 => 0x35fdf0550c114ed1435c2ec550d7e8115435c218550c114e89430853745
  | 6, 0, 0 => 0xc264589860d564539860f95c2045654264531860d709917e60d50994d860c264581860c26457186bc35c204566d709969860d709901860d708114e600309901856c35c204560d40994d860d70814456
  | 6, 0, 1 => 0x9916931860d7081f0560d71c204560d765339860d708116460d708115360d509901860c26694d860e809915865e7099158699709915865c265331860d708117460d70ab04560030811745c835c20456
  | 6, 0, 2 => 0xd7c1925860c264501860d708115a60d70813c56bd7b9915860d70ae04560ec09915860d5ad915860d916939860d709917f60d409915860d708114c60ea09915867c35c204565d914e31861170991586
  | 6, 0, 3 => 0x35c214d5099174318601708114c50d70a504560d708114d60c2645d9860c2653d18654409915860d708114960035c205350c26692586c8709915860f109915860ca09915860d55c204560035420455
  | 6, 0, 4 => 0xd914ed1860035c114e50d708116960d7f4204560d7e99158600308116950d7c0204560f85c204560d914e89860f8099a5860f70991586
  | 7, 0, 0 => 0x35c26536183557099158700354264561835c264569870d70ae64561c35c264531870d71c264561c35c26454d870d709917461c35c2ad9158700309917461b20d709915870000d7081156f0d709915870d709914e61db0d70991587
  | 7, 0, 1 => 0xd764539860d709916961c00c2645a5860d7c0264561c3e17099158701709914c61835c26452587
  | 8, 0, 0 => 0xd70991586
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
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
  | 0, 0 => 0xf92800fc4a100ffffaadb736645d975f2cedfdfffe8a0fffe120ffe8a0fffe120a6fcf5f3b78bbffffffdb736765d975f2cedfdf
  | 0, 1 => 0xffe8a0db7202059030a0c48744000000248c98900175f0001edfa268a0d312020fffffffffffff04945520a589bffffffdb73676
  | 0, 2 => 0xf93f0afc4bfc4ffffffdb73676ffffffffffffffb7faaff5bfe4a268a0d312020ffe8a0ff7a120f93f0ad843644f93f0afc4b744
  | 0, 3 => 0xffffffffff776ffffffffff776ffffffdb7367604805500a401bfffffffffffff5d80002cec100ce32cc5973476ffffff8200200
  | 0, 4 => 0xffe8a0fffe120fffcf5ffff9bbfffffffffffff5d975f0861656fffffffbf7eff59030a0c48744f93f0afc4bfc4a6e8f5d3b603b
  | 0, 5 => 0xfffcf5ffff9bba6e8a0f3b6020ffe8a0fffe120f93f0afc4bfc4a03c00f003880fdbf5ffceffdf59170a2c49fc4ffffaafffffe4
  | 0, 6 => 0xa6fcf5f3b78bb0000000000000ffffffff7bff606c0f503b403ba6fcf5f3b78bbffffaafffffe4f93f0afc4bfc4fffffffffffff
  | 0, 7 => 0xffffffa2a5a9bffffffaeec300fffffffbf7effa6fcf5d333032ffffffffff776a6fcf5f3b78bbffffffff7bff6fdbf5ffceffdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00000fc00000ffff0018734000d800f006c3c7f00000ff80000ffc000fffc000003cf0e383838ffffff187343600000000003c0
  | 0, 1 => 0xffc0001870000ffc30f1c7c7c7000000e78cbc9003fff0003fffffffffffffc3f003cf0e383bf80000000000000f03ff01803430
  | 0, 2 => 0xf03f00fc03fc0ffc00f1870006f03ff0ff83ff8f27ff0ff93ff8f27ff0ff93c38ffc000fc70000f03f001803400f03f00fc03400
  | 0, 3 => 0xffffffffff436ffc00ffffc0060dbcff00630360d800f006c007ffc00ffffc3c70d8000006c000ce32cc1873436ffffff0000000
  | 0, 4 => 0xd8000e3ec000ffc000fffc000ffffff187f7f70d800f0060006ffffff1873436f003001c007c0f03f0018037c0ffffffffffc3f
  | 0, 5 => 0xfffcf0ffff838000000e380000ffc000187c000003c00e003bc0003c00e003800f03f00fc03fc000000000003c0f03f00ff83fc0
  | 0, 6 => 0xffcffe3ff83f0fc00f007c007f03ff0fc03ff00fc0ff03fc03f003cf00003030ffff00fffffc0f00000fc003c00dbcffe3efbff
  | 0, 7 => 0xffffff0000000ffffff006c000fffffffbf3c3e003cf00003030ffffff187f436000000e380000fffffffc73ff6fdbf0ffc6ffc7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
  | 5 => 4
  | 6 => 18
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x83b936096163cfcf3b418d9334ea5d3c
  | 6, 0 => 0xc466781da19edcc89e8b454895bc85c18d9317066bfe2a8466c2c4d1662a2f9d5abe33c84edae85f49d7b28a47f3807d39e66fce2d8925bb1d2f51b7175b56d00bef5afb000c0f92
  | 7, 0 => 0xda8dfe87b16773e687baa2dc79675eb66fad8d066c19aef866c2c4d15fbc4a4a5b2202474c026c323c11297615eddc020e7a6fca0c0f5fe5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa0192402000000028064900d0085200
  | 6, 0 => 0x80085100000000000032440400000008000a101000000000030040400090808000210100014200000000000007080800c91010000c20000200400000708000002100
  | 7, 0 => 0x20000000000000000000000000000000000000000000000800000000000000200000004000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 7 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 71 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 71 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f00000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_91

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 1), (10, 2), (7, 3), (11, 3), (19, 3), (5, 4), (7, 6), (14, 6), (38, 6), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12), (19, 17), (21, 17), (49, 17), (81, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (54, 22), (26, 24), (27, 25), (29, 25), (57, 25), (89, 25), (29, 28), (30, 28), (37, 33), (49, 33), (38, 34), (42, 34), (39, 35), (43, 35), (51, 35), (37, 36), (38, 36), (100, 36), (42, 40), (43, 41), (45, 41), (57, 41), (45, 44), (46, 44), (108, 44), (49, 48), (51, 50), (54, 50), (58, 50), (53, 52), (54, 52), (116, 52), (57, 56), (58, 56), (61, 60), (62, 60), (124, 60), (69, 65), (81, 65), (74, 66), (71, 67), (75, 67), (83, 67), (69, 68), (100, 68), (71, 70), (78, 70), (102, 70), (74, 72), (75, 73), (77, 73), (89, 73), (77, 76), (78, 76), (108, 76), (81, 80), (83, 82), (90, 82), (85, 84), (116, 84), (87, 86), (94, 86), (118, 86), (89, 88), (90, 88), (93, 92), (94, 92), (124, 92), (100, 96), (101, 97), (113, 97), (102, 98), (106, 98), (103, 99), (107, 99), (115, 99), (106, 104), (108, 104), (107, 105), (109, 105), (121, 105), (113, 112), (116, 112), (115, 114), (118, 114), (122, 114), (121, 120), (122, 120), (124, 120)]
def r1sG : List Nat := [5, 10, 7, 11, 19, 5, 7, 14, 38, 10, 11, 13, 13, 14, 19, 21, 49, 81, 19, 26, 21, 23, 30, 54, 26, 27, 29, 57, 89, 29, 30, 37, 49, 38, 42, 39, 43, 51, 37, 38, 100, 42, 43, 45, 57, 45, 46, 108, 49, 51, 54, 58, 53, 54, 116, 57, 58, 61, 62, 124, 69, 81, 74, 71, 75, 83, 69, 100, 71, 78, 102, 74, 75, 77, 89, 77, 78, 108, 81, 83, 90, 85, 116, 87, 94, 118, 89, 90, 93, 94, 124, 100, 101, 113, 102, 106, 103, 107, 115, 106, 108, 107, 109, 121, 113, 116, 115, 118, 122, 121, 122, 124]
def r2sG : List Nat := [1, 2, 3, 3, 3, 4, 6, 6, 6, 8, 9, 9, 12, 12, 17, 17, 17, 17, 18, 18, 20, 22, 22, 22, 24, 25, 25, 25, 25, 28, 28, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 40, 41, 41, 41, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 60, 60, 60, 65, 65, 66, 67, 67, 67, 68, 68, 70, 70, 70, 72, 73, 73, 73, 76, 76, 76, 80, 82, 82, 84, 84, 86, 86, 86, 88, 88, 92, 92, 92, 96, 97, 97, 98, 98, 99, 99, 99, 104, 104, 105, 105, 105, 112, 112, 114, 114, 114, 120, 120, 120]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 41
  | 7 => 280
  | 8 => 227
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x28c82300
  | 6, 0 => 0xfe94019cfe7a8050fe3c527df961f0bdec9b1b9bea80d8d8e7c5c90be16077e4d5c0fcc6d4f57e71c8062308c3567becc1cd750bbc7f615abafc97ffa4f5a6808e1b87ab8d8f9aa68cf978fa8cf68c918cdb9e198821bece8060aded7429dd466bb22fc169c0e96263b54c825e0cd01e5a8351d54bb337ed45547716410765d83a25c52d2c84682b2c0753bf1cdb55bc1c9af38c0b20a5f50afbf1070a6b81a709dbe08c
  | 7, 0 => 0x3f9e2b153f36934b3ea9f0163da1925e3d648c643c785e163b09ebd63a236c59390aed1838f53e6838317c6a358c2a0f356f47ae32699c39313674c32ea2529b2c84682b2c6d3bcb2b8527af2b3e628d28ff60d628e7344627f2c43126bde4b626b2557d26766aaf254d36b02472227b2373e6c5237085e422324d6c21d4aab7219c27da1e9ac82f1ce094e61c7e48221c1b4f211bfd371e1bf5e1041bc923d41b82ae311b31b8c91a48036e1a2f70fa19352012166030cc162f1964152fb4ee152b014d129db40c11a581a21129b4bb101ab30f0fc7d12a0f6197340a35e04f097633a40800c97f0580883804359a74040002e002a8b174016930390138d257
  | 7, 1 => 0x7959983a78d64f7c784e683d775423aa7601603675fe789e75dbf21974bc9cb67429dd4673a42ebe7318b35070c0e72d70a4d5f16fb3f3346e8397b76e13b0096e11533e6df643806bcd062e6b8b92b769a23d0368e6710468e44eaa66cf928f65a1aa9e64c9200f62d72de45fcde0685ec75ceb5e8fdea55dd48e7f5dbfa55f5d670a8a5cd0e4f85c3c75e35c22470a5a228bb45831770d57500c3f57070c4f55cf86e755a2e70f556ef3b354be9f485194edea519206525138b71650502a6a4fe4ac304e6690584de5543d4d25fd534ba1a81c4ae2dcfb4a17256b49aed34b48e8708e481e3e98467b0286464cb8584514860642632043413538523fef207d
  | 7, 2 => 0xb2de4f3db13335bcaff159d4afc067caafb597fcacd60d1aaafa63baa9b854d5a8b96270a8aaf576a5df58cea50c7fa5a4eee775a4e76e44a4765a13a458f83ba1a60f25a0d667bca0bf8c2da0aa04589ffe549f9ef5815a9eb96a409e7a3fe19e5ebf5c9ce360d09cbca1149bc095f69b471c5199c49bc3993a630598fd1d95952d597993eebb8d9319f95c91ef724591ef5699911ab68b90d7a42d8f3a94658d3fa94c8ca8cf508b21f01589c0486e87a8d570875bae1687501d518743a03086dc0866868e1209862f066386179a19860941fb85ffcd8a843e832a82af60f181f99a1680b06233809ab3837ea4c4097e8efe007e7367e67c0ecbe87b23dd9b
  | 7, 3 => 0xe6fcdd80e4d4099de4421efbe3dfb294e31f9b28e16a10dee16874dae141bf2be0a292b0df186f9bdf0f2d53ded6c676dd749ccbdcd2ce94dc8699b5db6756b3dafa5c46d8c02ba6d87d1948d722c14ed6f55314d4d1a854d457c203d42cda16d3cbd4fed332c6e9d165bd89ce1b8f36cdbd0f34cd8a3fd3cd858c32ccfe52cecce338c1cc6544b9cb480f08ca4bcb1aca265cfdc97f26a6c4198dc8c3daaa7cc2c952b6c2906b34c159d88ac07bc497bfd5fd9bbedeba0fbddc1773bda6d551bd816734bd43095ebc41e8dfbb44363cbb2d2161ba879447b9c3bb1eb99cdd83b8665c48b68de9fab655bec8b6410378b42df00db3727b49b3695779b33107d2
  | 7, 4 => 0xfe671999fdde6357fdc5db20fd2fb58efc5978d2fbd4c679fa6b5027f8d8aad7f82d1629f7aedcd5f796ceeff75b0d17f64eba91f417d57ff25253aef2467e6df228ea77f17aa4aaf15dc9f0f14fab0df08c074fec6432b2eb251bf3e87bdcd7
  | 8, 0 => 0x4982a83a48c49ed0479eb2bf4747e7a845e8177144a353f144a1f912426fb33d416b83fa3e6950813d6e44253a2a2818394fb8b438d0a8e5379bce51378be56537244d9b3517af453415ef4932f7a6263255c9aa30f8a76830e2f8b82ee480802e5ad0f42b1fd4852a8b9da72a709c152a134ad929cf964b292cd5a0254a64ef2472227b24582c8421cb364620ed1b261e3e88b51b7a5e6c1afe2ed51a702cc51a69146e1a1f54ee19adf71314643699131f731912afea60128e6dbe0ff546020fd78a7a0e1cd3b40d4abfac0d3268a60b0609310ab35a530a7b81a908ed0ac9074f5184050fba7704c0635404802b8e02c61e3b029f3d03012c952500ddf2a3
  | 8, 1 => 0x891d8b73890870db88c55e7d8655e290863e8dca848e733984833e2e83f95bee83a757a58315e72a82b4986e81ae02be80ce378f80761e007e0554697b068912770394487433b9e773c806ee739aba4d731197eb72c0a283723112c2717a9ce570c409cc6ff842d26def1a866ddf9bf86dc9ac696c6fb5386c3fb0cc6aad1ab5698f193a68aea17d66849277650b7181648b31c7646192be63bac07e63794d07631ccf3e61c4ca0960de9ed7607f220d5f8fb3395f42f66a5f3a5e8d5ec4e5225df314645c09abb45abc8ed058f24306559dd18c5554c4da54be9f485443a88852c743404f7001984f3dc68f4ea4dd984e1079c34c976bcf4c197ce34b8bd086
  | 8, 2 => 0xd3d4e951d29025d1cee30d64cc457c53cc3c07e2cb9ed109cb4cccc0cb0a7545c84fd0e7c6ac745fc5781e1dc577fa23c5734682c4e0fe61c35c2706c31a71ffc1c7c6d9be33af47ba7e2584ba66179eb9c254c7b917cd8fb8abfda2b4a29fe5b1b1756eafb0ccd5af22ab5caedf1bd4ac0707d9ab2cfff0aaab0016a9e83c70a923d7a4a920f00ca8249728a7df1424a7a3524ca6132c8fa4c3c76aa3ba6c7ca1a60f25a011c4b79fdffdca9d5b548d9d4346a79a352d209a32825599f209fd9980045f98c4220c98a02c33971576b3924c0e4491b256139132947790ead7e58feb0da38eab66738d8d8c8c8d1b13c98cb73cde8bf9ac1f8af104c38abc432d
  | 8, 3 => 0xfff93da4fd6e4288fcfc83f7fc959272fc481500fbb7c077fb443382f9c60edff9a591d1f5fca222f589f083f3f7ad9df2d80fa1f2d2750bf0fa02bdf0c94cbfec02065ce9c11186e879c19fe646e807e49af9b4e2b1e16ee2466b42e1daa23be1c2d238e0dfeec2deea97d0dbcd6ce4da3e4308d92f797bd843c6d2d83ae811d744e4e4d70629ebd6d9413c
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fddcd7784cbc2a3a1c56e85b2c2f82f95c03d8b37be137c31b398956eac905a35a31aba40a11191f49222e77085e9baae7be7163e7b9511f56bf320536aae5cd35c4f4d0e586cdc5d4d8b8bdc475dbbe83dd5d1c130be6335227957f7120d0f3e0c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccfffff0f0fffff0f0ccccc0c0ccccc0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffaaffa0ffaaffa0ffaaffa0ffaaffa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeececeeeeececeeeeececeeeeececffffffffffffffffcccccccccccccccc
  | 0, 1 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a055555f5f55555f5f55555f5f55555f5f33333333333333333333333333333333ffffffffffffffff0000000000000000ffaaff00ffaaff00ffaaff00ffaaff00eeeecccceeeecccceeeecccceeeeccccfffff0f000000000fffff0f000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00055005f0055005f0055005f0055005faaaaaaaa55555555aaaaaaaa555555550000000000000000333333333333333300000000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffff0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a50f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 3 => 0xffffffff00000000ffffcccc00000000ffff0000ffff0000cccc0000cccc000000000000fffff0f000000000fffff0f0ffffffff00000f0fffffffff00000f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0fffffffffffffffff00000f0f00000f0fffff00000000ffffffff00000000fffffafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 0, 4 => 0xfffffcfc00000000fffffcfc00000000ffff000000000000ffff000000000000ffffffffffff0000cccccccccccc0000fffffffff0f0f0f0fffffffff0f0f0f0fafaf0f0aaaa0000fafaf0f0aaaa0000ffff0000ffff0000ffff0000cccc0000ffffffff00000000cccccccc0000000005050f0f05050f0f05050f0f05050f0f
  | 0, 5 => 0xffff0000ffff0000ffff0000ffffeeee0000eeee0000eeee0000eeee000013131313131313131313131313131313fafafafa00000000fafafafa0000000055555555555555555555555555555555aaaa0000aaaa0000aaaa0000aaaa0000fffff0f0fffff0f0fffff0f0fffff0f0fffffafa00000000fffffafa00000000
  | 0, 6 => 0xffff5555ffff0000ffff5555ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffa0a0ffffa0a0ffffa0a0ffffa0a0005500ff005500ff005500ff005500fff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffff000000000000fffffefef0f0fefef0f0fefef0f0fefef0f0fffff0f0fffff0f0ffffc0c0ffffc0c0
  | 0, 7 => 0x5f005f005f005f005f005f005f005ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000f0f00000f0f00000f0f00000f0fffff5555ffff5555ffff5555ffff5555fafafafafafafafafafafafafafafafaf0f0f0f000000000f0f0f0f0000000005555ffff5555ffff5555ffff5555ffffffff0505ffff0505ffff0505ffff0505
  | 0, 8 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffaaaaa0a0ffffffffaaaaa0a0ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffff5050ffff5050ffff5050ffff50500000aaaa0000aaaa0000aaaa0000aaaa05050505050505050505050505050505
  | 0, 9 => 0xaaaaafafaaaaafafaaaaafafaaaaafaffafa0000fafa0000fafa0000fafa000050505050505050505050505050505050ffffffffffff0000ffffffffffff0000fff0fff0ff00ff00fff0fff0ff00ff000f0f00000f0f00000f0f00000f0f0000ffffffffffffffffaaaaaaaa00000000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 0, 10 => 0xffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa8888888888888888fffff0f0fafaf0f0fffff0f0fafaf0f00000fafa0000fafa0000fafa0000fafafcfcfcfcccccccccfcfcfcfcccccccccffff1111ffff1111ffff1111ffff1111fffffafafffffafafffffafafffffafa0a0a00000a0a00000a0a00000a0a0000
  | 0, 11 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffaaaaaaaacccccccc88888888ff11ff11ff11ff11ff11ff11ff11ff1100000f0f0000ffff00000f0f0000ffffffffffffaaaaaaaaffffffff88888888f0f0fafaf0f0fafaf0f0fafaf0f0fafaffff0000aaaa0000ffff0000aaaa0000
  | 0, 12 => 0xffffffffccccccccffffffffcccccccc0000ffff0000aaaa0000ffff0000aaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffffffffffffffeeeeeeeeccccccccffffffffffffffff0505050505050505f0f00000f0f00000f0f00000f0f00000fafaf0f000000000fafaf0f000000000
  | 0, 13 => 0xffffccccffffccccffffccccffffccccfafafafafafafafac8c8c8c8c8c8c8c8ffff0000ffff0000eeee0000eeee0000ffffffffffffffffececececececececfffff0f0ffff0000fffff0f0ffff0000ffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffccccff00ff00ff00ff00ff33ff33ff33ff33
  | 0, 14 => 0xfffffffffffff0f0fffffffffffff0f000000000555555550000000055555555ecececececececececececececececec0000eeee0000eeee0000eeee0000eeee0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000f000f00ff00ff000f000f00ff00ff00000000fafafafa00000000fafafafaaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 0, 15 => 0xffff0000ffff5555ffff0000ffff555555555050555550505555505055555050ffffffffffffffff0000000055555555f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff33ff00ff33ff00ff33ff00ff33eeeee0e0eeeee0e0eeeee0e0eeeee0e0ffffffff00000000eeeeeeee00000000ffffffff05050505ffffffff05050505
  | 1, 0 => 0xfafafafaaaaaaaaafafafafaaaaaaaaa000000000000ffff000000000000ffffff03ff03ff03ff03ff03ff03ff03ff03f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0fffffffffffffffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 1, 1 => 0xfefefefefefefefefefefefefefefefe00000000ffff000000000000ffff00000000000033333333000000003333333300000000aaaaaaaa00000000aaaaaaaaffffccccccccccccffffccccccccccccffffffffeeeeeeeeffffffffeeeeeeee0000ffff000000000000ffff0000000000003333000033330000333300003333
  | 1, 2 => 0xeeeeeeeecccccccceeeeeeeeccccccccfffffffffafafafafffffffffafafafafcfcccccfcfcccccfcfcccccfcfcccccffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffffffaaaa0000ffffffffaaaa00000000f0f00000f0f00000f0f00000f0f0
  | 1, 3 => 0x555555550000000055555555000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfcffffeeeeffffeeeeffffeeeeffffeeee11111111111111111111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030201005
  | 6, 0, 0 => 0x302070f130c60408070e100c612080207150c6040802070f14604080207060f60403070f100c608020f0d130c604030201070c604080200070f604120807110c6090802070e0c604080f0d100c604080201000f60408020e0d0c6040b020a000560908020706056
  | 6, 0, 1 => 0x40800070f106040818170d0c604080200070e604080717200c61f0802071e0560802070f1d0c604030200070f609080200070f61c0802070f0c604081b07050c6040802070f1a619080207050c60802070e130c604081800071760408020f0d0c60402070f160c6
  | 6, 0, 2 => 0x280802070f0c6090302070f0c6270802070f0c6080200070f1360403020f0d0c6260802072505624082307050c622080207210560908020f0d0c6
  | 7, 0, 0 => 0x4350802050d0c7040207052a340c704083307052f0c70412080207053270408310207050c70430080200070570412080200070f70408050d102f0c729090802072b0c704082e0705100c704080200072a2b704120802052d0c7082c0207052a0c709120802072b0c7040b02052a0d0c729080207051d0c7
  | 7, 0, 1 => 0x80207053d130c7043c08022b0d0c704083b02070f0c704080201070f0c70802072b2f130c729090802050d0c724083a07052f0c7040b020a07050c70408070539100c70429080007051070438080207050c704370802072b0c7043608072a100c71208072b10130c70429080200070f709120802050d0c7
  | 7, 0, 2 => 0x4080200070f608022e0705130c7040802050f0d0c704470802070f0c74612080200070571208050d10130c745040802070f0c744120802430d0c704420802072b0c70408070510410c70412080717400c700040802070f0c604120207053f0c704083e1807050c7120b020705130c709080207052a0c7
  | 7, 0, 3 => 0x29080200070513704080200072a177040802072a4d0c7360802072a130c709080207050f0c74c040802070f0c70412083b0007177043c080705100c74c260802000705704124b020007057040802050d4a0c70807052a10130c70412080207250570412080205490d70408480705100c70802050d2f130c7
  | 7, 0, 4 => 0x455080207050c70408020705540c70412085302000570408022a2b0d0c70452080207050c70802070541130c70408180705100c704510802070f0c70408070510500c70408020705142f704083e02070f0c7040802074f3d0c704081802070f0c704120807051410704084e0705100c70802070539130c7
  | 7, 0, 5 => 0x4120b0200070570408020007053d704290802074f0c704290b0207050c7040b07052a100c70408020a00052a704080200072b2f7041208020f0d0c7082c0207052f0c70848020705130c704120802074f0c704080207053d0c704120800072b1070458080705100c7041208025707567042908072b100c7
  | 7, 0, 6 => 0x818600207050c704120802055f0d704125e02000705704120833000705704120802075d05709120802070f0c704125c0207050c7120802070514137084e020705130c704080207055b0c7042908050d100c75a12080200070570422080200070573c08020705130c7042908020f0d0c70408590207050c7
  | 7, 0, 7 => 0x412080207056270436080200072a70004081807170c6043c08072b100c712080200072b1375808020705130c72412083a0007057290802072b130c7000408020f0d0c609080207052f0c704086107053d0c704080007052a10746120802050d0c729090802070f0c70818020705130c704124b02072b0c7
  | 7, 0, 8 => 0x408022a170d0c704290302070f0c704126802000705704080200070541700090802070f0c667040802070f0c7040807050f100c70412083b170d0c70408020705660c74c260802050d0c704124b02050d0c704080265070f0c70b0207052a130c70464080207050c7041208026307057040802000705397
  | 7, 0, 9 => 0x8020007052a137041208026c07057040b180207050c7042908020706057040802072b3d0c70429086100070570408480200070572404081807050c7044b0207052a0c708600207052a0c7041208020706057046b080200070576a1208020721057080705102f130c704690802071e057290802050d130c7
  | 7, 0, 10 => 0x408180207050c704084e02000705704290802070514704120833072b0c70412020705720c70408022b0d2f0c71208020705710c70429080207700c7046f0802070f0c700040302070f0c604120802076e0573c0802072b130c70408026d0007057043c080200070570412082b0d100c70408000705104a7
  | 7, 0, 11 => 0x1208020743760c70458080200070570429080200072b7041208070f100c712082c0200070570412080275000572412083a072b0c70408180200070570458083307050c7080207050f130c70408072a2b100c704120b02050d0c704290802070e0c70408020705740c7040802050d3d0c70412080705730c7
  | 7, 0, 12 => 0x2412083a050d0c704080207051a3d704084807053d0c700040802070e0c60408027a07050c7120802790007057040b020007052a77812080207050c70408052a0d100c7042908070f100c709080207053d0c70412020705340c704126802070514704125e02050d0c777040802070f0c704120833050d0c7
  | 7, 0, 13 => 0x408070f100c60412080207051a767124b0207050c70802072a2b130c724083a07052a0c70412087c000705704127b0207050c71f120802000705704080205390d0c70408000705102f70408230207050c7043608022a0d0c704083307052a0c7046b0802072b0c71c080207053d0c71208022b0d130c7
  | 7, 0, 14 => 0x290802070f130c704290861050d0c704084802050d0c704120802072b147043c080200072b7041208026c75057290908020007057120802070f130c71c29080207050c70429080207051a7046b0802050d0c70408072b104a0c7040802050d410c70912080200070570435080200070571c12080207050c7
  | 7, 0, 15 => 0x8020007052f13712082c02072b0c704290802077e0c70408020007050f70429030207050c7043c0802050d0c7047f080207050c71208000705101370408050d104a0c7441208020007437044b0207052f0c704081802072b0c704120802077e0c70802052a0d130c7082c4e0207050c70412080207057d7
  | 7, 1, 0 => 0x40802070f3d0c70408072b102f0c7042908022b0d0c712082c02050d0c704080207052a1470412850207050c70412088407050c70412830207050c70429080207820c704120881078005704081802050d0c7000802070f130c60408020007054a7046f0b0207050c70408020705200c704084e02050d0c7
  | 7, 1, 1 => 0x44040802070f0c76712083307050c704120b0705100c704080705103d0c72608020705860c7041208020a0005712080207051d0c704580802050d0c7
  | 8, 0, 0 => 0x8a0412080207050c80004290802070f0c704120802000705568041208020a07050c804080207052f890c8441208020705130c804083b0207052f0c804080207052a100c80004120802070f0c76a0412080200070580412083b0705100c8244412080207050c8041208020705880c86704120802072b0c8041208870207050c804120807052b100c8
  | 8, 0, 1 => 0x40802070f0c64c0412080705100c86704080207052a0c8004612080207050c7000412080207055f70436120802050d0c8046f120802072b0c80408026507052a0c8291208020705130c8000408020007052f7041208020705760c800041208000705107000429080705100c70412260802050d0c80412080200071e05800040802052a0d0c7
  | 8, 0, 2 => 0x40802072a170c704120802072b130c804083e0207052f0c8000412083b07170c704120802570007058004c26080207050c70004124b0207050c72404120802072b0c80412083e0705100c80412080207058d0c8041208026100070581208020705138c0c84c04080207052f0c8048b12080207050c812083b020705130c812080207052b130c8
  | 8, 0, 3 => 0x41208072b100c74c1208020705130c804120802050d130c8041208020705860c844041208020007058440429080207050c804120802050d2f0c8041208020007800582404120802050d0c80429080207053d0c8440412083307050c8046f080207052a0c81208020705138e0c8001208020007051370412080207053d0c8002908020705130c7
  | 8, 0, 4 => 0x41208020705920c800041208050d100c70408020705102f0c89104080207052a0c8042912080200070580004120b0207050c70004080207053d0c704080207052a130c812083e020705130c8041208023a000705800040802072b2f0c7041208020705400c82404080207052a0c804080207052f900c80412088f0207050c804120807052a100c8
  | 8, 0, 5 => 0x408020a07052a0c800040807052a100c7041208650705100c804120802000705148046b12080207050c80412083b0200070580004125e0207050c7000412083307050c70429083b0207050c800040802050d2f0c7940412080207050c8041208020007052b8000408022e07050c7041208530207050c80429080207052b0c8930412080207050c8
  | 8, 0, 6 => 0x960412080207050c8043612080705100c80412080705104a0c86704080207052f0c8000408020705390c7000429080200070570412080261050d0c8044729080207050c80004360802072a0c712080207052a130c800120802072b130c7670412080705100c8002412083a07050c7041208950207050c80408026507052f0c8044712080207050c8
  | 8, 0, 7 => 0x45112080207050c8000429086107050c7000408480207050c704120881020007058046f12080705100c8041208023a072b0c8041208180207050c84c04120802000705804120802000705438440458080207050c84c0429080207050c800046b080207050c70412080200072105800120802050d130c7000408020705410c74404120802072b0c8
  | 8, 0, 8 => 0x412083b02072b0c80004084e0207050c7361208020705130c8041208023a050d0c8671208020705130c800043c080207050c704083b4e0207050c80004080705104a0c7045129080207050c8046912080200070584404120802050d0c800080207052a130c70429083e0207050c8046f080207052f0c8120802650705130c80429120802072b0c8
  | 8, 0, 9 => 0x412080200072b7000458080207050c704120802052b0d0c80004290802072b0c70012082c0207050c704080207052f130c8000412080275050c70408023a07052a0c8000408180207050c712083b2c0207050c82404080207052f0c80412080705102f0c80429120802050d0c8041208020007051784404080207052a0c800041208020705147
  | 8, 0, 10 => 0x12080207052f130c8041208027507050c80004080705102f0c70004290802050d0c7040802652e07050c84c04120802072b0c804083b0207052a0c80412080200070510800040b0207052a0c7041208020705980c8290912080207050c8041208029707050c80412083b02050d0c8041208020007052a86f1208020705130c80429080207052a0c8
  | 8, 0, 11 => 0x4361208020007058042936080207050c800043c0802072b0c7002909080207050c7670429080207050c84c04120802050d0c80412080205430d0c804122608020007058000408020007052a70412083e0265050c80429080207050f0c8000912080207050c7000435080207050c7042908026507050c8049912080207050c80412083e02072b0c8
  | 8, 0, 12 => 0x440412080705100c804296f080207050c80004120802070549704083e0207052a0c80412080205170d0c8671208023a07050c80408180207052a0c800080207052f130c70004080207050f0c70412080705109b0c8001208070510130c74c04080207052a0c8674412080207050c89a0412080207050c8004412080207430c704120802072b4d0c8
  | 8, 0, 13 => 0x910412080207050c804120802050d100c80429080207052f0c80412080265072b0c824041208020007058770429080207050c8042912080705100c80408023a07052f0c804120802072b9c0c8770412080207050c804120802052a0d0c80429120802070f0c800041208022b0d0c74404080207052f0c804120802072b100c80004080207054a0c7
  | 8, 0, 14 => 0x412080200070513800040802072a2b0c7041208020007052f8
  | 9, 0, 0 => 0x4120802072b0c7041208020705170c80412083e0207050c84c0412080207050c8041208020705430c800041208020007057000429080207050c70412083b0207050c80412080207052b0c8042912080207050c8041208023a07050c8440412080207050c8001208020705130c7041208026107050c80004080207052f0c7000412080705100c7
  | 9, 0, 1 => 0x41208020705130c80412080207052f0c8240412080207050c8046f12080207050c8043612080207050c8670412080207050c8041226080207050c80004080207052a0c7041208026507050c80004120802050d0c7041208020705100c80412080207052a0c8
  | 10, 0, 0 => 0x412080207050c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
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
  | 0, 0 => 0x5c2fc2b991f3c52e46be43ec67deffd57ffffe7ebd6ec1aa53ee61d425e7314acf17b2933c79be37dc7dfffffc2420480fffffff88810100f5ffb7dbffb7ff9bfe7dff7ffeff8a515f3e3a7c9e74e9cae4f0b9e57deff3fbdff7f7bf7efffffffffffffffffffffffd6ec7be53ee67de
  | 0, 1 => 0x25c5314ace16b2933869be37d875da3aceb531e94d6cc79641c8278aa3d03d466e0c3ad1b941bc139821fffffffffffff840810010020000f5fea7dbffa36f9bfe357f7ffe9a7dafe3fbd5f3e7bf56bf7fffe7deffd57c2420480ffff9eb88810100f0fa87d13fa14f88fe147f483e8a
  | 0, 2 => 0x41110a0a1492102848a43098650a0048240048006401820080010025e7329110a042933c79c949228200000000000002913841ac119821000003dbdfb7f0000000777efeffff8427ffc4022fff10217fffc0105049918b0a94d3182a4ca5389a6775aea0c1c583618b16351b0f461a
  | 0, 3 => 0xfffffc2420480fffd7bf08810100ff8427ffc4022d6e002053ee4010000003dbde36b0000000777ef8f5fffffc2421c94fffffff8881070a8a2a873e01814e74061464f0860afffffffffffff84087141002060aff8424241bb5dfff102108813eefafd57f7efe7ebef7f9ebfef7f9f5
  | 0, 4 => 0xfffffc2420480fffffff88810100ff84242400000fff102108810000ffffffffe44a2d6ec7be53ee4110ffffff3e3a7c9fffffffecf1b9e5afd57d6ee44a2ef7f9ebbeb7c110ff8427ffc4022fff10215bef4010fffffc2420480d6ec7be00800100502a80810181410806140108060a
  | 0, 5 => 0x7bd8003bfdd000efde80003fef7d8423fbc40227bf10217fffc010a3902c44640828c1910118030000aff77c2420480ef7fdfb88810100da18ceb530e84d6cc38641c823822584214ac402229310213e37c010ffd57ffffe7ebffff9ebfffff9f5fff77c2420480ffffdfb88810100
  | 0, 6 => 0xff9cefffe44a2fffd3a77fffc110ffe737ffcf17bfff3c79ffffdc7dffc537ffce16bfff3869ffffd8750a015824005c906401ca808001658a515d2e2a5c9e74e9caa4b09965fffffffffffff840810010023eefffd57ffffe7ebffff9ebfffff9f5ffd57ffffe7ebfffd1ab7fffe1d4
  | 0, 7 => 0xf046824c04a206701a300874110de7fdfbfbbffdf7eeffee7fcffff002a80000181400006140000060aff9ceffff4ea6fffd3a77fffe392aff77f7eff7fbef7fdfbfef7fdfd8a515c2420480e74e9ca80800100da7bdeb53bfddd6cefdec1c83fefff8ca7ffc4826fff12257fffc212
  | 0, 8 => 0xfffffffffffffffffffffffffffffffffd2e2a5c9fffffffacb19965fffffd6eee5ebfffffffbeb7d975fffffd6eef5fbfffffffbeb7dd7d25e73000000002933c7988010000ff946ffff46a2fffd1a37fffe190006310000b1590002c5880001c6d5008808100804108020401080202
  | 0, 9 => 0x25efb14acf97f2933e7dbe37de7faf84277ec4022ef710217ef7c0108a104e3430680c64c18240c02180ffffffffe44a2fffffffffffc110fafbdff53fe94ffcffdeffc83f8a758420c1c402218b10211b0f4010fffffffffffffad3bd79980300008a7bdf3e3bfdde74efdee4f0bfef
  | 0, 10 => 0xffffffffffffffffffffffffffff25e7314acf17b00204381226445cffd57f7efe7ebffff9ebfef7f9f5007358003b7d9000edda80003dedde7fdebdb1fbcf7eeffec3ec67deff942fffe40a2fff91217fffc010fff77fffff7fbffffdfbfffffdfd25842040c402208310211a074010
  | 0, 11 => 0xfffffffffffffa50a948b4329865f0fb97db3fb5df98fe5cff78beeffffffd6eef5fbd6ec7be12a6455cf2fa8fd53fa94fc8ff147f483e8a002a80001bb5d000061400003eeffffffd6eef5fbfffffff9aa7455c8a735f3e3b7d9e74eddae4f0bdedff84256ec4022fff10213eb7c010
  | 0, 12 => 0xfffffebdb1fbcfffffffcbed67de007bd8002b5d9000efde80001d6d7deff3fbdff7f7bf7effffffffffffd57d6eee5ebffff9ebbeb7d975ffffffffffffffffffffdbef67defffffffffffff9488304110a02028a00073e00000e74000064f08000afd57c2420480ef7f9eb88810100
  | 0, 13 => 0xffafe7ffd5f3efff56bf7fffe7deaff77f7eff7fbc66c5ba52e665dcff8427ffc4022fff10217fffc010ffffffffffffff7eeffef7feffffffd57fffe44a2ffff9ebffffc110ffffffffffffffffffffdbef67deffffffffffffffffd7bf7fffe7def0fa87d13fa14f99fe55ff59beab
  | 0, 14 => 0xfffffffffe7ebffffffffffff9f50000029110a040000000414822825c6fd3bb9bf7d73e6efee7fcffff006bd0001bf5d0006ede80003fef75aea040c503218b16351a0744180504200ac016b00300210037c0750000035adf37b00000007676fcfd25e7314acf17b2933c79be37dc7d
  | 0, 15 => 0xff8427ffd4a26fff10217fffe292da104eb530680d6cc18241c82180fffffffffffff8408100514a22828a515f3e3a7c9e74e9cae4f0b9e5f0fa9fd13fad5f88ff54ff483eab7dc573fbde76b7bf78ebfffff9f5fffffc2420480fffffff88810100fffffca520c84fffffff89890302
  | 1, 0 => 0xaff77d6eef5fbef7fdfbbeb7dd7d000000001bb5d000000000003eeff1faa7d17fa16f89fe157f4b3e8a8a515fbf3afcde74e9cae5f8bbe7f0fa87d37fa57f88fe147f5abeab25e7314ace16b2933c79be37d875ffffffffffffff7eeffef7feffff8a515f3e3a7c9c64c18a40e021c4
  | 1, 1 => 0xffffffffffffffffffffffffffff000003dbc40220000000777ec010000001424e0430000000341298210000014acf17b00000003636dc7dffafe6bd91f3cfff56bf4bed67deffffffffffffffffffffffffffff007bd80020480000efde80000100005018002a0c1000a94080001821
  | 1, 2 => 0x7deff2b991f3c7bf7effcbed67deffffff7eff7fbffffffffef7fdfdde2fc7bf91f3cf7e46be67fce7defffffffff5fbefffffffffffe7deffffffffef5fbfffffffffffdd7d2180204044002081100118030000fffffd6ee44a2fffffffbeb7c110005158003a7c9000e9ca800039e5
  | 1, 3 => 0xda18cc2420480d6cc3860080010025a62040c503208314311a074418ffffffbfbbffdfffffffeffdffffffeff7ffdff7ffff7effffffffff82100c0420080840810000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c07c0398073c00e003e00ec01deff0007fff87c000e000000ec01c000e730000703b0001c399e03cc1dfffff80000000fffffff80000000e0f807c03f800f80fe007f03fe000000073e387c0e70e1c060f031e01c07c0398073c00e003e1eefc1defffffffffffff00e003e00ec01de
  | 0, 1 => 0x1e03c000ffffffffffffffffffffe1fc3fffe3f83fc67f8c3ff1ffc1ff13fe21fffffffffffff000000000000000e0f807c03f800f80fe007f03fe001c07c0398073c00e003e1eefc1deff00000000000fffe1c000000000e0f807c03f800f80fe007f003e00
  | 0, 2 => 0x1f07f83fc07ff07f01ff80fc01ff00e737fff8fc40001c39e1fc33e20000000000000ff1ffc1ff13fe21000007fffffff00000007fffffffff0007ffc0000fff00007fffc000ff18c8c1c080418f0206010c0202fffff8c1c783f18f1e3f9f0fce1f
  | 0, 3 => 0xfffff80000000fff003e00000000ff0007ffc000000e000000ec0000000007fff87c000000007ffff1e0fffff8000783ffffffff80000e1f00ffff3e0783fe701e3fe0f00e1ffffffffffffff0001e3f80000e1fff0000003fffffff000000003fff0000073e387c0e70e1c07ef3f1e0
  | 0, 4 => 0xff07c00000000fffe1fe00000000ff00000000000fff000000000000ffffffffc000000e003e00ec0000ffffff3e387c0fffffffe0f031e00000000000000e70e1c01e03c000ff0007ffc0000fff000000ec0000fffff8000000000e003e00000000fffff8c1c783f18f1e3f810c0e1f
  | 0, 5 => 0xfff8003ffff000ffff80003fff1c0000398000000e00001eefc000e3f83fc67f8c3ff1ffc1ff13fe2100e7300000000e70fdf980000000ff18cffff8fc4fffe3c661fc33e2000000000000000000001e03c000ff0007fff87c0fffe1c07ffff1e0ffe7300000000ffffdf980000000
  | 0, 6 => 0xff18cfffc0000fffe3c67fffc000ffe737ffc703bfff1c39ffffcc1dff0007ffc0000fff00007fffc0001f07f83fc07ff07f01ff80fc01ff0000000000000e70e1c000000000fffffffffffff000000000003fff1c00073fb87c0e7ee1c07efff1e0ff0007fff87c0fff00007fffc1c0
  | 0, 7 => 0x1f07f83fc07ff07f01ff80ffc1ff1c07c73fb87fce7ee1fe60fc31fe00fff8000783f0001e3f80000e1fff18cffff8fc4fffe3c67ffff3e200e7373e3f7fbe70fdf9fef3fdfd0000000000000e70e1c000000000ffffffffffffffffffffe1fc3fffff18cfffc0804fff02067fffc202
  | 0, 8 => 0xff07c7fff87fcfffe1fe7ffff1fefffff80000000fffffff80000000fffff80000000fffffff9e03c000fffff8000703bfffffff9e03cc1d00e73000000000001c3980000000ff0007fff87c0fffe1c07ffff1e000e730000703b0001c3980000c1dff18c8c1c080418f0206010c0202
  | 0, 9 => 0xfff8000783f0001e3f9e03ce1f0000073e00000e7000007ef3c0000000073e387c0e70e1c060f031e0ffffffffc0000fffffffffffc000e0f807c03f800ff0ffc07f003e00ff0000c1c000018f00001f0fc000fffffffffffff0001c398000000000ffff3e3ffffe70ffffe0f03fff
  | 0, 10 => 0xfffffffffffff00e1c3f9eefcddf00e730000703b00000380000001cff00073e387c0fffe1c07ef3f1e000e730003f7fb000fdf980003dfd1c07c0398073ce7ee1fe00ec01deff180ffff88c0fffe3c07ffff220ffe737ffff7fbffffdf9fffffdfd000000000000000000001e03c000
  | 0, 11 => 0xfffffffffffff000000000000000e0f807c03f800f80fe007f003e00fffff8000703b00e003e0000001ce3f80fc67f8c0ff1ffc07f103e2000fff8003ffff0001e3f80003ffffffff8000703bfffffff8000001c00e7373e3f7fbe70fdf9e0f03dfdff00000000000fff00001e03c000
  | 0, 12 => 0xfffff8398073cfffffff80ec01de00fff8000703b000ffff80000c1d1ce7f0398773f00e1c3f9eefcddfff00000000000fffe1c01e03c000fffffffffffff00e1c3f80ec01defffffffffffff18f0206010c02020000073e00000e70000060f000000000000000000e70e1c000000000
  | 0, 13 => 0xff07c7ffc073cfff003e7fffc1de00e7373e3f7fb000003800e001dcff0007ffc000000e00001eefc000fffffffffffff00e003e00ec01deff0007ffc0000fffe1c07fffc000ffffffffffffffffffff80ec01deffffffffffffffff003e7fffc1dee0f807c03f800ff1ffc1ff13fe21
  | 0, 14 => 0xfffffffff87c0ffffffffffff1e0000007fff8fc4000000061fc33e21c07c0398073c00e003e00ec01de00e7f0000773f0001c3f80000ddffffff8000703b18f1e3f9e03cc1d1f07f83fc07ff00f003f80ffc1ff0000073e3f7fb00000007ef3fdfd000700000003800000381e03c01c
  | 0, 15 => 0xff0007fff8fc4fff00007ffff3e2ff0007fff87c0fffe1c061fc31e0fffffffffffff000000061fc33e20000073e387c0000000000e001c0e0f83fc03f8c3f80ffc1ff003e211c0000398070000e00001eefc1c0fffff8000000000e1c3f80000000fffff8c1c0804fffffff810c0202
  | 1, 0 => 0xe730000703be70fdf99e03cc1d000000003ffff000000000003fffe3f83fc07f803f81fe01ff03fe01000007fff8fc4e70e1c061fc33e2e0f807c67f8c3f80fe007f13fe2100e73000000000001c399e03c000fffffffffffffe7ee1fe60fc31fe0000073e387c0000000000e001c0
  | 1, 1 => 0x1ce7f73fbf7ffe7efdfffefffdff000007ffc000000000007fffc000000007c67f8c300000007f13fe21000000000703b00000001e03cc1dff07c0398073cfff003e00ec01defffff8398773ffffffff9eefcddf00fff80000000000ffff8000000000f838003f8c3000ffc180003e21
  | 1, 2 => 0x1ce7f0398073c00e1c3f80ec01deffffff3e3f7fbffffffffef3fdfd1c07c73f8073ce7e003e60fc01deffffffffc073cfffffffffffc1deffffffffc703bfffffffffffcc1de3f838c0478031811e019f03ce01fffff80000000fffffff9e03c00000000000387c0000e1c0000031e0
  | 1, 3 => 0xff18c80000000fffe3c60000000000e730000703b0001c399e03cc1dffffff3fb87fcfffffffe0fc31feffe7f7ffc773ffff1c3fffffcddfe3180fc6788c0ff1e3c061103220
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 157 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 157 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 157 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 157 then wireAt i else 0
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
  | 4 => 1
  | 5 => 18
  | 6 => 170
  | 7 => 661
  | 8 => 651
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x18148011
  | 5, 0 => 0xf478c0b1eda1a61feb8a2949c2df6600bf3dcc70b182f2b2a52a59668ba5969a7cd57cb25da6acf0565a0a9c3afe25513010c5b02a8435822972223e1ba31d9d1282bca90617c336
  | 6, 0 => 0x6a1558be69c2527468349a2467b7acc966918c73635128685da6acf05b43fde75aac30535a21a59b590655c5568463df4ea2778b4c9f24c04c53fd8e47515e29452bf0cf44e6953944b9ac564469df1243772f9642fadee441e9ba9a416e67dd40ea15ef4083dbf93be1d7af3b0e992938fbefe136a2ccfd363fbe07355aa8c033f748cc33b5749132ac164f328a7a5d2e7a58412770ff5624a0bb82249c52f92472227b240a94df229ce96f21ae4c14207a22ed1e63345d1b6659b8181f224517a3c0101775656315e60cb21528b8571501f759126403f0124e734c103ab4600edb20680a27303808450613081797d9063fe61605d662de057a06c800c00821
  | 6, 1 => 0xc288ca49c23cfb50c1f9e8f2becf70bbbc4434dabb44363cbae28d33b9315504b8cb1a35b8726216b739dedeb6aa45c3b32ef2cdafb04824ad5902b2ad3110adac462260a9f89441a8831967a723a4fba6fe36dea4635603a1e32bf29d65176f9d1565189ce360d09cadd77c9c26b9d49ac481c899c0c15399afb7e5980231a297f1d75490f0252d903613358fe9a1b08fb141c78df329bd8dcea7c18b43d5d888725104878aed588515164c82b732af825afbdb801b52577ffba2ac7c799b657c3c22f679a4d3537940835d784e683d78284e1878090ca7771694cd75f2d4717385650870c06fda7058d8106f044f1d6e8326266d2ae2336c2c309b6a2d31dd
  | 6, 2 => 0xfeac8498fea7d0f7fd34e2f0fc91b888faa16b6bf4fcef41f3b2aff9f14fab0df0dd6694ef65c741ed8bfda7eba9d90ce3710665e2557a81e1aaed83e171c6e0e1139e99e0d7dcc1dd86628cdb1c3e8cdada999adaa85bf8d9a02c27d5549decd5369fb8d43d082dd24f8505d1f8ac81d1e1d0f2d09b6e9dcddee5d9cce338c1cc696116cbe55269cb144ec2cae6e088ca1f625ac7c0c772c64f9e3ec5110052c311b70ac2e094df
  | 7, 0 => 0x199cc2f11990eb4719753a06190ee44f190a30ae18fe243518c6294d188cd18918078bb21720c06616e3a48f16d7a8f5160df78615f0bb39140e2ab2131f3c5f12e2719812e1fd8912942db3127d755212373fbc120d0f3e11e6f51911d847cc113b996a10ffd792100a26c5100573240faae4700f584f640e470e660e204cb00e1cd3b40e150fb00dfd01ca0df9f58d0d0c48db0cfefdb80c6a32600c51f0e90c50b1400c2bd6c40bfe21200b750a1e0b02946b09380fd408c504a107ef03c0074f5184064302cb05105226050bab1304f72e16040341580401d62d03ba32d90380f975032e979302c3a51a02a3fdd30284d8230220a75201669038012077fe
  | 7, 1 => 0x2fa9b2a62f6457102ed47f692ecfcbc82e1ec8bc2df7d7e62dd621082d7d76812d440e102cc663a72c76e7bc2c5edd722b7caa832b375d392ae853a42adaad522aaf75172a9d14172a23fecf2a23a6d42a1f190429fc97fd29ad40bd297cc47229689b0728a985ec28992fa0289837d227ba9d56265f998625aa78f025302d0b252927ba252288e0250c0ae5244f18fe23daaaca23c29ce423c1a61d23981680231151c222ee679722adba452279f79021af3d442198568d2192358f2174f911215878e420ed1b2620858d8a1fe298bf1fdc667f1ed7b4ba1ebb6f221c463f541c39af881be6bb131bd7173a1b84d2651b72da101b42bc141b0dfab41a8af6b4
  | 7, 2 => 0x501468924f471f9e4e8b8b504e2db7b74d34ddb04d31d6ba4cafc42b4b4199b34b2aacde49dd75b748471d1648006f2a47690df246fc427945867b5e45553f884529f22a44d03bf444788cd5446036eb444e822343b0b28343280972428bfec140f555e2407b7d1c4062af31404389863fc732ad3f2839c23f0e92023e6d04713e02b9c43dab0aa53c2659cd3c1464d73c10abcb3acbca7e3a87e91e39c52856383f92aa38095fd837f2229037b07ae836fe33763648cb9a3631ff3c35a6f5cd35a20199357b20a1347febe23362da7f330bee4132d18c01328181fc31e6098c311b826930e893b330be6335309849103095cba7305d900f3056d599304c1ebc
  | 7, 3 => 0x6b14ffd26ad88d516aae5cd36aa8df516a8842ae6a46cf3769f2edaa69d70fb968e1bd6368d0b5576810395f67fb20c567daed8f67a1f8e9677801c766cac7ce66b65d45663fb13b64e7d4c564ba5b5864b18190649f6eb564858222641bf16463e0daa363ac0218638c302e63794d0763780e6f636d9f166237f40361b3bde0601628c4601075de5f8fb3395f722f0b5ef6633b5e5433055e1dd2775dc860775db19fbb5cac0dc75bade26c5b6f40065b64f2af5b2b97465af539555ae63bb05a25d20559b50b9858af0056571c0e9655e5f96d55d730b6543eab3953e2c52952effc0552b42f4851e17e2651d646e551d60f3151052cb450dea83750d5c995
  | 7, 4 => 0x856ed5b285325e86848f91948406884283d8973a83d55b4e8389776d8362d5878278ac33823ec0d7821e120781ba4da881b67a3d81ae02be814ad3818092465d805cd3f87fc08fd97f7740317f3c6f217e9e284e7e0554697deb321a7d89d2c87d5f779a7d4c2e8a7d49cbba7c7bf85f7b92d5907b8ad40a7a9b39497a62c5947a3383247951cb4878c6b4b57896601c7884ae5278090ca778073a6277911035777958fa770a5c3676ba1dcf74b692997484055273da92ed7391f80273845fd2729f80a572311bb171f9328571d572e171a14ffc719200187102087470abd6ca6f044f1d6e295eb96de910696de45cc86db63f1a6d21a20d6bf320536b7f47c8
  | 7, 5 => 0xa0775a489f5aee8e9f50cbea9e36c5729e2165459d75028f9d1992669cc06a8a9c8b70dd9c542b6c9bfd82819b02a3d69a9a9c9d9a5ced4f9a552cae9a3f7dfe9a2e09fb99cff33198c4220c98b737d697acbdb19672b879962db646961e062a95de98ca9583d78394deb1e3948a12059414d4dc9324426692857c2b9250cf1491c827d091b2561391a166d2915944d990faa97290ead7e590de16099062e7d58fe67b148f5456ba8e112fb38dcea7c18d99c5238c6793118c53eb798b9c96868b96d4848b22f7b48b22cf918abb37c78aa6196a8a49a06c89c1a697893753b28937193c88db1f0e88c55e7d888863b08750769e86c01651868e905285ad787d
  | 7, 6 => 0xbb56366ebb51ec42bb360bbaba2e9d19ba196ab6b8b7f651b89a4bd5b8814728b8783fccb85bd90bb7df36a2b7ae08a2b78847dab7782755b73af671b7103733b57b861fb55bb435b5574a31b51ba0b3b4cf5a21b4c99c6ab404ef9ab398956eb3540f91b340ce1fb3269d65b2df2d80b284230fb2451107b1f07c54b1b1756eb1a7239cb0f42113b096b845b0424f3cb023b70cafa095e0af8f6a00af8218c1af476e04ae70d47cae0b79a9ac460478ab91499aaa6898b7aa21dfdba920f00ca872fa8ea8558974a7a3524ca5d9e166a5d20994a4c3c76aa454e127a44f2b4aa3e2e748a2d4b0bba20951b7a13bc272a11191f4a0eb77cfa0e86aaba080d2e1
  | 7, 7 => 0xcf194fc1cee30d64ced50b03ceb9b6ddce8cb071cd1745c4ccd5d24dcc7d70cbcc6abd50cc591d3acc457c53cc402f60cb5f94cfcb5771e5cb50d4d3cb214f4fcb144ec2cb0b16d7cab28e00c95e316cc91bed65c8ec387fc897810bc807e7f0c7cf4429c6af9efbc6a88217c6578cafc639282cc5f615cec5d431c3c5afee9bc577fa23c5734682c56a6e10c56630fac45af3f8c435d8e7c2d18c7bc2b5d5bdc2785d4ec24a994bc1e4bbe9c18604b2c1609695c067bbb5c03d8b37c0177112c000232dbfcdab38bf9a4e5dbf2e94b3beb6a4dfbeb14a20bea24833be31eb63be1b248ebda3c48dbd52cf25bd166e26bc458ba9bc41c417bbe8538dbb679de6
  | 7, 8 => 0xe345223ee30a9fcfe2f3959fe2d2bf92e289872de262f42ce1f47ebbe182e072e123dac1e0b1fdf5e02ea024e0277a65e0016099dffcfbabdf9563e1dedfcd84dec647a0de9ad6bbddd3ac1bdcd3cf97dc9f5b07dc6e1d31dc5c48a9dc4f44b5dc4482b5dbcd6ce4db7d0487da6a7f5dda461c69da3c3f16da208f12d969bdaed9540efed94cbc7fd91e700dd7d4ee3dd7ad406bd74b9fccd7444a92d72631afd6da01e5d69e9c4fd6724d8dd666daf9d5f4d95dd5ed7c1fd544ecead40d082cd40685a5d39a9d7dd3578b1fd316e6c8d2b1e75fd284447cd231a66ad20b26c3d19c3e95d1801030d15acd80d10bf328d06dac55d02833bacfc2b188cf50811a
  | 7, 9 => 0xf982b92ff97215acf90d0fe3f8db926ff85ab196f75365fbf677990ff5ec827cf57e43cdf53cf951f4cea892f494a606f4308e1ef3b60446f3b31caef2cf690df2801299f27140c6f264f621f25bec23f2357eeef221e3c3f21d0764f181fbadf003e6a9efbd471fef8b89ffef55f40cef405a18ef27f59bef20f6efef1f004ceee22cbfeebf53bfee5af4e4ed88f429ed555438ecb0f16cec5b0c38ec383bc7eb5b6847eb2413bceb1c1147eb0a8804ea9f905bea86bbdde9f85a4fe9d2a346e9a9c4c8e97f639ee89fd68fe879c19fe825346ae761d9afe668c321e651a75de5c4e4aae549403fe4cb9d88e484369fe481c211e3ad2732e3a151c7e3564eae
  | 7, 10 => 0xffd7375effd52eb8ffb1c9c9ff9991a6ff7ee44bff7b509cff062df4fe3e28e3fdd3661cfdc0814afd0886c5fcbac1d0fcb7da38fc2cba0afb75fe50fb680d3afb3a3c78fb0edb59faa106b5fa475d2bf9ff19d6
  | 8, 0 => 0x14a557e0145fd9fd143b447a13d5d67113d47563137f559c13172ba7127e08431203cd3d12034bf411f56dd811aa665d1147512f100673931000b2540fc3b1df0f4fc88e0f0eb80d0e0815b50dcb36fc0d8a5c370d82bce40d7d6c860d552f9b0c773f860c5d09e50c106c1b0bfe0a830bec28f30ba6a8680b22bf1c0acfb7d90a944c7d0a6e173a0a39349c0a1fa6d609d68ccf09b19a3508f35af208a5a8d3089092cb0833f081072f7f9a06e0688e069910f80674480d04d926380449746d03c2c1ef03b7b653039fa6b50335e21d027dfe6f02364b0c0207384501f7827101dbcf08019a688e01203cb5011ae94c00e490f20055a50e0028e6e600274461
  | 8, 1 => 0x2ecb0af82e8161812e4d59812dbc729b2d85324f2c54b4db2b7606152adb030f2a4383fa29c14690299e18fb299a107d29652ddf2946da27290ef9ea28c93b4a285fa426281f543527b71d742770017725050bbd24ebbc022406283b2337f35b22dfbe8d22a83ace224ab559224177ba20a6b9b51f6c42e51f598dcd1f54e0291f1de2f31dedaf2f1de7d8d11cf51ab41cca14431ca315511bfa5e071b5837d81b23c1681aea0a4d1a97e4a01a42bffd1a23b7671a0542541a017ca419cec22119532120191da05119056fde18d249fc18c07ed417beeb92179e92531795e897168f19c1166637bb165c07191654d04315ecdf7b158cbb721526407d14e4c638
  | 8, 2 => 0x48729a8747aa86504729fcca4719203d460f732745ee0421455463f4454ab35b451890474464ac9d440fa074431145a4427924964273a13c426ce2424210a9cf41a5e6104127055140fbaa5140c7e70740bb7374404f1c0b404bf199402ec0493ff68f7c3f7c6ae93ed463d33e70b6583d8fa0533c5a87423c4fa66a3c45f5d13c1a0eb13b7a38d33b26574a3b0ae2ea3ac240543ab903833a93fdb638e1339038b598033898267b37839df3377bcee336c157f036b8da2f3674907336703f89362acaa035c8138a35c7c457357c9470353ad8eb351f28e734fe295634f2412832a51194321af59831cd2cc231aa0186316461b031604e14312941312eefab22
  | 8, 3 => 0x652ae40364fe0ced640b0b2163e0daa3632cf89862c0d36d623d59bb61aab76f619f9a7f617ef66c615fcb7161437d3a611f4c9560e283725fe8db155faa0f485f0070025e76f40d5e46c38d5dd1ec855d9313835d220a4f5cd9d4965c9f3be05c99a7b05b642e405b104e755ab1743c5a3189ca58afec95586cdc5d5843cc14580d2cd35709eed657071c3856e41d8b56cab36255eec6f455e4d37255ca6f1f54faa4b654e37b6a5497707f53af9a6d53a138d553064a7252f4ce405288adbf51e8ca485146eedb50a5f51e4fd860234fb656414f2f27f34f23b3f54e2b3e184d654bd94c8095824beff0934b7de2204b3b30b149f66d314999d4f848812873
  | 8, 4 => 0x7b6994847b508fd77b34b1e67b0410d47a7d51517a73dcc57a72d5957a4a86af79eed83c79eac4a4796de2c778684b4e7761408c76f5200b7635e819763302ef7610422375ae762f757c98e9757993917506df3b748f851c73f5bfea73f2d574736600f472b85b11723243b571739791716e180b71246430709f29e0706039276ffad12e6fe334a96fdeeb236fd1ee616efb5b9c6ee24f846ecbe70b6e4fad386dbc2b046db13d6a6d0b84996c9dac1a6c7230226c2af9786be59fe46bdfc9916ba28d866b6945db6b1be9d669a020e96990f250698745fb6905f1de687be4eb686b79bd67fd978d67c3833566d67f936673a3f36633c4bb65a3f96a658d4dec
  | 8, 5 => 0x971b78fa971203ed95cf9faa95beaa3695a5e402948ea47793ed392e93bd7363936e1112931eceb792e93b1e92271bc391fccd4b91efe88a916cbbed90bdf752909a114e8fd5b8278f7e85b78e6174548e2754df8dfc005e8d7d2b808d7050208cf9d90f8cf5db518ca08ee28c564a1f8bfe1f158bd5dd3d8b56f2bb8b0bc2d48867fe63878f7c00873abcfc86ef7c7886ca8c49869920c38679d8ee863e57cd8552cf1784554d618379858d8269970c8262942581a96b4a81825f1680f8674380bf2f29805cdfa18059a2527fdacc907fd0a08c7f4e6f717ed6088b7e66cd0b7e439ce07e29734e7df89e587dbe67387d7af2fe7c5139427ba151157b71e460
  | 8, 6 => 0xb3294770b2eae545b2840b19b270e6dfb24b7788b229dd29b1c03c6db1513a2ab0e519a9b0ba412eafe6373aaec60e88adb40031ad2b887fac905a35ac03c689aba72f48ab8343f3aa8f5ebaa9dcb0daa9a9d96ea9167427a850758ba7d6ccb2a7b45779a787170ba7451c10a7325707a6e179b0a6c36e48a5b90342a4219285a3bc95ada2ff08ffa2dc573ea22ad984a2059931a1f93924a17540dba1227608a0580e3aa02f27be9f859b959f7083209ea809f79e6b37349e2ebeaa9d7dd3be9d1565189c702a6a9b7d32859af4a6149ac5a49b9a6fb1559a24df759a1ae87b99e605dd99a889eb999eced899563c2998f069a0988a940b981db87e97e95e7b
  | 8, 7 => 0xc93813c2c88e04d1c8056c20c78ef939c78e6c5ac749d4ecc702c5f5c6d80480c67942e0c665ab70c6273e97c625c1e1c5ef678bc5abd254c4fea445c4c3a943c401c7bcc3c94e1ec397ce49c28895cfc2838668c24a4dcbc1c961a3c1a239bcc1a17268c15abd81c1162fb5c0b1d38bc01f313fbffa6377bf8a0a7fbec0e8aabeaa9bedbe9151c1be46a967be4546ffbd501a59bceb6dddbc493651bbe65413bbaadb1ebb73ec4ebb055daabaf6b536ba6412eaba5dd02cb9c09a2ab94a71c2b8c5c946b8a6039ab873dd03b7f3667ab7304f88b6e81122b6c6f64cb6ad522db6854cf5b5f3d32ab5416367b5408975b4c98cf1b3a73663b36f1e86b35ddc65
  | 8, 8 => 0xe2699555e1b418c1e145aa89e052c65fe04b7191dffc3c88dff6d8e6df995cf2df632782df4c7c1bdf333469ded08536dd2676c2dcdb46dbdcb51412dcae7700dc1ad322db9cc1d4db9571fcdb1f1e4fda67937eda3bba91d9ce1a0cd980a4dad9607cbed8bf007fd8a178c2d7f1c289d76b586dd7575791d7202886d5c491f4d5a17579d56e1b5dd5615f69d51ac2fbd4950c5cd40ae219d3d5ff7bd3360f72d305d437d303e22ad2ef6187d2cc32a8d220727dd170931fd12c9509d1273473d0a58c92d0a04b2cd07be750cf7e006acf539ec1cf2bfc21cf1ff9efcee4c0d7cdfdc547cd80cb62cd75390ecd087d4bcb56f0a8caea6e3dc9c5b1c5c95ae30e
  | 8, 9 => 0xfa3b72c5f9305a69f886cad6f8814b5ff8213c27f7e6f7f4f7705476f72286d7f6ba45b7f6b1a46cf50052a3f4ea3e47f4d53b27f4a87c20f3b5d1abf3b5534ff3481209f2721ab8f1551f9cf11ca230f0fd7c3cf0cb414af08bbb4af023cf4befced22eef56e089ef463ff4ee9ef714ee7f9804ee43f5cfedace6e2ed529dd5ed4cb68ced407379eca13251ec49cb77ec161bbeeba3be96eb9a0147eb6e52dfea52f08fe98519f3e955a311e815afe5e7f1d18fe7b46f4be7919837e7484ecae6c9add1e6b6c017e682d354e60659a2e5dfbd34e5b9d19ce5b3348ae59728e6e548998ee5439b84e4f1973be4ee52bee48b24f7e3e7eb29e39c45fae2b31bb3
  | 8, 10 => 0xff1600c5feb47a24fea82cddfdcbb131fcfd74c7fbd7cab9fb8c9ad2fb7f6cb6faea3f8cfad91c3efa6618c0
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6d54d50f2d292fa8ecd3d5fe9cd087d4bb777c4cfb2f317faae730745aa83b7faaa179779904481bd6aa615616992b6f763e0daa34328eb013f2081f13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe419d9378515d5932113753dcd12859ef011f2fca40ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x17455600c9400
  | 5, 0 => 0x44c00aa64a00470d83645540000000a010a4020016455300c03002aa3064a0020055264c040000000001802041e60055325003402ab0064a0070055264c040000000a010a403a015518325000c2c00aa64a0004980154c9400000bac01926010c6705543500230e62322aa0002980154c9400
  | 6, 0 => 0x18ac0192600000000000001400000006008200006601093030000000180204003001a154c00000f300849818000050085201000000000000a0000000300408004c1322a980000d81540a30000380648146000021580324c00000000000002800121540e300000000001820400700c9028c000000000000028015160109303003002a9926000004855028c0000000000000080100155013000003cc01926000000000000004000f0aa01180000d915402300001bac02126060007980324c00002aa3064980001c042541303
  | 6, 1 => 0x18020400000000000140000000600810000050085201003382aa1a600000000031041400c00aa64980000dd601093030002cc02126060015519200c0000000006208280000500852010030ac01926000000000000014002a9920518000055600c930000000001802040004980324c000000000600810015860109303000000010020200001402148040000000620828005d600c9300001ba4c0aa6000015580324c0000093006498000000500852010003cc01926000030055008c0000e02120518180000000c0104
  | 6, 2 => 0x3c2a8246000047580154c00000000060081001cc4645530000102c02126060006855324c0000e0132801818000a601093030001c2a80460000000003004080000000000008000a1540230000300c08aa6000060055324c0000000000000080000000c010200000a010a4020007980424c0c000f0aa0718000000000c010400000001802080070099300c0000c00aa6498000059154c03000003c2a8146000004855324c0000600aa40180001c0264c0300002bac02126060000000000014002a900409800010d1550c300
  | 6, 3 => 0x3808480c6060032455320c00002a932071800018560109303003382a9926000000000000014006c8aa8418000000000c0104002308c8aa60000360d9154c00002a830071800005561508300000000018820a0005980424c0c002a8b240180001d516500300000aa0d1806000030455300c0000c00aa649800001215402300002102aa12600000000031041400600aa051800018160109303000000d0aa400000018032480000c40aa8098000041600c9300003382aa02600000000030040800e01328018180000000c0104
  | 6, 4 => 0x1004ca006060047181154c0000c00aa649800005563101300001004ca00606000000020040400648aa011800005546081300003808480c6060056580424c0c002a9326018000000000c410500230c01926000075459200c0000c020a6498000000164c0200000aa2c98060000154d8204c00000f0aa6498000118600c9300003382a9026000000000300410006e3022a98000080264c0300000000d0aa40000154d9008c00002a9b005180001c032406300001802a8246000075459200c0000ce0aa6498000080264c0300
  | 6, 5 => 0x2aa3064980000d91548030000000629804000000000300410004e3022a9800011c364553000001c2a81460000000003004080000000600810015860109303
  | 7, 0 => 0xc0192400000000a0388000000192031000000000000005000000b2824060000000000014000000000000000000280e20000000011024060000000000010000010a071000000000000005000004ca00406000000003840400002120310180000000c0104000000000000a00000850288000000014071000000061509203000002a982400000011820480c00000006008100000600c9200000000000000e000018042480c0000024a89018000000000005000000000000e000011820480c0000000000028000000000005
  | 7, 1 => 0xc000000000001400001b20110000000460c9200000006c900400000000000001400000042090000000000c01040000000100202000000000001800001328010180000460c9200000000000000a000001a154800000000000002800000690920300000ac10240600000c015480000000000000480000641412030000000014202000000603880000000000000280000000000070000001212406000015820480c0000230649000000036480200000000018020800000002144040000000000030000016480203
  | 7, 2 => 0xc0192400000005500880000000000000200000000000070000005024406000010901880c0000024051000000000000007000000000000e0000000018404000030064900000003640220000000a8aa04060000100404800000001c62900000000595120300000aca1240600000000000100000000000020000000000005000008c192400000000620480c0000000000038000000000005000000000000600000c0154800000018a0510000000000000010000082992400000018032480000001b2801018000000000003
  | 7, 3 => 0xa000018032480000002b0849018000046480203000002a81c4000000000008404000000003081800000000000500000caa00400000001202880000000000000280000000000000000080102406000018032480000000aa8490000000000061010000042824400000010040480000003008490180000000000040000000000008000000000000800000aa64900000000480e2000000000000008000000002840400001b22a9000000000000005000000000000800001803248000000000000028000000000001
  | 7, 4 => 0xc00000000000180000000000028000000006101000006c01440000000000000100000000000028000000000004000008c804406000000020040400001802090000000000000040000000180208000019540080000002322a90000000000c410500000ac212406000009940080c0000000000028000000000005000006c01440000000000000100000024071000000000000007000002a824400000000003840400000040910000000000000020000000014202000000000000c0000000000010000000000006
  | 7, 5 => 0x40000000038404000000000003000000000000300000000000080000000300408000000005080800001540e200000000000000a000000000001c000002c0910180000300022000000084a10406000010950480c00000aa05100000000000000600000c02124060000000000008000000000001000000080620000000600aa40000000d8154800000000042880800000580a203000000000000600000003004000000280a0901800003141220000000c4282406000000201880c0000000000028000060055200
  | 7, 6 => 0x600000550088000000000400808000000909203000002a814400000010001880c00000000000280000000000020000064814400000000000001400000aa6410000000000000050000084aa2406000000000001400000006008200000600c9200000000100c40600000000000140000300649000000000080101000000000000400000000000180000000000028000000000000000000000000a0000000300410000030064900000004600a203000008280440000000c000880000000342a9000000060109203
  | 7, 7 => 0xc0212406000000021440400000000000200000500852010000000000008000000000001000000aa09100000000000a101000000000000a0000195200800000000000003800001540a200000000000000a000000020040400000000000080000400022030000064814400000000242480c0000000010808000060455200000002a81c4000000085324800000000000003800000000610100000000000000000000000014000018003100000000000000400000c08aa400000018032480000000000000380000600c9200
  | 7, 8 => 0x62992400000010001880c000021203101800005650020300000c02124060000180324800000000060082000000288120300000c021240600000554048000000000000010000000000002000008c900400000000000001000001302a9000000050085201000000000000a0000000000010000000c84901800006548020000000000000040000000000008000018082900000006010920300000c019240000000000000140000000000010000000000004000002a81c400000000030041000000aa011000000046480200
  | 7, 9 => 0xc82824060000000000014000021a86100000000284120000000ac21240600000000000100000000000028000015412200000000000000200000000000000000192091000000026455200000006010040000000000000100000000428808000015508200000000000000a000000000001400000000000100000300552000000080212406000000000001400000000000280000200812000000001282406000001220480c000000000002800004240a2030000000000000000010d43080000000000000280000000c0104
  | 7, 10 => 0x12a2406000000000001400000aa01100000000000000100000000000040000000000010000000000002800001540a20000000032824060000000000014000000000000000006010920300000a010a4020000055048800000000000002800000000000500000000000080000000000008000019209100000003008020000000ac212406000015920080c0000082071000000000000004000000010a2020000000000000000000000003800000000e101000000000000000000553248000000100409000000000000003
  | 7, 11 => 0xe000018042480c0000034649000000020081203000000000000a000000000001c00000040510000000000000050000080282406000008020480c000002c409018000021402200000000000000c000000000001800002a2a8101800003654820300000c021240600000020388000000000000038000000080101000000000000a000000000000400000342a900000001540e20000000c01924000000055204800000030a6490000000000000040000001014400000018042480c0000000000028000000000002
  | 7, 12 => 0xe000010054480c000018a0110000000000000050000003024406000000602880000000000000300000000000010000000100202000000000000800003108090000000265002030000000000008000000602880c00001b02090000000000000070000009082400000001a3248000000000000030000060109203000008c8aa40000000000000100000000000020000001951203000002a992400000000203880000000000000200000000021010000001024400000000000001400002120b1018000040080203
  | 7, 13 => 0x609804000000000000010000000000002800003008520000000a010a402000000000001c0000004091018000000812200000000018020400001094208000000000000008000000002101000000000000a00000991548000000000000020000062101200000000000000a0000006038800000000000001000001550d200000002a8244000000055400800000000062082800000180e20000000a028240600000c002880000001b020900000000080a2030000000180208000000030040800002302a90000000000c0100
  | 7, 14 => 0xc0000000000010000028042900800000180a20300000609804000000000000014000020a071000000000000002000000010a202000011900880c00000000000280000008122000000084a1040000000002004040000000000038000000000005000000000000e00000d91548000000000010808000000000007000000000000000000d940080c0000000000028000000000006000000d212406000001a30080000000aa64900000004140a2000000060014400000014021480400000000000300000000c0104
  | 7, 15 => 0xa00000d9008800000000c0b1018000000000005000000000000800000d920080c0000310a09018000060109203000000000000a000000000001c0000230649000000036508200000000d180400000005520080000000aa051000000001812203000000d0aa400000018042480c0000014849018000000000004000000000000e000011810480c00000300710000000000000000000000000000000000000001000000346010000000154c9200000000000000a00000000000140000300649000000060109203
  | 7, 16 => 0x8000000000001000000000000180000000000040000060024400000000205880c00001b02090000000525482030000000100202000000000000800000000000200000600c9200000000000000a000010920480c00001b284100000000181220000000c021240600000c932080000001320710000000600c920000000a010a4020000180324800000000000003800004000a203000000c01c400000010902880c000000000001800001540e20000000092124060000000018404000018a601000000060109203
  | 7, 17 => 0xc00000003004100000310a09018000060109203000000000000400000c91048000000000000028000041412200000000000000a00000c00488000000000070808000000000000000002ca00400000000000000800000006008200000000000040000000100202000018042480c00000000000100000000000030000064990400000001a40080c00001320710000000154c0200000006c804400000000000001400001b0051000000060109203000002a80440000000000000140000202801018000000000002
  | 7, 18 => 0xa00000553248000000024a090180000068552000000000000008000000000000c00001b04090000000264c0200000000000000a00001803248000000000000010000046548203000000000000400000000284040000000000028000001816203000000000c20600000000000080000014a090180000000000040000000000008000001804880c0000000000038000000000005000002a81440000000d90088000000000030808000006855200000006c01440000000593008000000302849018000036081200
  | 7, 19 => 0x600000c01548000000000000038000000002101000002c900400000018032480000002000b1018000042416203000000000000a0000099300800000030064900000000000e101000000018020800000550088000000318809000000000080101000000000000e000000232480000002128410180000600c9200000008c102400000009904880c00000004008080000000c010400000000000080000055048800000030084901800001648020000000c0192400000011952080c0000000000028000042416203
  | 7, 20 => 0x30000000000004000018042480c00000b2401000000000000008000008c804406000000000001800000000000180000600c9200000000000000c000000a54480c00000aa011000000063101200000002aa1840000000023248000000000620828000046081200000008c80440600000000000180000230051018000000000004
  | 8, 0 => 0x2000000000840c0000000010808000000012100000000000000800000000000180000000000028000000041100000000000000200000000184000000000030800000000100103000000000000a00000002004040000000000008000000000001000000000000200000000000100000000090800000000000003000000010a20200000000000040000000000030000000006103000000000000e000000000000400000000b081800000001210000000000000000000000214404000000000002800000000a100
  | 8, 1 => 0x1000000000000300000000000070000000180200000000000000800000000508000000000021000000000014206000000031440000000000308180000000411000000000212206000000004840000000008288000000000021030000000100202000000000001400000000000200000000000010000000218200000000000001000000002088000000000551000000000200206000000021440000000006488000000000161030000000212206000000021440400000000000380000000c0100
  | 8, 2 => 0xc000000000001000000002a880000000000610300000000042060000000324400000000001081800000000a1000000000000008000000000000000000002a88000000001091030000000282206000000015440000000000000280000000000070000000192200000000004840c000000082880000000000e1000000000192200000000004840c00000000000180000000000010000000218200000000000001000000000000200000000c11000000000014206000000042440c0000000000008000000000002
  | 8, 3 => 0x28a206000000001840c00000000108080000000000050000000000002000000054040c0000000608800000000101103000000008220600000000000140000000070800000000100103000000010020200000000000100000000848818000000000007000000018a20000000000000140000000000008000000041103000000000c2000000000000014000000000001000000000000100000000aa20000000000000100000000030818000000000003000000021220600000000000180000000608800000000000007
  | 8, 4 => 0x1000000008008180000000c91000000000082200000000000000c00000000000200000000021010000000014206000000032440000000000908000000000c010000000000aa200000000000840400000000000180000000161030000000200206000000010440000000008488180000000c9100000000000000a000000040440c000000060080000000000000600000000aa200000000000001400000000000280000000c0100000000018a20000000003244000000000000020000000100103
  | 8, 5 => 0xc000000000840c00000008288180000000061010000000102206000000042440c00000002a88000000001091000000000000002000000000000c00000006488000000001501030000000024200000000000840000000000000380000001051000000000000002000000000000400000000000200000000021030000000212200000000000001400000000000080000000000030000000000000000000003840000000002a88000000000121030000000192200000000000000400000002a8800000000109100
  | 8, 6 => 0x100202000000000840c000000000000800000000a100000000000000e000000000001c0000000400808000000000001000000000c200000000040040c0000000000018000000000007000000000000e00000000084000000000050818000000006101000000000000e000000000001c000000001081800000014910300000000042000000000000010000000001080000000000000400000000000000000000000010000000001081800000001210000000000aa2000000000324400000000000002800000000e100
  | 8, 7 => 0x800000000000100000000000008000000000000000000000c206000000000001800000000308000000000061000000000180200000000032440000000000000000000000161030000000014202000000000001400000000508000000000000050000000000004000000001840c0000000090818000000000000000000000000a000000005840c000000000003000000000e100000000000000a00000000184040000000a48818000000000000000000000c206000000004840c000000001080000000000a101
  | 8, 8 => 0x4200000000000001000000000000200000001001030000000004200000000030040000000000000300000000c010000000000aa200000000000000c0000000640800000000151103000000000000e000000000840c0000000000038000000002100000000000000e0000000000008000000080081800000000e100000000000c206000000002840c0000000000030000000000003000000000000800000000000100000000010800000000100103000000000000a000000005840c0000000070800000000006100
  | 8, 9 => 0x242060000000048400000000005080800000000a103000000000000200000000000000000000010800000000006100000000000000a00000004044000000000000010000000000007000000002c206000000003840400000008008180000001051000000000190200000000002840c00000000000200000000061010000000000000000000000001400000000000080000000021000000000000000000000015440000000006008000000000c91000000000004200000000000001c0000000000008000000109103
  | 8, 10 => 0x202200000000050440c00000000508180000000c0100000000000000a000000041440c0000000030800000000000005000000000000a0000000048400000000007080000000000000100000000000040000000000000000000003080000000000a101000000002420600000000000180000000010800000000085100000000001c20200000000484000000000000038000000006100000000010a206000000042040c000000001081800000000a1000000000000002000000000840c000000000003800000000e100
  | 8, 11 => 0x21a200000000042440c00000000000080000000000000000000000002000000000001c0000000000008000000085100000000000000400000003004000000000000008000000000003000000000000800000004204000000000808800000000000001000000018020000000000000180000000000028000000000005000000018020000000000000040000000000028000000000006000000000c200000000004840c0000000000030000000000005000000000000e000000042040c00000008008180000000c0100
  | 8, 12 => 0xe0000000008400000000064880000000001210000000000aa200000000001840400000004008080000000c910000000000000040000000000000000000060080000000001610300000000000020000000000010000000000003000000000000200000000aa200000000004840c0000000800818000000108100000000000000400000000000000000000000010000000016103000000001c20200000000000100000000600800000000000003000000000000800000000000100000000648800000000000006
  | 8, 13 => 0x218200000000002840c0000000800800000000012100000000000000e00000000000040000000000028000000109103000000010a202000000052040c0000000408800000000000007000000001420000000000084000000000050800000000002100000000002c2060000000000000000000000001800000000a1010000000192200000000000001c00000000000280000000021000000000014202000000002840c00000000000300000001411030000000102200000000000840c0000000a00818000000006101
  | 8, 14 => 0xa000000000000800000000508000000000c91000000000282206000000004840c000000000001800000000a10300000000000020000000000000000000000000800000000a100000000001420000000000184000000000428808000000006103000000000000a000000004840c00000000000200000001091030000000014206000000042440c000000000003000000010810000000000aa200000000000001000000000000380000000c9100000000000000a00000000000180000000070800000000000004
  | 8, 15 => 0x6000000003840400000000908180000000000020000000102206000000004840c0000000600800000000148103000000021a200000000003840400000008008000000000000010000000200206000000020440c0000000030818000000151103000000001c20000000000284000000000090800000000000001000000000000a000000002840c00000000108180000000c51000000000024206000000000001c000000000001800000000e100000000001c200000000000001000000002a8800000000109103
  | 8, 16 => 0x2000000003840400000000000200000000000010000000000006000000042440c00000004288080000000000040000000000008000000002840000000000108000000000000010000000024200000000000001c0000000000008000000105100000000000000e0000000000010000000042880000000010d100000000000000a00000004004000000000000018000000000006000000002c20600000000000040000000010818000000006100000000000000e00000000000100000000000010000000148103
  | 8, 17 => 0x1c20000000000000000000000400818000000016103000000000000a000000001840c000000007080000000000000300000000242000000000000018000000005080000000001210000000000242060000000038400000000040080000000000a1000000000192200000000005840c00000000000000000000c0100000000000000c000000002840000000000000180000000851000000000212206000000003840000000000000000000000000050000000014206000000005840c0000000050800000000000005
  | 8, 18 => 0x242060000000000004000000080081800000000000600000002122060000000008400000000005080000000000e100000000000000a0000000200400000000040880000000000000200000000aa200000000000840c0000000050818000000002101000000000000c000000005840c00000000000080000000000020000000000002000000020040000000000508000000001091030000000000006000000054440c0000000a0081800000000e1000000000014200000000000000c0000000000000000000012100
  | 8, 19 => 0xc20600000000000000000000800818000000000002000000000000c0000000048400000000009080000000000a10000000000000000000000300400000000003080000000000e100000000000000a00000000084000000000000008000000000004000000000000200000000000140000000070800000000000001000000000000a000000000000c00000000000280000000021010000000000008000000000000800000004288180000000c8100000000000000a000000000000c00000006008000000000c5100
  | 8, 20 => 0x2840c00000000000100000000121000000000000002000000051440c00000000b08180000000121000000000100206000000000001c0000000000008000000000006
  | 9, 0 => 0x2000000000000c00000000000000000000000030000000000006000000000000400000000000000000000000010000000000000000000000000c00000000000080000000000030000000000000000000000000c00000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000006000000000000000000000000180000000000000000000000000000000000000c0000000000018000000000000
  | 9, 1 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 7 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 5 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 8 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 9 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 41 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 41 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 280 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
private theorem z8_224 : ∀ i, 224 ≤ i → i < 227 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 224 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 227 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224))))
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

def target (x : Fin 7 → Bool) : Bool := (1355251521092934020287677558022411103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [15, 14]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95531__k11_aux

theorem PEqualNP.Outside.V_meta_95531__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355251521092934020287677558022411103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355251521092934020287677558022411103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95531__k11_aux.upper, PEqualNP.Outside.V_meta_95531__k11_aux.lower⟩
