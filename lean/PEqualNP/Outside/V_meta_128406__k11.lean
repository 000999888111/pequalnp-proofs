import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128406__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xdd33dd33dd33dd33dd33dd33dd33dd33dd33dd33dd33dd33dd33dd33dd33dd33
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x3b3b3b3b333333333b3b3b3b333333333b3b3b3b333333333b3b3b3b33333333
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffbbffbbdd33dd33ffbbffbbdd33dd33ffbbffbbdd33dd33ffbbffbbdd33dd33
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5fff5fff55ff55ff5fff5fff55ff55ff5fff5fff55ff55ff5fff5fff55ff55ff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3f333f33ff33ff333f333f33ff33ff333f333f33ff33ff333f333f33ff33ff33
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1f3b1f3bdd33dd331f3b1f3bdd33dd331f3b1f3bdd33dd331f3b1f3bdd33dd33
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1f3f1f3bddffdd331f3f1f3bddffdd331f3f1f3bddffdd331f3f1f3bddffdd33
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (9, 1), (2, 10), (3, 11), (9, 8), (9, 11)]
def r1sG : List Nat := [2, 3, 9, 2, 3, 9, 9]
def r2sG : List Nat := [0, 1, 1, 10, 11, 8, 11]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9d9f1ef9
  | 3, 0 => 0xe66cc931767389af68659dd021e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00505f00a0a303e00c0c
  | 0, 1 => 0xe0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x480303734063405340334323
  | 4, 0, 0 => 0x4033
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x37904e4ed9321b
  | 0, 1 => 0x7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf414f8ac9ec58
  | 0, 1 => 0x5e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (3, 35), (6, 4), (7, 5), (34, 32), (34, 35), (39, 35), (38, 36), (39, 37)]
def r1sG : List Nat := [2, 3, 3, 6, 7, 34, 34, 39, 38, 39]
def r2sG : List Nat := [0, 1, 35, 4, 5, 32, 35, 35, 36, 37]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8214bd39
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000aa000000aaf0000000f0cc000000ccaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0a5b98ffe80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e4b5b18312c4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (9, 1), (2, 10), (3, 11), (3, 35), (9, 8), (9, 11), (9, 41), (34, 32), (34, 35), (34, 42)]
def r1sG : List Nat := [2, 3, 9, 2, 3, 3, 9, 9, 9, 34, 34, 34]
def r2sG : List Nat := [0, 1, 1, 10, 11, 35, 8, 11, 41, 32, 35, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 12
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf23c99dadd604af2d27c8c12bc5bab33bbba077aa65ceb927f92c8017da013c7565595674b5faed73ea4b75f0edadb01
  | 5, 0 => 0xf14aad25c26cf6d0bda03d2abaa424b4b4f5a5f5b1a546b7859934fd54429f0f4f517d914d45e48736835fef126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050000050500f0000000ff0f00000c00a0a00000a0af0f00000000f0000000f00c0c00000c0ca0800000a08
  | 0, 1 => 0xa0000000a0030300000303e0a00000e0af0c00000f0cc0000000c00e0e00000e0e80800000808e0000000e00
  | 0, 2 => 0xf0f00000505f0a00000f0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x888274888244188ee41c02f4191c64189a141b16441894941a0244184e64288244188204
  | 5, 0, 0 => 0x1c041228c41225403111c8310564518824728c4121d462091ea31048651894122806209d003090c83608245
  | 6, 0, 0 => 0x188244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe09e3be001f6e001c4e3b1f6
  | 0, 1 => 0x1c41c41f6fff000fff0321c4
  | 0, 2 => 0xe091f6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa49627fb85b6f209d8cb85b0
  | 0, 1 => 0x190347dbedf8898dbe4b0998
  | 0, 2 => 0xf69dfe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 3 => 1
  | 4 => 12
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa2c616db
  | 4, 0 => 0xfe15c82be7534393d74b50a8d5cfd886d209b671d0ea6063ba27dbcba8ff6ce39bc1ff056e7020ce4144b9063869959f
  | 5, 0 => 0xe9397943de0dcf38bc0e117bb9e75b0ca82f04c788bebc247b039cff4c77250b3869959f1ecaff54
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010000008400000a100001044000006100000000023041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xb09d61691
  | 5, 0 => 0x9249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(9, 1), (13, 5), (9, 8), (9, 41), (13, 12), (45, 37), (45, 41), (45, 44)]
def r1sG : List Nat := [9, 13, 9, 9, 13, 45, 45, 45]
def r2sG : List Nat := [1, 5, 8, 41, 12, 37, 41, 44]
def mpG : Nat := 0xff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb0bccf70
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33000000330088880000888b33300000000c0c00000c0c220000002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe0f2ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdc6be8b248
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 0), (2, 10), (6, 4), (6, 14), (46, 14), (34, 32), (34, 42), (38, 36), (46, 42), (46, 44)]
def r1sG : List Nat := [2, 2, 6, 6, 46, 34, 34, 38, 46, 46]
def r2sG : List Nat := [0, 10, 4, 14, 14, 32, 42, 36, 42, 44]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x436514b4
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000a0a00000a0a154000001540282800000000444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0e7310e43ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0a735aa015a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (9, 1), (2, 10), (3, 11), (3, 35), (6, 4), (7, 5), (13, 5), (6, 14), (7, 15), (9, 8), (9, 11), (9, 41), (13, 12), (13, 15), (46, 14), (47, 15), (34, 32), (34, 35), (34, 42), (39, 35), (38, 36), (39, 37), (45, 37), (45, 41), (46, 42), (47, 43), (45, 44), (46, 44)]
def r1sG : List Nat := [2, 3, 9, 2, 3, 3, 6, 7, 13, 6, 7, 9, 9, 9, 13, 13, 46, 47, 34, 34, 34, 39, 38, 39, 45, 45, 46, 47, 45, 46]
def r2sG : List Nat := [0, 1, 1, 10, 11, 35, 4, 5, 5, 14, 15, 8, 11, 41, 12, 15, 14, 15, 32, 35, 42, 35, 36, 37, 37, 41, 42, 43, 44, 44]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 112
  | 5 => 1372
  | 6 => 1937
  | 7 => 473
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9205b993
  | 4, 0 => 0xa50a73dda3b459dda38d4996a211f776a0236c7e9f3e2d739c2f099a9bffe60d99e225179561eb0492951bbb926865c18ed29a488aae1f5589510bea88f5665a847f12d083e74a827facc7ab7ecd67697c1108047af7320178b41c437815e8217767ff397560f9ab738e32c6738524fa6d6f1fec68da671767fc251d664e2ee064b57f6d61d396a8613828685f0832515ed2d85c5d763f725c08f4d55b9a63315702e30b569c6fbc52a06e9f4f91ccf74e9938264d43fdbf494bc5773e46383030da52c12d2d2a972cc983882ad9b20f2560f73625062dc221f603ab1f9401ad1ea127271ca029f617b07b0e1615408314a31c8e13e308cd1049e68101596504
  | 4, 1 => 0xfef83d66fddfa48ffd7c5526fb58b0cff563ec14f3dc6db3f35982adf227505ff2169cd6f02071eded7307caec160247ec0e0539ea870470ea503eccea1ed895ea1a62e9e3bdd939e16ed472dfe466a3dc64773bd7263a3fd7082956d3a968f2d3a4819cd2a105bad1b0ab8ccb976066cb04d756c8d5e915c8408a7bc82fefd5c42afeb0c3926793c36e0835c302e0b2c1db8fabc17c21e5bd024623bca5ae6dbb82fc74b5ff9185b4983617b2efdae7ae68258cab24c428a906c6eca6e2d549
  | 5, 0 => 0xa1c01eb09e91a7209acc7e3099604aa09920bfd0987ab8109319b0e08f2f45608e6211808c4963e08b2adec08774d200864cbe6080723c707982f42076000eb074e61910738026506e2a37c06a9a9c3066ee75b065a0f650647f77306452ccc0631bf7005acef89058059820576dc48056c3ea4056b850705472bef0532cc470529ddef04cac7da04b747c40483d834044c81c004249b93041b675c041136ca03bea9f90392bd17038582d50381a5c1036e605b0327021f03127a190308aefd027d7f9d02621a6a025d60420243d8e00230fc350224d1a90215b14e01dd2b9f01aa0a15018b43c30114cbe000ef531700e5ed3d00e591e5003396c20017e452
  | 5, 1 => 0x16290ae3161540831606c83815f4019d15b193c0155678b9153a93981510fed214f33ed9144d9de21414782f13d7949a137c8d0e13652aba1356e86613288a0d13159bae12feb76b12f8586f12f6678712f13c5012eb57ac12ddcf55127983aa1265ac1711ff7ff3116c7d3f1158d59f11575bbc1118aca91082b81610828b19104da54e1049e681103ab46e101fbfe40ff111a20fa4e1410f2a8e990ecf330b0ec2d7660e6eb22c0e56ce0d0e289ea40dc608fb0dbf34970d8d743f0d869ae70d389cf40d314b4c0d23b8f40d0ff82e0cf7a48f0cf157e90ce4c7e40cd556730cd0b4200cb7c8ca0c58345e0bd7dba40b995d940b315f1e0afa06a10a350da9
  | 5, 2 => 0x22ba7db322af921b22a7a108229296572253d072224cd0b321d9d1e121746d5f215c36b82159799920ba93e72095edf2208a39da1f90ead11f724ce01f0ebb861ef72a831e8492181e32c8581dfcceaa1db14b711d16a8981c7c162b1c6c82e71c50a1dd1c499f4e1c2b71ac1bee1da61bd4781e1bc878a11b6a7a001b41a71c1b0170fd1aa6f51a1a978b311a8decfd1a7bf9501a6a35b61a3c7ed019fcdcbd19ea1ad419de6f3f19b8c9f41989afbb195790ca195782f5193d61f118fc4c1918c10cb218b6b35118b453dc18b391511861b9c9180c824617ea5f7b17b6c50c176ce33917535a9f1733b7e1172cc203171b592b16ef044916c09a5c163312ce
  | 5, 3 => 0x2f7fdbbd2f60e4182f5ae65d2f52becf2f38649c2f2ab0c82f13ed722f0602762ed820f52e98bd862e7c0cc22e5efb6b2e0cb23d2dfaa9b02dd7ae522d4662062d123d922d0d630f2cfec02a2cdedcaf2cacb99c2c4dcda32c1659ba2bb653a12b9a655d2b4a83aa2b18045b2b0367d12afcb5a42ad640852aa4fb9f2a92a6be2a53f8b92a05c55e29fd0cb629c3359c28ebc93928ba3aa62881d49d2837be2a282155ec27f4a08d27d8e2ee27a898da27972b3f27695ab7272d6c052627bda825cef41f25ab6b3c258eaf522577a32c257409fa25662fd6254092b92511afce24eb030124e5917424c9b7252492829324920c2f2444d81522f4247022bddf58
  | 5, 4 => 0x3d32c4573d13640c3d113fc73cbe12fb3c71a8673c2e994f3c1d2bb43c0f0f5a3bfe6c863b96e62e3b520c2c3aeb98dd3a8f786a3a2fbc3539e5c7f839e33da538d5173138ab2e2f387b3814382ced0a3824ea5637fa89c137b7d04637b0ce5c37886daa377acc0e375979b0373762c7370a847a36f3ffda36ec37a736b6186036ad77513684fbe9367d6d0b35d7e01a35cf6888357e763534c56a8334c2ca51348ec435344a4a50343cd15b33eec59833da6f44339ba2cd336e065532feac4832c6ee3832bb011b32b092ed326d73e0323cda943201f2cb31c3415a317acda031696005312aeca9310b11c530c44a21306871e33023fc8d2ff71c602fb03bcb
  | 5, 5 => 0x48bdf19b48979a42486b456048689c2d482141c34813ceec47f5d4c547e49d7047d590ca47bad1f347ada044478f6add47829a6b47434af8471ba7de46b6e0fa469d3b4c468b5a9a465417d64617139e45f2b44045de58f74540d57c4538582444bc8ee54492ea2a440e97b143e8c47943e323634377038c4344dae343416fd1433ccf3643093b2a4306094c429ce0874262935f41ec13f741e1173541c92f3c415af61c4131e2eb410720a94102565d40ea047b40dd7db440b64eaa40a4e10f40771087405cbf733fc1350e3fb0a4863f99a8563f922bab3f3ba1ad3f2964ed3ed12ca53e9c65223e73e5a63e4638303e2c55fa3df452293de89d2d3ddbcb6a
  | 5, 6 => 0x5464297c545a73e1545a678253a6413b537a475753541b08532ce6e3532737c052f0f37552ecdb50526e9da2522572b1520f8241520ee85051f1727351e004d851dc704851da1d30519002b551270289512699d450dd794250438364503f735b5011838e500d447f500bd8014fd788eb4fb1a4e84faf096f4f9d1d4f4f0bc1524e9810004e693e1a4e1d79144e115cd84dfaa5094df53b804d8b1edf4d4a872b4d072c984ceebcb54cde85494c90cb8c4c8293554c7db2144c0e4dc14bf878a64bc488064bb88e574b4a90644b108b224abc3ce24a7500bd4a70ee6f4a7049ab4a23e29a4a0f218a49df5239498614c54930df794904d23048ca42b848c2d1d0
  | 5, 7 => 0x603cb5f56037d9e1600f391a5feb71b55f6d08505f465b225efc603c5ec2a31d5e9d06005e495eb15e07e6b75e007cba5df9ae9d5d9cf6cf5d4fd1555c85b42d5c1222845c0fc6c85b2e24535b0c4dc35a68abec5a4c358d59ed53ba59eb338459be054959b022cc59569e335954b597585a206b584aae4d581ed4c457baf84757b67e1357af726357a28864578f98025778fbab573bf77356f652fd56e716ac56dc502856d580b456ba4207568d3d86568680a656751aa15664e9e45650935c56446cc656313fa356193cef5617b81055fabe3b55cbafb455b1e4bd559e101a55982e0b55902b13555e512755286d7155214cef55035ca654c7b53b54c728b6
  | 5, 8 => 0x6bc486266b9134b16b83e4dd6b6052396b04e6456ae2c0696a9f3d646a8cf4976a6793946a51b0296a10662769a2e962699979b6697e957d6975327c694990286935906968ea98d268c4647168b6ee916894d7e3688b6ab86887653c6875f123683176c667ec44fd66eaf36d66e98d07669faba566659929663a2c8966331a4c662ffbf765ff96ee65f6cf1c65e9dbc365d158ba65a06aee656cc0ad65294253651f7e1b64ce9d1964c0d397647c256f6428210963fbf0cc63b814a4637b4513635e5b95630dec1a62e48db2627e1a6362633e12621557b76210b74a61b2772e6178fb306164c96d6118b593611226aa60e50b5260d3644660902e89606c85b3
  | 5, 9 => 0x780acbd87801458877d058ed779fc6057734a68a772ac2037711012b76f2dfbe76db8eb776ceaabd76a7e476768f379e764aa123759b523b75839668756c5d197521af967520501c751d7c9874daa42974be26447448810d74026ad173e20dbe73d00afd73cabfdb72f4444b72e9ead672bd239872a39520728ece25725e723c72239368721339527158692c71537754710d8fe070edf83870b0f40070ad210b709753b67083e9527050732170388f026ffb1db36fae05476f5397006f26f2bf6f1727e56ed965846ec688d96ea873676e9861a06e1752de6daada666d7dd16b6d6561886cf795976c5c422d6c4ac6dd6c3f140f6c3ac7186c3365986c093b31
  | 5, 10 => 0x8472959f840416e283f0763983eadeb983d52f2883ad2b2a83a3614b8393328c83277944832077bc82291c0181fb2d7281ed501381dbe7e7819ed115817db50a8142a45280fe78ee80ddedd380a213b1806216888037d3bf80034ba77feb59477fe2d9f97f68c0de7f585bde7f0b7d317eb5d6477eb385337e96a4e47e27734f7e19022c7de314e27daa39967d6f45b97d4fdff17d315cc97d128deb7cf0d2ad7c8e3a557c88fae37c817beb7c5b43fd7c277b607bf141d47bb572857b7a95197b1bddaa7b193c827ad2567e7aa379527a8185247a7a6f627a3f12e77a2e20ec79fb011779dec43579cb5a6a791361bd78d0c53e782d4be2782617367824fccf
  | 5, 11 => 0x9204fd6d91fa42a791f0db6c9185d56a91743e49914975f59132b29f90f5ae6790cab29d90aaf6da9038f6719038d421903679c69022b8278ff6737f8ff5bdbb8f2822fb8f056c9e8f006fd78e93bfcb8e351ee78e142ad58df81aaf8de92f0b8d6613338d57508f8d0f53a98cd96a688cbeb1298cb5b8e28cb16beb8c49f3738c1586e38be19c548bd6185c8b93feaf8b91b9828b8e72528b55df608ae7255a8acd8a2e8a9c849589cb059a894520d4890b7cb688f470f788c83cf787edb94c87b0b514873074fb8716507886e87c5286dfddab86db470f86d8dca886d209bb86b0d15c862d47bd86224f2485cd6e9a852e3b1184bd6b7984a2d22a8487ea54
  | 5, 12 => 0x9c81a2d49bf670bc9bef0a589bcdf1409bc65c799b7a87309b47016d9b3134189af114359aea53839ac9f35c9ab1d1809a95bec09a94fe159a7482f39a4869ab9a43af8399eec80c99be19a09999913b9942031b98e4d8e798e14fa498d59dd998a5995d983cd00398248a7598166ad897d4220f976eff3e9756adc397146cbf9704dc9096e66e2696c9ae8d96a29e9c960d8ac595b5aa369583b58f958024aa95666bfa956420e5954fc74a952887739511dbe094fa12fd94a77eb8949fa599948a2d319420b7f8941c8343941875df940a4b3693cd489e939e0dbe938881ee9388253292f1b3f392e1cbd492b0ac7f92a697ad9298589b929767cb924aec82
  | 5, 13 => 0xa6802190a67caa98a65d8b7aa609fd7ba5ed0177a56ca09ca558c481a54802d0a51e902ba4fd0ce9a4cac60fa46c8e7aa45500dea4547158a43f33b0a42413d5a4187690a3edc583a3ae2370a3951b53a389c412a34d7977a34cbd4da336aa00a308c9a8a2cfb86ba2b2fb03a2993259a26b1706a269b11ea2699051a264d804a25c963ca24b93aba2258efca222caeda19955e3a166bda8a15a66daa15492a6a1479bfca118b884a0f6d17ea0f3b4eca04d06d0a04bc603a033f0599f461f919f3004f49f1f742d9ed08dea9eb3a0239ea93d689e3bf0e19e1ea95c9e105a449d9f81059d2dd3c19d2bec219cfed5fa9cf265ad9ce3bf1f9cd238e79c9e2033
  | 5, 14 => 0xb1987499b116977ab1115729b0fa02f9b0e501f5b0d7a25ab0bfbe3bb083eb22b0252ff3af9a3b7aaf803ad2af7714aaaf4db812aef566a7aed31d03aecc423faec2f681aea5bbfcae7afdd8ae6f0f8aae2d12eeae034a39ae024dc2ad9cdd58ad861c14acf62320acf4252dacebd891acdb020facc64348acb047c3aca1496cac8fb39cac1863eaac051725abaa9d2daba4d9f2ab2fc009ab14bfeeaaf22000aaeef32baaa49882aa99039daa85cc87aa7de9b6aa5c8adfa9a55d93a9a13de6a99e48f7a91299f1a9100b4ea8f22939a8bc0079a8534cb4a84d8cc4a835d8cba811796da7e12274a7c7bd04a7b7800ba7b6c91ba790cadfa748ae8ea73bea18
  | 5, 15 => 0xbb1a0bc8bb041220bae1c803bac32f97babc9889bab77a04ba9c4cecba7233a4ba5d50feba0aa516b9d54340b9c2035db9a93256b99cb93cb9844959b95abca0b957f477b922e1efb908d66bb8fb1555b8efa3bab8e33a68b8e2db11b8dc38a8b8d90734b8c53425b8b4bae2b887ae67b85004d0b7e5a411b7b6f338b79561c3b783c7a0b77a0ef7b766b95db755151bb70a2e66b6fff77eb6aa7c28b6033fe6b5fc7588b5f6c97db5990c84b5470e48b50df03bb50ba07db47e267eb46faa19b443ed71b42dad7db42aee88b3feca05b39e03f4b371c3aab359c544b32f3dddb3276af9b2d7ec12b262bbd8b2504c73b232b73ab1f0f8b2b1e904ddb1a659f0
  | 5, 16 => 0xc9676f4cc948e31cc8e1517fc898f477c894fa16c8696b3bc8384c2cc836b612c82fefd5c8240469c7de4789c78979f6c70b998ac70661fbc6d4304dc6c2867ac5ea423bc4eea944c49cdf90c48f1b63c396a6c0c3943823c38a0791c359c424c33a7ffbc303d07fc2fa7688c2c6cc47c2aef3b6c1daeb31c18bcd7dc16dd267c16d7651c13fc324c12c12c1c0de2131c02e0b86c011119bbfe9a7acbfd27887bfc29decbf26f85abec78bafbe672900be5d962fbe1625d8be0e805dbdf9a2aabdbbacb3bdab6befbd6a612bbd690a80bd4ce980bd31482dbd041822bcbe0081bca2d123bc9f9a49bc900f3abc71a0bdbc01c452bbdcca76bb756360bb3c75b2
  | 5, 17 => 0xd5f0538dd56ff3bbd5115c6ad4ebbf4dd4cbb65cd499e0fdd46636bcd4223522d3eda793d3d0e10fd3adf55bd38f1869d3506561d31b17e2d2ff52f5d2f24b3ad2cfb92dd2c6f146d2c5156dd27b062ad23ba001d233d03cd1fc8559d1d42950d1b03170d1a6cc5ad19e2a02d196c956d0976df1d08ca72bd07bcf03cfc32784cfaf5234cfa3faf3cf6c0b7acf69e269cf1aef04cef83ec6ce910f8ace87a5e5ce698c0ace49acb6ce4803d2ce3d01cecdff21cdcdf07810cdec38dfcda2aa0acd3ce81bcd17ee3fccfeb866ccb95bc8ccabb9c4cc4e273acbe143a8cbd2b566cbc5a8cfcb27c903cb0e42cbcafc715acaa62a69ca17eaadc9cfe914c97ba030
  | 5, 18 => 0xe156b3d4e0d24a60e0985d5fe08d96dbe043ce32e03026fae02e6213dfd62c1adfcd4ecadf686871df61e5a3df5c8766df5021f6df4974bedf3ef15bdf1c0192dee8c175dee39130deddcdd3ded293a2de6fc078de584b5addef9628dddfa3a2dddd0964ddd2db93dd5e9908dd384654dcef6bb0dcb6bbd3dc9e2203dc7d9ff5dc480755dc0fe1e1dbc02f03dbbd0833dba967f8db8b59d2db1cedf9daf7f41ddae67920dacf98e4daa4f516da463140d9be8b32d9597fe4d93346ffd91d1063d914de3ad90271a5d8c6a9a3d8b2ed7cd848c9f9d83bad45d82c6218d7e2e9ecd72e3f32d6f78f7cd68f1784d651c36dd619e711d618c8ccd60ae4c8d600d2eb
  | 5, 19 => 0xeedd7903ee75c6a0ee5071dfee48d6d0ee1f123aedd2cb2dedb6f68eed244f45ed002bcaecddf0ebec42544fec300b01ec1b2fe5ec1247cdec0735e8ebe18f8beb831a28eaff1025eae70224ea8e8f80ea41753cea16b7b1ea04c449e9d0e50ce9cf7a41e9362310e92bcb37e91ab4d7e8bd0804e8baf63be89a77e3e8999355e84c48fee80a9132e7dd90bfe77e5823e72726a2e6e60d03e6dc30a6e6d0b57be6706087e649d700e5fa6795e58edb17e586287de538673ee52414c8e4d76bd6e4ab7ef4e4636b81e43552a9e410f34be40adcf6e4048971e3adf6c0e368536ee31c1844e30b4a94e307e4e6e2ed2c07e2a139b9e25698ece177210be16ed472
  | 5, 20 => 0xf959f1a7f8d6e230f8bc8c8cf8726b74f84b4d9df849e6bff7f67745f7f50da3f7cc6e57f7cc52e5f7976b2bf7915d9ff7732ab1f74a4020f743abf9f6f63e66f6f39cd5f6955b3af6785f76f5fc0d90f592cfb6f55a367ef512e7d7f5029e3df4b71dc8f4afda0df4ab7c91f48f34b9f47c9a06f46bd841f467bb79f43e3b4af431ce2ff3f8f2e3f3e9eebff3d9eb82f3d6f90ff391bcb5f36ec1eaf33f8bfaf2e977caf2b244d4f2a86389f29c1dfaf289f3c0f257994ef238abeff20d6e29f16456d0f15d568bf15c66dcf1488858f12431cbf0e230ccf0c40833f0b981c1f09f7154f0765265f06b7e54f05e2baef016dfdcef3ddbfdef2e18d6eef91a0c
  | 5, 21 => 0xffc444e9ff5a3603ff3065b5fefba80dfed77cbffe866bbefe0c6949fde521a6fddbb57afdbc2385fd2795f5fca003c5fc679dbcfc270cbbfc177039fbf5de14fbe1dda9fb95fc7bfad96facfac44e0bfa7023d1fa5d19bcfa461263fa4332d8fa353005f9fd0b38f9e1ebd9f9a04580
  | 6, 0 => 0xa11b0e409da990109c790d609bd60210987f251097b22780946b46c08fee58c08fca0ad08d0953808bc714b08bc0d8108a8773707baffa20783968d07728795070ff61306e1bf7806a6168f06a212960681b7310641460f062f2ed106160c1305eb91c205d621c205c3e2b4058fe4650576dc48056b8507056137be054a962f053fdb7b05353e5e0514ee4f0514dc9304e60a0004cd8d0f04b4db830476169b0440721604048be203ea113f0392b8e9038afbb30327110c031928a90317c129025a0a1d024cf25e022a85e80215b14e019c759f0162288e014fc6f0011436ec00e903b900e448e4008d2738007238fe006e62e80062d54200326c1b001db1d6
  | 6, 1 => 0x11958b271176efe11165a455115fceec1158d59f115886ef1153ddcf1120911c1111d7a3110a812c10b6cbb910ae0334105f4338102112421015036d101459470ffa72b80fb99ff60fb695700fb15de10f9b120b0f92ec070f8615460f7c6e260f422e6c0f3319780ef839870edd2cae0e9f36a90e76891a0e7023560e4075420e28fd9a0e10540d0df09feb0dee37fb0de2e4dc0dbb5ba00d96cf300d8c5e220d15ac780d11beba0ca7ba850ca0a5620c8240e80c678d7c0c41349c0c3880320c1b28770bde11390bc014940bbbcef60ba350450b871e880b67ad440b37c08f0b2c56a00b05fbea0aea33540abf0dfd0a95e4cb0a5ae0680a350da90a129ff6
  | 6, 2 => 0x195bcfec19530258194aeba6194269d71936d610192fbe8e192a54c918f440f118b25ec7184a1d881845b2d317d08f5317c9782717acad22174650b4173a7eb31736ec31172f4eda171b592b16dcb762169343671678cfee1673e043166de8e6165fe773165520ef163e9e61163342c9163312ce15da11fe15b2419a15acb72715aa106a1510fed21509f55514fd410c14ef6d5d14d49efd149a1db6146cc86a143561611411d72414094a4813dcc97313bdfd7813bb62d013a479c8133d127013170dc1130e81c81304ecec12f3181e12e1a015127edd32127bf8c7126bcac912695a651265ac1712483c3f123fce6e123f239b123eef5e12391ac111f11a93
  | 6, 3 => 0x2261de9d224a02d2223807c6221b0c022208163f21f6eb2a21e5d39421cebffc21ceb0d721c80c4921c3601121a79a222185dc322168edd5210d2305209b4ff62091f630205ddc19204e291d200b598f200144091fed9efe1fbdc1041fb93f411fb9090f1f9e12291f9ac4421f973ac11f8c9b4b1f7033c91f608e4f1f57c60f1f35f3c21f1642061ee5d9171ee177821e8492181ddab7b31dc24d771d7bf64c1d6aac491d6753d01d43eef41cd3b5f21ca526cc1c7437ad1c353e581c1f2c001c139a9b1b8af34b1b24eacc1b21537c1b130ee71b0c39401aae3e671aa6f51a1aa0064d1a62c4691a2bff0419fcdcbd19ed20b919e066be197e6ec9196f1ee6
  | 6, 4 => 0x2a05c55e29f57db929ce8d8629bd076e2988f4a6298582612947dff9291274e628b930c1285649b628543e852846b1d62842b051282fbf582809ad9e27f6552627db42b22781bc142758644b2744da2127421708272ff80427256a472703474026efd9e426ed09f426b5e28d267dd7792638925825de69f025d7dc9125d550ac25cb6fc8257867b52565c534256128de255da87e2541f2a8251c6d4d25157a3825013f4b24e5917424c565e9249a15122481ed02244a99252445765f23f7e92423ee2ced23e2980523c96ad723941d5b237988c12312c33d230c7d982301f35422fa2c5b22f97e8222f1508022d0aef022cc3c7722c95e0622bc7a4a2278b91d
  | 6, 5 => 0x32510655323d745e31d6c71d31d673bf31c77a73319e1aea3169ae3c3165f221315a125c314573c9313ff6f1311d329c3102058430db267130d5e80b30a95f28309ce17b3080681730748fec307307053071178b3051f0f930378bb4302f8ce23029c4c72ffcba192f7931982f568bfa2f4c32852f15db7c2eed2ded2eb71a152e9ceab42e9663b42e8b00b22db5bf032d8c514b2d8b6c982d631f822d4c41cd2d0a824b2cde324f2cced7b12ca97c632c999f432c702c9b2c62f80d2c5399fb2c36b9672c32eeed2c2ba6c32c29638b2c2393a52bc6c4902bae174e2b7c8cba2afcb5a42adf57cb2ad312412a8e38012a7fcd882a357e642a1652222a0b91be
  | 6, 6 => 0x3b502d9f3b43e0af3b26d2b43b133f053ab80dc43a94ae713a9251ee3a547f923a4cd64f3a1ad8d53a1aaacb3a159d693a0852713a07fc2a39fa7f0039be8708395285c7393b917b390ef9d938bc57a638a8db4a389a511b38355f583829a47e37ebb3b637a4360f3719e913371896cc36dbc10036d2a80236bc1c9236ad775136a8525936a2c26c36988b1036305869362be7c5362219d23620b53d3602a4dc35f1639735b3ed2d35a2d5933593237a3583217135809a28355220483527df7d3487447e3434a24b3421f46e341502da3400e6f333ccde0933b7384933ada9fd3385269b3374502b335ade8532f67c0032e8b19832e843e632731c7c3258a176
  | 6, 7 => 0x4400bb1b43eb9c0043dd260743daf33c43d931834391b9cc438880b243789827437622bc43089378430718c442fc45d24299dca04291b0d5428496d3427ef6314277320a425c7867424fa5db4220badd41de3a0f41dd34c941d06c1e41cef75741cac38b41b919da41a6c6bb41909a5e417aee8941652c7940cf1e2140a1732b409e874f40594fc7402fc06d4005a8fa3fd834593fce6ae23fbbd1853fb0a4863f63e6a53f6310d93f5f6e2a3f4b84d93f21fffe3eddb7a43ed12ca53ea982e43e6f38e83e2c55fa3e05356b3d8a30413caa2d903c88efb73c699caa3c19bdd03c08d0233bfd31913bf267513ba884183ba6b5dd3ba04c273b91e6723b6df7fb
  | 6, 8 => 0x4cf47dc54cef03354ca0845f4c9b3e204c6a6d394c5d40734bf3318d4bd7f7e54bc470c14ba6bac14b8a6aaa4b791dd44b71628d4b55fc9e4b38b29b4aeed4c64abc2d084a9409a14a8c00084a6f9d344a671a064a4ec00f4a448f5a4a1f04b649f357ec494432ff48ef4a2348dd25c248d60bdc48bdf19b48b9552448a92a29489f355b489628e54832244b482dd17c48201bb64810379347e85348473cbb66472d45c8472c8760472985db46ea479546c8754846b4251b46b0fd4046a0b1c846671f6b465417d64642c8ea4617139e45dc8d8145cfb2b645c70ab4459c1d884576a3ab456d393945448baa453c0abc450e77d24508c8af44999cf144593cd8
  | 6, 9 => 0x565a867056510fbb563970d35625c89f5601bdda55cbafb455a2a075556ff8b7555082df554397535532f47f551a2cc855128847550c8d3e54f3f7a354ef339c54a1ebf0549c52a65460e8b75459bd415453a17853f579935389d78b5376b46e535a8c1f532edde452dc314052b15e9c529ada1452988ba152928e33525ddb0251e1c3e751dc96f4519e1344511fe0d8511cd19d50ec74e050e9abd850e217015084d2bb504383645035399a502276164fb1a4e84f9403b04f7eb5964f7c86524f36a8fa4f13b5634ef7528f4ee237244ebf8eaf4e8c8c1f4e7e3d654e67451c4e11a79c4dddc82d4da83a984d868cf94d70eb764d3cba624d20e28c4cf5d9cd
  | 6, 10 => 0x5e81c4ba5e4b18c85e495eb15e39395d5e291f1a5e220fea5dee83095ddc3dc15d83e51d5d77bd705d498c765d13240b5cff948a5cbf74155caf4e7f5c77a6c15c73d6645c5a6db85c32f7ab5c2ffecf5c16f0fa5c16ee815bf3f2be5bf08eea5ba9b3515b9368795b89e3d85b883f5c5b29b3015b16d7eb5b0b85175b04a8515ae23bcb5ab09a955a8973355a69964c5a6795f75a1b908959b5b70159a5a379598b121a5959fbf958e90e9258b3d62458818b0d58771c2f586fd6e8585a206b5833dc5b58118ce657ed591d57c2344057a8c74d57a84974578f3b9f578813f157739fe057436d6c573bf773573913f756fea4e556f5181f56f48d27568d3d86
  | 6, 11 => 0x6768cb326760ec6867513ada674109956737e40d67341cf767219c70670f649166ddc43e667202b2663472cc6603859565fe5af165596cee64f23adc647f185d644396d6641b4c9463ffc1c263fc7efc63edc54f63d65d6363d33330639f38666390df69638bcb0a638a0c1f630dec1a62c64a3e62bc853c62657a41624a8f4a61f48d4d61eb1db961dde3ce6190f019618f96366174691e615f5498611226aa60e1a5e860d17c1e60a17b5f609c853e60913a9b607463d3606c85b3604ed92c604334d8603276585ffd08785ff763025fc496ca5fa6fdf85f9de47a5f7f8cde5f7a2cb35f4ea8085f3bcd5b5f32001a5f207ad45f10b2e15ecbf8cd5e8def9a
  | 6, 12 => 0x70565af170507321703596b670006a3770004ba36ff7d8c06fc495596fc353656f99da086f98faf86f77ea836f130c416f0270236eef96c16ed965846ec688d96ea190fe6e72b8436e6df7e06e111b0c6dfabc486dda5ec46d91828a6d7b1e896d6b22986cf75bd46cf46a376ca1fada6c73ff6c6c1d5f946c1bc1516baceb596b9134b16b8547cd6b7e1d866b72edfa6b6579996b4843956b32d1db6b2d61ab6b15673a6af061096ae0a6816a6591e86a51b0296a1dc2d669fab0fc69d8b9f96951cd95694cb0af69405ffa693ccc6269359069692a549a69128f7268bba01c68b03bac688b6ab86886623a6850dff16845ee996833f4b16814795067cc095a
  | 6, 13 => 0x773843f97737bd06772f8192772cb68d770e328a76dbe08576c17a0076b18e8f7689d4157671d84776575b6b7654268e7634a67376244b0c75e6061675e12d5a75ba3c26758982137553144e754522c07540f246752f0a5f7513a54f75082a0e74e6ade174d18e857490f7cb74881f92740aacf073f1f0ea73e60f4f73a54848738d4e6373774c1c7372dd2a7356f247733eeb3b732946597312169672df9ce372cddf6d7281564c727e0865725c5a2d7248faa8723fd76f72289932721937e57206e5e27204dc4a71f6c46271e1419571ccea3671c4bba5719b3353716e3ff1716255aa715e2f1b71095d1870ea665c70cb5ef370be075c70b6bc1b70b0f400
  | 6, 14 => 0x7feb15de7fa6dc4d7fa161f07f9efbc07f8cc0867f62b4217ef8698d7edfe7cc7ed5eef27e92fcda7e3df12d7e1781107df9641c7df55b907dcfb63b7d3521fb7d33a4717d31d4147d00c8167cf4cfdc7cf0cbe37ce858337ce331f27ccd03947ca7fd967c8fff5c7c7887547c511e387c38ad257c24e59b7c1ba1ea7c0db15b7bde9db27baff10b7b8c72607b8a7b787b7bd2df7b6395e07b34c34d7b186fc67aed0da57ad601e67ab2745c7a68e2b57a2360f27a134c4a7a0f48517a0806a079b63bd279b0646179ae7bca79aaad777997e80c7907413278fd1a2078e5bc3778d0c53e78c106e5789bb2b67762f0397758ce987753648a77398d44773930c1
  | 6, 15 => 0x88ebe56b88bf475788438b57883566a187ffd5a087848a618762c3e2875718508723b39d87095b3786dce9bb86cfcaf886b8da3f868500fe8663bcba862adb2186257356862489c38608594385ab2acb85a0bd708556609f84c5bcaa8498fdc18480a3ca8472cb3984646a228464301084319e2983e9d73483e549a783c280558388a33583838a138383750b835da4d38355cf388351cb3f834db686834534f083257b62831ba837831acfd782f0feb882ed4aff829c54dc823f9d0e823124e4821bf4bb81d8046e81bcd756819f81f9818c9f24818a2f98816e44d58151f4be814820f1811ab0d680bd0e778072afbf80538a1c8014894d8006dffd7ff8ee6f
  | 6, 16 => 0x90d1eba090a9c5df908f99569065cdd9904144bb9039e24d902f88d8900a2c4e90003a4b8fe50d338fcd28168fbdd8338fab2dd28f8672588f850bf28f7ee92a8f7914f68f6ec3e68f2822fb8ef9abb38ed5ab748ead2ce58e9915568e4828b88e3be9d98e083f988e08275d8dea7de78dce9b868dcd129f8dc27d7d8dbd94928d9b51e78d7e08278d678acb8d08c88f8cea40e08cdc54a18cbd35948c5613e28c322c8f8c2210848c12e91f8c1199e38c06b7dd8bed52b38bead2528bacf8b48ba4067e8b68dee98b2b1afd8b23584a8a9467a98a877a328a408c358a138ca889f7fbc789c0735d89aa9343894e51158941eb678928d21789139c8c88f470f7
  | 6, 17 => 0x99c2fb3c99abb96b9993434899897723993dc5af992db4d998aa4ed79880de4e987f61ab984f1d969845a477980bafa797b7a72297ad8bf2979f7eae9739487397348d9e96f435c096a5a0ef9695b876963d6fc2960b4c0296099d719605a4c495f5831195f0f0f495dc025b95ca5a1c95c9b92195c6ffa795bbc79395a07ec59599b7809564fb5395510287954fc74a953b45e19521500294dd9d53948a2d31942e04ef94246b8d93df078393b60d1d93989ec4934bd77f933bf7c99320cab192f7fb1f92f4ad3892f15f33928fdcb8927d8a18925df78b925650e1923b607891b5f40891a64293918457a6918396a79173a419916dcdb6914203c690f5ae67
  | 6, 18 => 0xa01dd215a00bc0bba00365599ff7813b9feb4a129fd7adf39fbc9ef99faef6e69fae21f39fa14ee39f74bc289f6bf1369f6ab3669f461f919f399f979e91d8b29e8bee859e76ab9a9e7318ba9e54a6b09e25bdfa9e112c7e9e105a449dfeeca99df6e6fd9de6a8149dd11c219dc749459dc57b0a9db8fb839d8cbd289d69bf6e9d35794b9d3204329d27d37d9d1150f89d0d29209d0893a99cf79f539cf650dd9cf623e09ce595d49cb1171b9c90a4c49c888f039c87c3cb9c2695de9c1aa1189c1938909bf670bc9bcdf1409bae728c9b77b64a9b4ff8989b1999889b01eb149abbed729abbc7df9a5269079a3ce63a9a2709349a1f9c769a1089eb99e14a2b
  | 6, 19 => 0xa7db9f2ca7cc665ea7bae2b5a7ba3eb9a7a8cba9a7996183a75864a0a7466fcba6f535a7a6ded06ca6c95edfa674ab1fa6670bf8a65f6e00a64955bda6257e60a6240a6ca5facd3ba5f7f6b0a5dbd85ca5d072b3a5cd0572a5a745dfa57a2750a527eca3a52479cea507abdea4ead9a6a4e38ca9a4c4559aa4c2fa4ba4b97d01a4ae90ada4875896a45f851aa45bee7aa44d6ddca4470ef7a40e30b5a3c7a95ba3ae2370a39174aaa37243b5a36816dea3332d5aa314574ea2f61766a2e3e7eca29da793a2913f53a289c070a285e7f3a1e4e9a8a1da96b2a19aaeeda1704155a16c3686a158a599a139b385a11f9084a0f4ebbfa0e8ff4da0977373a06bd7d8
  | 6, 20 => 0xafd6fc75af76c5faaf4c5047af4a9b6faf170be7af02a381aeff1c2dae8418a5ae7e83c7ae43b772ae1be28dae11f6baae09cb05ad9adac9ad97e301ad7e9473ad675019ad55f269ad4ada1aacffce0dacf73a6bacf24c17ac8e6261ac8bf524ac85df33ac7aa112ac773d11ac635487ac56c1b2ac515e29ac2eb177ac2116deac1e24faac054cbfabe0abb4abd43452aba8b76eaba023acab8006afab4c8ad7aafe1f05aafc0879aad60166aaa492c5aa0ac631aa033b48a9fc634aa98a415fa96fda97a94c0af5a91e7c5ba90e732da908725fa8e73a75a8cec452a8a49bfea892be35a86c0463a84b4d93a837ee2aa835d8cba81638a2a7fe29d8a7e5cfe1
  | 6, 21 => 0xb9844959b95db8ebb95abca0b920f3aab8f6067eb87913a6b829ec68b824fd7db7fea5c9b784616ab7625c80b734660eb70a2e66b6fe90b7b6d09dd2b6a80914b65ac316b626eda6b6189adfb5daaa3eb5d0bb12b5b1ca26b595799bb58468efb559476bb52dd36db52675a9b511444eb4faf66db47c2ccdb45a0ac1b4505e97b3fe7b55b3c969a5b3b7988ab3aa9ef6b37fd439b371c3aab2fcac0fb2daa725b2d295fab2ca0451b2bbf311b2b85cc1b2b25d85b282bf34b27df39bb277edbdb26193b2b2516f57b2213450b1ef0574b1cfcb33b1baf451b17ce0a2b1752f86b1717a88b164e5ecb11c7d80b10dc440b0dc72acb07e66f1b04aff0fb0306cc9
  | 6, 22 => 0xc2513b85c24b78e1c226b132c216282fc20b9909c1d923f7c1d63109c1b25c66c16b9092c1557cc2c109e077c0e307f2c0dab955c09f887ac02b3da5c0294b54bfe9a7acbfe19f1cbfc70104bfa54e06bf51a549bf452da0bf3be04cbef7a065becb4b83be2b87b8bdf8ab5dbdd0040ebda8a905bd9e7850bd9dcd88bd92a4d2bd880497bd5c3aa7bd3900e2bcde0249bcd55f2bbca4ed06bca2d123bc865b24bc24632fbc23a41dbc15134cbbf5bbecbbd0492fbb9344f7bb5d311fbace8f4ebaa0503aba872ebeba56c138ba4e1ae6ba4c0f55ba37939aba225e3eba0c625bba0c1e4aba09e81bb9f737b6b9e8d267b9e4f4e0b99cb93cb98a0a69b985009d
  | 6, 23 => 0xc932fbcfc9105389c8df5367c8daeb22c8bc95dac8ac770cc88cdd75c84d3bc3c83a2353c834912dc8124e82c7eccc91c76a2f79c762af4ec756fa31c726c5e4c7110009c6d76fccc6456b9dc63a11c1c62d303cc605df39c5ea423bc5bdfd93c5b271fec5a10eb9c59744e6c56d5a1fc5626eb0c559cacbc555a841c5553c05c53d8c08c5399f1ec51f3eaec4ffdb04c4efad0fc4eb5f49c4c485b8c49b152fc47645bdc46f53dbc4695477c44599cdc444ff07c44398a1c425553bc3fca8fbc3f3ab47c3debbb1c3c8a28bc3bfa4c3c39a003ec3943823c38a0791c38718e3c3657247c362e206c3176c84c303226bc2fa7688c2ddb837c2c6cc47c2a02c0d
  | 6, 24 => 0xd2778832d265aa47d20ac5e0d1932253d17462e7d0fd9281d0fa2656d0d89fb3d0bf5ec2d0b7e329d098c201d0917d70d08351f3d06a5315d06145d8d0515167d039dc49cff923f1cff45cc6cfd41006cfa8b546cf785167cf4d643bcf4cbd80cf37c7dfcf0bbccecf054fc3cef9657cceebf7f2ceb8b07bce4dcbedce4803d2ce180770cdddf4eccdc17eedcd8a7836cd6970b2cd6708c2cd49a348cd342c67cce4d2c8cc80fe59cc7481eccc6a83cbcc6a28b0cc33711ecc2d8388cc0425f2cbd69ce5cba44893cb5f2527cb5642d0cb48e83bcb2974decb17515ecaafa204ca88d0a5ca46345cca4432e0ca37dec4c9efbbeec987905fc97314a4c96d1838
  | 6, 25 => 0xd9e55a38d9e3067dd981b566d98186fad9568233d9521e10d94700ddd92f80cdd8faa5b2d8ddc3c2d8d4a0b3d8d053bcd8cbd31fd8a89942d8941afad88e7128d8537c37d8536ba0d82c6218d7d90153d7d13fa4d7a900cdd78115e9d77f9044d775358ad733c09ad7326a7cd6f034acd6c891d9d69d9279d6927b3bd6287913d6169a2bd5dc1de8d5a47840d57680fad52a6487d522a940d5199fced4c965a2d4af6e71d4935654d46ec9f5d44058ddd420e3e7d41860b9d4155addd412120ed40006c2d3f63332d3cbb645d3922140d38d051ed3811ad7d3514bf8d3506561d3353849d2f55dd5d2ef5d91d2ec826cd2d58148d2cfb92dd2c61a31d27a6097
  | 6, 26 => 0xe21b08ede1f8f26de1e8a0f2e1e36640e1daaf64e1b373f4e19e9fd0e14a81d3e0ed3e26e0eb83bbe0dc44c2e0cc0659e0a36057e030e0aee01420bddfd25045dfc71524df6aec42df1ea0d6df139509df0f9110def4de06dee43b32ded435eedecad94bdeaec489dea22c8bde9890adde831b08de7e1636de6f5030de5a7b44de3a8a9ade26f9f0de19b49bddfd62dfddf3d8bcddafa5b5dda32940dd8fc2e2dd60eb97dd083beedcc71c7adc9a48f0dc8d77f3dba12a6cdb97fcc7db8c6b62db48d195db414ac4db29c1d5daccf9bedac2b428daae386ddaa6cbafda87dbb5da84b376da66b141da5f1659da548d51da36196eda339dc6da270f2eda06bdc4
  | 6, 27 => 0xeb0a930ceabcd92fe9e3bd0be9a8a9b5e9a5ab94e919ed6ee8e8d05be8d00f99e8bd0804e88e90bce888f355e8837d25e8819c0ce86a94b3e8457dafe8447054e7ea8010e7cd9f04e7b08ef1e70ffc06e69f2c6ee6995140e6630795e6506356e6135f1ee5e8686be59a62a8e5955035e57c5414e5734da4e54bdee2e547c4e6e53b2a8be532ced6e4f3e996e4cc6e5be4bc3ea0e49d433de48a8095e478ed26e45d2a7fe456e83ce44cbb21e43e36b0e43552a9e418dcaae410a511e40ae089e40adcf6e3f4c537e3f47d4ce3eeff18e3e48421e3bda8dce32707bae2d45c5de2b06c39e2a11c56e28a0557e270c22be25ccc7ce232d1c0e22ade9be2283c9f
  | 6, 28 => 0xf3d4b586f3926946f383db48f379b7baf37132a9f367965ff3660264f3147394f2f65ccff2f1a6adf25147f7f237a8edf1f97541f1f0aaeff1eff7b3f1dc9d60f17ac392f1766fedf14f4486f14d1ceff13bc6f2f105962af0e230ccf0b9db06f0a01b43f09bb9d0f06b10baf04ab4d9f03bc6c5f02704c5effac9d4efd795b2efb05c7bef9f5587ef9ccd54ef3c6d16ef337c28eef2025feea67d0beea3818fee8eac43ee305f10ee288b79edcc9347ed7743fded737a77ed6437e8ed54e805ed507f19ed421d77ed385e7bed37a055ed202a5decf4f036ecbb009beca6f14aec9fd383ec16c0f4ec12837aec0abb47ebef5d24eb9f4f6aeb8fab93eb8f2a81
  | 6, 29 => 0xfca63195fc6e2d39fc5bab67fc55c88dfbcfd930fb95fc7bfb8a11d5fb0f75cefaddb320fac8fe66fabc845ffa8a66e5fa6469a4fa5035fbfa483469fa33c36bfa2bc86ffa1139a2f9f82bcdf9bda5b0f95670f4f91140acf906e46df8c3769ef885d502f87bff88f826bdbbf823fef6f82262e4f81fa5a0f80b90a3f7fd9f15f7f87894f7e613a2f7e59e44f7d8e8e5f78ba577f783c080f74c5bc6f72fb610f71d06d6f6f995def6f39cd5f6f1c019f6e17f55f69f1de6f63e28f5f6168229f6062c82f5f2c7b9f5d4d24af5ada4e2f5a92930f5744e06f5626d86f54eb6f4f5491830f524a83ff51a4ecaf4fbf238f4eedce1f4c6adedf42ca7bff4070372
  | 6, 30 => 0xffe5ed26ff72f83bff6b82d9ff4b13b0fee05112fec4ec02feb47274fe9c51d6fe92a2defe7dbbcdfe24fcc1fdf660c8fdf20a2efda5d19dfd6ebdc5fd3fc563fd3b7238
  | 7, 0 => 0x21c360112194e8c92156b4951fab471f1f7033c91e8492181db20a241b02b49f1af698e819fcdcbd19e066be19ba1ec419756bba18e4d82f17fa5bd4176629e416cbddfb167dd83815f49f2e15aafbc6158fceae15118c4414de6d0414bc681a14b23fdf14abc546140214ae12ef853512a80b881255020711722359115886ef11517b4b0ffda3820f49110e0e7023560dff79080d8a78630d2f80320bde243f0b6c02540b101f820af1ee9b0aea335409e86dfb09dfeacd09c790d609bd6021097b2278094cab3006a6168f0641460f062b20790628cfec0612cec7058fe465057ad9f9053fdb7b0514ee4f049d523e0352024a0301517902a510990144182d
  | 7, 1 => 0x3f84ea353f42ac8c3f144ed93e98d2273d6e2c573d3837b33d1f024d3c6da0a33c699caa3c08d0233b28c1d23adc66a73aad9414399bc38338551ee137bdd50336dbc10036b08dcd369b9063365ed8e43654b14c362a5f563602a4dc35ad773a3587aec635330ced34a7db26348c7616342dd78033ec86d5315a125c312d15c8312b9b1430e710b830db267130d6ffe2302f8ce23029c4c72fbfb5e12f41e4922ece6e812eaeba5f2e6961b52deb890a2db05b7e2d532f8b2c267a9e2b3f99ab2ac1145c2a8e380129ce8d8629116a5128b930c1287d5e91282fd15627f7ce2326e19bf926cd203e2616333a23f7e92423941d5b2318092d22bc7a4a21de4b08
  | 7, 2 => 0x67d2fe1a6779fa3d67219c7066c97f406631b1d6643bcb12638866ec626ee82d60e5074d60d0de43603106125f8491825f507eba5d77bd705b9f66a55af420615ad8f3495ac8c95f59b5b70158bf552d58a11c4f583c4bcf57be753e578aea25573077e955ae3e4a5580c95555659c3d54ddcc1a5406ddd2532edde45224739150ec74e050d3c354502e92734f45f8dd4f36a8fa4d81105f4b8a6aaa4b5bf3624b0f74944a9c29114970cc8e494c888f47e3055c462662154617139e45e89c5645dc8d8145812a0a45512d7b44ecac6d443e8d7143aa6ef042be05b7428384d841596a6a413b5f0540c3c81340a89afb407063f94058deb63ff40e363fe1c572
  | 7, 3 => 0x853d32d184db3f7784b26fe584546d548355181c8338758a832394b582a57ae6826826e8823f9d0e82035668819f81f981607a198151f4be81454d0180538a1c7fe9b84c7fa40e6c7ec1478a7df55b907cf4cfdc7cb1d1a97c8fff5c7c62342f7c1ba1ea7bde9db27b34c34d7b0c15be7b00d6f17ad601e67a58c20d79ab391c7946e4da78fd1a207855a1387620d9db759fbe6d752a9aed7436c2fc74126c6673d4318673d2db8873774c1c7234d19e71f6c46271c84d1a71bd70cc7167d63b6fb56d036eef96c16dfce96c6d13ab906ce0611a6ce020e06c7b909a6bf371d96bca2ef06b6a5fa76b4aab856b0cda836a9a7a286975341168f4ceb26837ce9a
  | 7, 4 => 0xab087c5aab028499a91e7c5ba8d480a0a892be35a86fb020a848e060a835d8cba8076183a7be4e76a7a8cba9a6c673b7a58c2fe5a50cf6aaa4ddf391a3ae2370a38c974ea145a79a9fa9b1759dfb7ec59db35b619da04c4f9d85706a9d28767c9d0893a99c21b0549b6bd24e9adb565a994ca46b9929642998fa57c198e7d3eb9812195e97945ce79774e46f9727f45997097d9296690573963188df96166340958f6af294d83cf5946612fe935188d7934b6f3192ce85cf928010ea91de7b0e915af28d907824a990253ae58fb2ad108f977ff88f6d2d8d8f21860d8eb098a68e7b60388d56c5b38bed52b38a2872cb89bd03a787fdaa9c87659d5886e30040
  | 7, 5 => 0xd6b34f7ad4fed372d4bc95c9d4ab1eebd4683e24d42c471fd3887c6dd2ad1fe8d1e789e0d1e22b2cd182b960d134b39dd0d157b6d08351f3cfd813ffcf99e309cf73437fcf423319cef53eedcea5639bcd6708c2cc6d2730cc33711ecc0856b0cb17515ecaa52767c9c5acbcc8bf8533c8a932b8c5acfdc7c532dce7c4efad0fc400a038c2ce5cd8c1d923f7c13068fdc095c867bfbf85dbbdc0bc7ebd5bebfebd52b618bd1ea264b98a0a69b970fc94b83c4765b7e37ecfb79f8e82b784616ab751b9acb7009315b587319eb56b9880b51efb52b49d7906b4931f91b469ededb37fd439b2fcac0fb1c4b535ad1c22b5ac6dc0fdac515e29ac3f49b5aba98c89
  | 7, 6 => 0xf34f8eabf323c4bbf1ebed43f0960363f07ad64bf04eb8d2efe9e852efb05c7bee03d179edb8d4bbed387f54ed329c60ed1d4acbed04d362ec4c3155ec224d2aeba23452eb9f369feaf55d81ea5d9077e9fccae0e9f8bff7e9475e4de8d5bbe9e874b84be8457dafe78a70b2e7827e65e69c076fe645f105e6208924e5543860e4de95fbe412e5d9e366e958e36264dde34b7d3be3477942e2e6acbbe2354b11e1e8a0f2e1daaf64e1ccd6d3e14790c3df321008df16e2f0df139509dee86ba8deaec489de5a4849de30f886ddfd62dfdd60eb97dcbcbfbbdc9e6a1edb97fcc7da8bdfaeda270f2ed975ad84d8de0600d8bda17ad88393c4d8310eedd7c2ee4f
  | 7, 7 => 0xff78601fff45136cff34a24cfd31b98dfcfb5a7dfc9b85adfc4d7feafc1c99c2fbf2f866fbc9b57dfb710033fb6b3818fb2154dffb1f86a4fae6c8c2fa8c0fccfa629f43fa30de8bf8333900f7ce6880f72122fdf71d06d6f6af1dfef5a92930f365579c
  | 8, 0 => 0xef3886a8e9475e4de2354b11ddfd62dfd975ad84d37ae575d0d157b6cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e7914f99a1c14de6d04058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x999900009999ffaa00000000ee000000ee00e0e00000e0e0cccc0000ccccf0f000000000eecc0000eecceeaa0000cc00
  | 0, 1 => 0xaaaa0000aaaafafa00000000ffff0000111133cc000033cc228800002288ffff00000000ff000000ff00f0f00000f0f0
  | 0, 2 => 0xaaaa00000000333300003333eeaa0000000011ff000011ffffff0000cc00eeaa0000eeaaf0f50000f0f5ffcc0000ffcc
  | 0, 3 => 0x11550000ffff55aa000055aaaa550000aa55cc000000cc00ff00000000ffaaaa0000aafff0f00000f5f5aaaa00005555
  | 0, 4 => 0xf0f00000f0fff1f50000f1f5fefa00000000cc330000cc330f0f00000f0ff0a00000f0a0ffff0000005500ff000000ff
  | 0, 5 => 0xff000000cc00aaaa0000aa000f0a00000f0a555500005555e0a00000000000000000fffff1f100001111666600006666
  | 0, 6 => 0xf0f500000055f0f30000f0f3cccc00003333eebb0000eebb0e0a00000e0aeeea00000000aa000000aa00fffa00000000
  | 0, 7 => 0xf0f00000f3f3ffcc00000000f0f0000033ffaa880000aa88aaaa00005500e0a00000e0a0eeee00000000f0c00000f0c0
  | 0, 8 => 0xcc880000cc00ff000000ee00ff880000000000550000ffffff110000ff11aa440000aa44ffff00000033f0a000000000
  | 0, 9 => 0xffaa0000ffaa55ff000055ff0f0f00000505ffff00008800f1f10000f1f1ee880000ee00aabb0000aabbee8800000000
  | 0, 10 => 0x888800008888554400005544f0f0000000f0dddd0000dddd444400004444f0f0000050000000000033ff00ee000000ee
  | 0, 11 => 0xeeeefefe00000000fe000000fe00aaff0000aaff00aa000000aaf0f000003030f0f000005050eeee0000eeee
  | 0, 12 => 0xf0f00000c0c0ffcc0000aa88f0f00000ffff00000000555500000000ffaaffff00005555f0f00000f0c0337700003377
  | 0, 13 => 0xeeaa0000ee00f0f00000a0a00f0f00000303f0f00000fcfc55000000550000000000fafae0e00000e0c000000000fffa
  | 0, 14 => 0xf0f00000f0a0ff330000ff33330000003300f0f000002020555500005500cc880000cc88ffaa0000ff00f0c000000000
  | 0, 15 => 0x5500000055aaaa0000eeeeffff0000ffcccccc00000000ccee0000ccee00cc000000ccffff000000ff00ff00000000
  | 1, 0 => 0xffff000033330f0f00000000f0f00000a000bbbb0000bbbbffff00001133555500001111f0f00000f3ffaaaa0000aa88
  | 1, 1 => 0xff00ffff0000eeaa000000003333ff000000ff11aabb0000aafff0800000f080f0f00000f0f5f5f50000f5f5
  | 1, 2 => 0xaaa80000aaa8aaab0000aaab0f0f00000f000f0c00000f0cf0f00000c000ffff00000505ffff0000aaaa0e0e00000e0e
  | 1, 3 => 0xf0f00000f000ff000000aa0000330000ffffdd880000dd88557700005577f0f00000aaaa00000000aaaafc000000fc00
  | 1, 4 => 0xaaff00000000ffff0000eeee55550000ddddf0f00000e0e0f0f00000f8f8333300000000e0e000000000115500001155
  | 1, 5 => 0xfafa0000fafaf0f00000fafaff550000ff00ffee000000000f0f00000a0afffc000000000f0f00000c0cffff00005500
  | 1, 6 => 0xffff000000035555000055ffaaa00000aaa0111500001115e0e00000eeeeff00000000000000000000ff111100001111
  | 1, 7 => 0xeecc00000000e0c00000e0c000000000ffccf0f000004040ff880000ff88ffff0000ffaaf0f00000555500ff000055ff
  | 1, 8 => 0xf0f00000fffcffff0000ccccf1f10000f5f5c8c80000c8c8dd550000dd5500000000eeaaaaaa0000aaa0ffff00000005
  | 1, 9 => 0xccff0000ccff777700007777f0f00000300000000000fffcf0e00000f0e0eeea0000eeeaf0c00000ffcc0f0f00000a00
  | 1, 10 => 0xaa880000aa0000000000ccccf0f000008080ffff00002222f0f00000fffa555500000000ffff0000444411110000ffff
  | 1, 11 => 0xf1f30000f1f3003300000033f0f00000fefef0f50000f0fffffa0000fffaee880000ee88ffff0000aa00ff550000ff55
  | 1, 12 => 0x222200002222555400005554f0f00000fff0ffee0000ffeeaaaa00008888ffff0000ff00f0f00000faf0fefa0000fefa
  | 1, 13 => 0x5555000055440f0f00000808ffff00000077aa8800000000faf800000000aaaa00002200ff8800008888f0f50000f5f5
  | 1, 14 => 0xcccc0000888800000000cc00050500000505fca80000fca8f0f00000f5fff0f300000033aaaa0000ffaaaaaa00002222
  | 1, 15 => 0xf0f000000030555500005550bbbb00000000ddcc0000ddcc0f0f0000000feac80000eac8cccc0000eeee00000000fefe
  | 2, 0 => 0xfe000000fef0f00000e0a05544000055000f0f00000e0ef0f00000f0f3f0f0000000a00e0c00000e0ccccc0000cc00
  | 2, 1 => 0xfa000000fa0f0800000f0833ff000033fff1f10000f3f3f0a00000ffaaf0f00000fcf0f0f30000f3f3f0f000000050
  | 2, 2 => 0x113300001133a8a80000a8a80000000055ff22aa000022aaf0f00000101000ff000000eef0f0000000c0ff010000ff01
  | 2, 3 => 0xf0f00000f0cffff00001155f0f30000f0ff007700000077f0f00000e000ff000000ffaaf0f000003333aaaa0000aabb
  | 2, 4 => 0xf8f80000f8f8aaaa000088000f0f00000c00ffbb0000ffbbf0f0000000ffffff00000101cccc0000ffcc00000000eecc
  | 2, 5 => 0xf0f00000a0800f0f00000f0a0055000000ffffff0000aaffee440000ee44f0f70000f0f7aaee0000aaeef0f10000f0f1
  | 2, 6 => 0xff000000ffccffff000000110f0e00000f0ef0f00000f1f100000000ffeeaaaa0000eeaa000000005500eecc0000aa00
  | 2, 7 => 0xeeee0000aaaaeeee0000ee00aaaa0000aaaf00440000004400000000ff88ff440000ff44ffaa0000cc88f0f00000f7f7
  | 2, 8 => 0xff220000ff22ffaa0000aaaafcfc0000fcfcffff0000fc00dd000000dd00fff00000fff0f0fc0000f0fcffcc0000cccc
  | 2, 9 => 0xffff000000ccff000000ff55feaa0000feaaffff0000f0f0ff330000ff0000ff000000ccffff0000f8f8880000008800
  | 2, 10 => 0xffee0000ffccffff00003300f8f00000f8f0bbaa0000bbaafa000000fa00545400005454cc440000cc44ffff000000aa
  | 2, 11 => 0xff000000ff33fefe0000fefeffcc0000ff88ffff0000fafaffff0000eecceeee0000ccccfac80000fac8332200003322
  | 2, 12 => 0xfff00000ccc0ffff0000ee00ff5500000000fff80000fff8330000000000ffff0000888800fc000000fc000f0000000f
  | 2, 13 => 0xcccf0000cccff5f00000f5f0ff030000ff03f4f40000f4f4fffc0000fffcfaf00000faf0f0ff0000f0ffffff0000fff0
  | 2, 14 => 0x5500005555fef00000fef0333000003330fcf00000fcf0eee00000eee0333300003300ffff0000aa88222200000000
  | 2, 15 => 0xdddd0000cccc000000000303f0fa0000f0fa00000000aa00333300002222aaaa0000bbbbf3f30000f3f3f3000000f300
  | 3, 0 => 0xfcfc0000fc00ffff0000fa00050f0000050f88aa000088aaffaa0000eeaa000000008888ffff0000fffcffaa0000ff88
  | 3, 1 => 0x440000004400ffff0000ff88aaaf0000aaaf030300000303eeec0000eeecf3f00000f3f0aaff0000aaaaffff0000c8c8
  | 3, 2 => 0xcc0000000000ffee0000ffaaffff00000303ffff0000000f00000000000fccc00000ccc0010100000101dddd00000000
  | 3, 3 => 0x505c4c40000c4c4ffc80000ffc8aa0000000000ffff0000fcfccdcd0000cdcdffff0000ffee000000000055
  | 3, 4 => 0xfefc0000fefca0aa0000a0aaa2a20000a2a2ffff0000fefe555500004444f5000000f500ffcc0000ff00eeee0000eeaa
  | 3, 5 => 0xff0000005500000300000003cccc0000ccffaa220000aa22fffe0000fffe008800000088ff3300000000fff00000faf0
  | 3, 6 => 0xffff0000a8a800000000003300ff000000aa030f0000030ffafa0000faf0070700000707323200003232fafa0000f8f8
  | 3, 7 => 0xfafa0000c8c8ffa80000ffa800cc00000000220000002200bb000000bb00ccff0000ccccfcfc0000a8a8000000001111
  | 3, 8 => 0xcccc0000dddd00000000777788cc000088cceeee0000eeccf2f20000f2f2cccc000000ccffee0000eeeeccff00000000
  | 3, 9 => 0xffff0000aaa0abab0000ababfcf80000fcf80033000000fffff00000fcf0555000005550003300003333ffff0000fcf0
  | 3, 10 => 0xff050000ff05fafa0000fa00fcfc0000f8f8ff000000330000aa00000000fcfc0000fcf0111100005555cccc00004444
  | 3, 11 => 0xc0cc0000c0cc111100003333550000000000ffff0000cc88ffff0000faf0faf80000faf8000500000005fecc0000fecc
  | 3, 12 => 0xccdd0000ccdd444400000000fff00000aaa0001100000011bbbb0000aaaaffff0000fffaffff0000ccc0aaaa000000aa
  | 3, 13 => 0xffcc0000eecc888800000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x3020061d40100438174030200a1640d820061a405024080740486406184010142e16404054061440984004124050440a03408008000f4070200a034068241007405020180b405024100740301408034
  | 4, 0, 1 => 0x48a40617407020021c405044061d4050200a2840d89c060f4050980a034128200a034050901e234030880a034070200a16410820061d40400c3020404014061f40a81408034050203c16405020061d4
  | 4, 0, 2 => 0x108440631405020020040301406234050203a16405008480f4180200a034040540a164050205020417808062e405014062d404820502a405088061e40d820062c405024502340a81456034040901e2a4
  | 4, 0, 3 => 0x482072284050240e234050e0480f4050dc06314030080a034050d8480f40500c3c234040d41e204050200a0740403c182a4050206824405020482c405014063340503c182340502404284040c80a034
  | 4, 0, 4 => 0x502404074048206a2c4048fc6a0f41f020480f4048f4060f405020580c405020483c405008061e404820063b401000063140a81474034050200e204048200e2a4050081e0c405088061d40400c3c2a4
  | 4, 0, 5 => 0x228200a0340d8201e164010140617404820720740400c3a2a404014064440510c1007403020061440502006424050e01e0c40500c3a2340a8140623420820480f40100c2e144031000a03405020480f4
  | 4, 0, 6 => 0x5024960740502094034070200614403020061e40502048494041200a034050200247405008061d41f0201e0c4230202a034048203016405020780c4010540a034050240828405020242440d820062e4
  | 5, 0, 0 => 0x500cb8232da828125a16059414092c8b02ca0a2c15c4620505024065611a828125507859414430400c1ea060483c2c23504820a8531528281252018b1412020183ca2a0a0880c1e20505020062c2828289e032708d412030793454a4c04808060f5
  | 5, 0, 1 => 0x4820060f3428281267160594cc090400c2ea6507858402a504864061732282404030798d414091e05846a62048081e1650400c342015288412020183d414610183c40a0a0482034165040540a0307a8281003189814100307880bea5e2e820060f5
  | 5, 0, 2 => 0x5024060f36a8281236018f14126c018b054a090400c922a50690c100307a8f81238018f1410390183ca0a020785c2c20505020a8531028181208019ad414080087078a0a040141e1650400c1e20352828123f0183d414093480c5ca0a04160383c5
  | 5, 0, 3 => 0x1f0241e1611a8341208018b1414022c014aea1004054380f505040100007a8281003078754140901160e4a0a388200a0351f024e00f0b280014080187901409041bc06a0e0400cb82052082410031628281208018754146e0785840a450482006315
  | 5, 0, 4 => 0x1f0246c0307a820065c2d8a94fa2f041f01ea0a041ec1e7a504160ae201529e4100f0b1e1412080195854a0a2182058165051940a0307a828ee0307881414760103ceaa0a04014062e527820064e152828100324881414093a03c2ca0a0482006735
  | 5, 0, 5 => 0x5118060f11a80014090401d014094480c1ea0907220060f5438241e164328290a0307881414080280d08a09040f02c2a541824100307a8244403160a94120801a0854a0a04a04060f51f02410034028288c082c15d414080280cfea0a0400cfc205
  | 5, 0, 6 => 0x4820f82c46a8241c082c05941410328701ea0a1100c58205048fcf80f46a82918080183d414090400d16a0a04a28062c5050246c0307a82820080e0b9414080195840a0a0480824035051d810031e2818100f0b0814260a0802024a0a080200a575
  | 5, 0, 7 => 0x4994063c1528001c080280d014030e0f046a91230200617504820722c0b281812082a00d482091b00c1ea0a0480c1e9050500806313fa82404030797d4140932960aea0a040142e165049941e1647a81812222c00d414081e05840a8e048202a035
  | 5, 0, 8 => 0x502410034b282812031625542610010701ea0a0483c2c945048482a3a01a93c0c080280d412020185c78a87048fc060f505024045429a8281003238c54142f0400c78a0a21810060f52782006311528080a03078a9414094980c58a9204820060f5
  | 5, 0, 9 => 0x23020060f1528281204018b141422019c862a0a028101e16504820062c31a82812121d05941208078593aa090403c2c2a510824100316282812084e00d47c090400d36a41048e0060f504a68060f4ca8f8100f0b081414093700c78a0a4c02006975
  | 5, 0, 10 => 0x502410a50b2828100f0b081412022c15c54a0a52014060f504a8c060f152840041c078a9410150183c40a0a0480806495438201ea210282472a1018b1414093384806a0a0400c62a05050253e0339a8243203160a9414090416050a9e0400c2e205
  | 5, 0, 11 => 0x5008b057102828ec08161d5414090100caca0a0280c5823503024040f0b2828060f54881550090100c1ea0a048e0581650513c0403272904100f0b081410030e0f054a4504820063c50100d4e0f102a9812081c95d49e060100c62a0a0400438175
  | 5, 0, 12 => 0x4ab81e161528295a08019ad410120a81406aac04820062c505020063c3d2820b0390295d4140952160aea0a0483c2cab504820b039392828100317081554090403c2ca0a04a7c0680505024043c0b28289e22188594140201970b6a0604820063c5
  | 5, 0, 13 => 0x302410035aa828124b0183d414031621840a0a0482006b4504acc060f152828201c1608d414090880c58ab20403c2cb150502410075828e40a030788d4120e0400c9ca0a04014aeb050502024050b2808b0050185d41409041c960aaf040e40a035
  | 5, 0, 14 => 0x4820721201aae93c080185d41208018b0d4a0a04ae4060f50482006175c2828120316135412651605854a10040482a1c509808060f1029e4120307a19414093080c58ab704820060f51f02410031e2828129f01ad941208018b0bea3e048081e165
  | 5, 0, 15 => 0x4838100335a82424150188d414055f00c1ea090400cfc99504960725711a828126e16059412040785854a10040701ebd50400c2e20322ac81003172c541455018b040a0d0492c060f5050257803162829760818859412020b8b02ca080280c582a5
  | 5, 1, 0 => 0x2e838100307a8281001390c5412030788d7aa0a04160e431503020b00501a828120860859414092c00c5aa0a0495d6023505024241611a82404032e05d580090400c1ea0a23008060f531008062c1028293e0f0b081410bf0280c1ea0a11014060f5
  | 5, 1, 1 => 0x5020060f2828293e0317081414020187078a0a08088380f5050258e0307ab18123f3e03d41409258b02ca0a04b14060f50513c10030f28281277018b1414082c01588a0a048218616504820060f612828080f0b081420080e0b054a4104820063c5
  | 5, 1, 2 => 0x5024701201a818120816059414093080d00a00040540a03405024b20f0b282812c90183d44e030788054a0a2799c063150482002bf2ba828122707859460090416006a0a04a14062c505290060f10282812222c15d4140900af8aea0a0480c1ec85
  | 5, 1, 3 => 0x5020b0570a2828128a018f1414096583c2ca0a04b341e16504820060f6628241057580a9412080905854a0604960062350302410032e28288c670183d40c220183c40a0e0403c2c2050513c0a0401a8289ecb018c5414090880c62a0a043280a035
  | 5, 1, 4 => 0x116006171028299e0f119e9414030785046a0d04820060f5050246c0324a82410ca1900d412020b8c42ca0907020a8035050241003502820241501881410581c95c40a0005020061d420824100307a8295e0801851414082c0159ca0a0489c062e5
  | 5, 1, 5 => 0x4b4c060f1528280405018b158c09041f100a0a218201e1653102006d2102820060f102f541410040712ea0a04a7c063c505014740307a828d803078815a2090100c58a390183c462051f024102c0b28200a0307b41414082bac040a0a040482c205
  | 5, 1, 6 => 0x502410d70b2828126e0900d410031608054a0a0482058165050247e0f0b2824ca033f359414090200c78a09010480617505025aa582ba840701c078a9412080a80c58a0a048e00649543824102c512824ca12018a95a8090405c2ca0a019c862235
  | 5, 1, 7 => 0x5088060f10293c1039018c5404390280c1ea0a5f00c1e20504820b057682829b6080280d414086d01406a0604820b0725050241e1636a82812586708d5b2080185c40a4f031000631505040741c07a829b00801a81414460400c58a0a0280c1e865
  | 5, 1, 8 => 0x5010060f28282810490b08140c082c00c40a086783cf42a50502410730b2820060f0a0a940c092003c2ca0d04820581650502470032b281812081885941409018b152a09041f82c2a505040041c1628217e0307881414096e00c1ea0904161882a5
  | 5, 1, 9 => 0x5380100501a82410ca018a9414100436838a0d048200617505024b0574328200672188a9414096f80c1ea0a0416188205050701e236f28289e310b08d414100e03d0ca0907020063c54882432030ba91810390183d414091c0f02ca0a04b74060f5
  | 5, 1, 10 => 0x536010032e28241039018b9412190183c54a02018702e3157106c100307a81812110183d412080183cc6a090400d2e2a55602410031e283c2c23100a940c090404806a09010482a03510824100307a82404581c95d412e10183c54a710302006315
  | 5, 1, 11 => 0x5390101c1e28289e38018c554c09041f1c6a060400c627f50502410800b2828201c1e08d426090100c58a090100c1ebd5050219403102828123607859412082c33854a0a0400c3a7f5080bc107c07a8f8123807859414090115d60a0a0480824165
  | 5, 1, 12 => 0x5024105803a828122e0b08d4140800814aea0a0c80c1e20504820240361282810580295d414093080c78a0a0482002725050241e164828281003271fd5ca030788054a090183c5a2a505025ca0f0b2828100501b4941a090200c1ea0a0400d2e205
  | 5, 1, 13 => 0x50253e2c0b282812847388d49e081885854a1b0400c1eb151c00c1e20152828123807859414082c33840a0a2e8201e165049941e166b2828120801b99524090403c2ca0a578200a03505354060f10293c100318911414090186846a020183c40995
  | 5, 1, 14 => 0x5360106b0b283810580280d41409020b02caaa0482006975050e8060f10282812e80183d412020185dcea080183da02050502410b60b2828060f16881412080785888a101f0701e23505014060f11a8f812080900d4203e380701ea080e03dbc2a5
  | 5, 1, 15 => 0x63024107c1e282804030785149e060400c9ca0a04804ae23505024109b0b28c010030788149e65018c454a081c814062c505025480316282812110183d420080e0f054a910401406175050e0061c1e28281238018b9414e904820b0a0604808b0035
  | 5, 2, 0 => 0x1f024100324a8200a03078a940c091100c58a0907020581650482108e71528281203079354144f3700c62a09018f0462a5010e4060f102828120875059412080186854a0a0400c627f5048205c1615282804cf079e9412390203c2ca090400c1e5f5
  | 5, 2, 1 => 0x31008060f1028289e0802859414463700c1ea0a6c020240350483810032e282810030d081414081705840a0975820063c53c8244e0307a82886082bac140c090400dcea0a2c80c5820548840101c0ba818060f1188141402019c862a0a0901474035
  | 5, 2, 2 => 0x8020380f152b89640801869414093600c58ae2590205c165048e4062c11a8281208019254125e0403c2caed04820060f5050240458672828201c07a51414084239c40a0a3380c5820505014065711a828ca0f0b081414031e08c40a090100c78ec5
  | 5, 2, 3 => 0x5024060f77293c0c08018c547c09040f02ca4104820064951f1c0060f102828b0050215d412080095c54a0a0492c1e16505024b00439282410582b8a94144f0400c3aa0a08048741c51f02410032b28241003162f5420080e03d3aa0a17820062e5
  | 5, 2, 4 => 0x50253e1201a82810582b881414090400caca0a04a4c2403504ab8060f352824100378a65412081c95d60a0a010701ede50513c04310b282436080183d414090880cb8a45048201e1650502406f011a8f8060f118814126c019f854a0a0482006ef5
  | 5, 2, 5 => 0x712c810582ba82812f20183d414080187136a080280cae2a504b74060f2fa820063c100a941409040f02ca0a080e0382c5048217e031628081e16100a9414091100c58a0a0482006825050257c0316282404030bac1564080186962a0a04004ae205
  | 5, 2, 6 => 0x4820060f7c2a9812087b85d41c082c00c40a0a04820a884504994060f7b28181222018c555410040701ea0907020621651f13c100318a82820020e0f155e0e0401406a0a0401406f55053d0100318a88412110183d414090901006a0a04bcc060f5
  | 5, 2, 7 => 0x5024ca031e2824243a018a941039018b040a0916058462a5050201e1628282810cf161e9412087c83daca090400de02a50502404030d2b4412020183d41409010b82ca0a0400c581450480c1e94152994060f1023d412040183cbea210400c627f5
  | 5, 2, 8 => 0x502024310b282802be0e03d4140307a5040a091c00c1ebd503024100358282824050188d412082c0e588a090183df62a50502410fa01a8241c080900d4203e010701ea080905406315050080a0307a8241003078614140901211cea050200c1e2a5
  | 5, 2, 9 => 0x5025aa03162824040316265414090c80c58a3e0400c383c5048202a03502824d80f0b0a947c090400c5ca097280c582a50482006a5152828243a01881414090431160a080183c409d5050b02c23102820720307851410015f8701ea0a0400de0205
  | 5, 2, 10 => 0x5024062c16a9f47c080e03d414bb018c446a0a08048382350502404012ba834120807859414090400dfca09013f41e1650502410fc29a824b0042b8a9414090405940a091c00c582a50500c1efb102904120807859414091380c34a082c0540a035
  | 5, 2, 11 => 0x3008060f1028282203189fd414580215c40a090416072ce505020382c6f29f564088003d414670280c1ea0a1c00c582050504010c30e282810120196d41202018f054a0a048e8062c520825fe0307a93c4403188a9414e4041c862a090400c58d05
  | 5, 2, 12 => 0x50255c0f0b2828060f55881414020280caeaaa0400c1e20505024060f80a8205816100a9460090400c58a0a04b0c0623505008063c1028281208672c1414cb0280c1ea0e0400c38315040480a03152824440f0b0a940c092016006a09590205c165
  | 5, 2, 13 => 0x5026060307a82a040307881414092a80c58a0a0400c480f55d820063115281812031608d420080907054a0a0499cb057505025660307a8289e9f018c541410338701ea0a1103c2c20504808720316284c12020183d414094503c2caae0183c402a5
  | 5, 2, 14 => 0x50200a03162828120f0b255412120188c54a090702006e753280c58201528289e04018c541409328b02ca4f0400c626350502596582ba8849e08018c5414094983c2ca0a0480c1f045050249657582828120201bc147c020183c40a0a0832c380f5
  | 5, 2, 15 => 0x5018100501a8288c040183d41409040901ea090430c062a5630240403172828dc0316081408030788054a0a048101e165048201e1631a8286c1c07b794144f1101406a21048201e165050246e0307a8407c080e0b1404030b8b040a090400cfc5f5
  | 5, 3, 0 => 0x40e40a0307a828100360881442098400c1ea090400c78bd53c994060f1028f812031608d414080183e0ea09041600644505048062310282886082c15d414098304806a0a048200705505024063116a82472a10785947c093800c58a0a041bc0a035
  | 5, 3, 1 => 0x526010031e28255c0307a3d414098600c1ea790400c587850502186031028261603078a950e093280c1ea0a2180c1e23505024062e4aa93c1c08018c5414100407058a090400c306450489c060f152828701c07b794130a0183c54a0a04c24060f5
  | 5, 3, 2 => 0x5164060f10282976080280d412c70183d7aa0a1380c1e20505440100307aab09e08018c5414050785846a0a3b0219e0f505020065c87a8c01208018c5412650183cc6a09010b02c2a505024060f872828200f8688d414090200c5ca0a578200a165
  | 5, 3, 3 => 0x5444060f10282410120a80d4144f0880c62a09041607257556024100f0b282810da018c5414101c07078a09042fc063c505008240501a8281222018f140c08018b040a10040e4380f504ac8100378282812be018f1412020b859cea0a2d00c1e205
  | 5, 3, 4 => 0x532c060f10282812260183d414090883c2ca0d04c4c060f505014060f4828202403100a9412020080c2ea0a04820aeb0505024067311a824ca031623d414460400dc6a0a388206216503024063111ab8964270183d414080183e24a0a010b02c205
  | 5, 3, 5 => 0x482006178aa8295e0800871414101b0701ea100403e1a2a50502062163fa828126107859404030b8c440a0a5d80806315080f8701c07a8282002090714140901c5046a090403c2c5f5050e00a0307a8281e1643081486080183c54a090400c1ebd5
  | 5, 3, 6 => 0x5004380f11a82410031627541208018b054a080283c2c2a5048fc060f152824100f0b1a9564270183d62a000d820060f41f020062c10282072050195d414100407100a0a0489806a0503020067218a828100501c5941a090415d60a0a0480c58945
  | 5, 3, 7 => 0x502410038c291412082c00d4140901a0046a4f59020062e505024b057482824060f368a9414093284806a06048202ce7505025a60307a829c8080295d414550785840a0a04820af1750502006722728241c0801ac1414050200c58a0901000060f5
  | 5, 3, 8 => 0x3024060f16a82812082485958c4f041f062a0604820020350502006d71028241003398a9412650183cbea0a0400c58205050fc060f1028281000018c5414093080c5ca0a279dc0631504b94060f6b282812382c15d414090130c06a0a2e820b0575
  | 5, 3, 9 => 0x3100060f10293c0c081885940c090100c58a090400e282a50400cfc2015282404050185d426090104806a0a0482002c4532814060f1528289e85018c5414093b83c2ca4f018c4462a58d020060f47a82813190183d41238018f054a3902810060f5
  | 5, 3, 10 => 0x5024062c55a82820080e26d554090400c58a0a0407078de5050e0063c102828dc050183d4144f041382ca0a8d814060f5050250a0f0b2b188c083e03d47c090400d2ea00048200618405020067310282812f00b08d404050183c2ea0a0480d6c235
  | 5, 3, 11 => 0x2f0200a0307a840ca1c078a94120801a0054a0a049dc062e50496072042ba82812221605941409042082ca091b00c1e2a5712c8100339a828105c0b16d412ae018b054a0901048062a50502410560b2829b0033588d41408018c638a08008701e2a5
  | 5, 3, 12 => 0x1f02404031628f870030788141410370701ea0a01048062050512c0a0307a82812190183d414098e80c1ea090183d202a5050240857582840041c0785d412080900c3ea0a0480d3623504994b05715282812031e21956408018b162a0a0401406c45
  | 5, 3, 13 => 0x30200a0307a82410f00b0a9414081203dbca090400d6c2a505024060f16a828243a018c5410390901406a06048200a03505024060f8fa82886020183d4140801a0040a0a049b8b05758f024100307a8286c03078814ba080183c54a3e040701ede5
  | 5, 3, 14 => 0x50080a0f0b28253c080b859460090400d6aa650183c40d6504820060f902b89640801a014144f0280c46a092f020b057549020060f1028240803160a9412b21380c1eb1e0482006a050500c5c23102828200207c354140307a4040a910405c2c205
  | 5, 3, 15 => 0x91024100307a82444030798d4140925960aea09044841ed65080f8101c1e282810030b851414080195c28a2104888060f5048202a0f0b2825a6030798d4149f018b040a0a04014063c56c020066b152828101c07b794144f040c42ca0a1c00c1e205
  | 5, 4, 0 => 0x3024b00401a8400c080e03d414460403c2ca06048080631505010062c1028f81270018f14120801a6c54a090400c6a0f50403c2c2015291412082c15d44208018b040a41040701ede505021e01610282810035b081410030788088a0a048e806a05
  | 5, 4, 1 => 0x502404038a282812260900d414091380c58a0a2799406315050241e1654a82812222c1c9414100407078a0912820240351f0200a0307ab89640801ad940c0904160aea3e0480c782350502410da01a8281202019cd414099180c1eaba0302006315
  | 5, 4, 2 => 0x80f8101c07a824040307c9941c08018b040a0a01004380f5278200a0315282812031e08d4c4090100c1ea0a0480c1f25505490100318a820062e100a9414090400c34a0a048205c1651c810060f102828125a018b14140801a6c40a0a0200c1e145
  | 5, 4, 3 => 0x5024b00467283410050183d41410040901ea1059022000f50504070120e2828100501a81414091104806a0a938200a03500028102407a0249603078a941409160590ca0a04160ae5050483810586228f812082c15d414090100d00a0a04b2c062c5
  | 5, 4, 4 => 0x502404f00b2828120201ad941409018f128a090405c2c6450512c060f1028288608018b1414d80401406a0a1100c627f5048482a2b01a82822031608153c08018702ea4f0100c622a52f020060f102828060f11941414099400c1ea13048081e165
  | 5, 4, 5 => 0x50200a2c0b2828123f018b1414d80100cd6a870480c1e86504838101673a82810039496d414100407140a090400c789d522820060f10298812021605941208018f054a0a08020590d505048063111a9e4060f4308148210040701ea3e0400c78205
  | 5, 4, 6 => 0x5020063c102828120201a6d4120e0400406a0a0400c632d50502406a011aac81003800b941208018b91eb2c048200617521820720307a828126701a0141409044ac06a410480c1e23504820b07c71a83412082c15d414090183c66a0a04ca8060f5
  | 5, 4, 7 => 0x5119480307a8001409040a1010390283c2ca0a04a901e1650400c1e50152828129f01869414094f8b82ca0604900062c504b1c060f152808065c0b881414090400c0ea0a04cbc063c5050200a030ba83412030788d47c090183d28a0a0480c1f2e5
  | 5, 4, 8 => 0x5502410031e282812112c00d41402018b840a080900c622a563020f82c1028289e2201939414090183d28a09040d41e8d58f024101201a8289e089800d4149f0280c1ea4f0308806315712c810031e28259203078a950e093283c2ca0e0400c62205
  | 5, 4, 9 => 0x5041261c07a828120307bed47c091c00c58a0a0404838de51c815420307a82812080781d412b2043c02ca095902006b6505020021c162828b40f0b08149e9e0400c2ea095700c1ed65018b046201528289e020280d40c091103c2ca0a04a28b0575
  | 5, 4, 10 => 0x5020b005392824720f0b08d47c090100c78a0a04b94062c5710bc040307a82404580b859414080a81406abb228200631504820061798a828129f2c15d522090400c30a0a3383c2c2050482006a0152828209f0e03d414091b00c58a09040482a165
  | 5, 4, 11 => 0x70200a0307a9041003078814145d0400c58a093280c58d653102410d20b282813340183d41410020701ea09070200a035048201e165ea824100307ccd414101c03e1aa090400e642a53600c1e20152828120316241414090900d0cac60480a000f5
  | 5, 4, 12 => 0x48e4060f48282810240e03d412081605854a091f83c2c2a50502404031e293c10bf018c5412030788cc6a0a27af80631510824060f11acd812080183d41208018b088a092c0e54257505024060f9aa8341003078814140801a8040a000101406174
  | 5, 4, 13 => 0x501408032ba8407c0809071414099c00c1ea1007020380f504994060f5ea82410bf07859444030788054a0a0407092de59b820060f47a82812be078594ba081c80c1ead9048202e16503024800318a828100501b8d414080187462aac04014060f5
  | 5, 4, 14 => 0x41f01e2046aab020080e03d4148a0183c40a0a0100c1e505048e40803162825ba03078a9410050183cbea0a048200e575052b8060f102828b0052b88d40c09041602ca0a4c020062e505020581610282812583908d4120e04160aea0a040701f175
  | 5, 4, 15 => 0x5024ce031e28280412018c5414091c00d00a093600c1e8f5040e41e1610282a7408019ad5c4060400c62a0a08020e4315050244403172828100f0b05140006040140680a9c820063155602410582baaa01202018b15c4b2040b02ca0a3b03cea235
  | 5, 5, 0 => 0x3c824ca0307a82410587b85d414096580c78a0904160ae5f50500c1e9510282812120188d414432580c1ea0a0405a2820505040c21c07a828100318cf14f2090400c5ca0a041c86216505194062c10282910080280d414930183c40a090400c1f3b5
  | 5, 5, 1 => 0x48081e164ca828121907859410580295c54a0a2e820071650480c1e232fa83412020183d412082c1c854a097283c2c2a50400c1e2031a828120201a81414090425c2ca0a0484806335050201f0d6f28841003078814125e0400c58a4104808060f5
  | 5, 5, 2 => 0x50244e0307a9d8100f3a8a940a030788c54a4504820062c5050d81e16102824700f0b0a949e081c81406ac604014f80f51ca84060f1028289e03188b555e080280c54a09041602a0350500c62233fa824100318911414096a83c2ca0a0492c062c5
  | 5, 5, 3 => 0x24103507a02820081e4354c4093700c1eaba59020062e505040101c24a828123a07859414082c1c840a0a080201e0c5048201e166828247e033e03d414098580c1ea0a0483c2c2d5590227c0307a828120801cf54000a0403c1880a04950a6235
  | 5, 5, 4 => 0x4844060f15282824050200d414091480c1ea0a0480c92235051c4100101a8241012018a9412020185cd6a0a2780c6286563024103507a829768a018c54604f0400c62a0a048e0069b50100c58201528285e0801a01414380785840a09258e4060f5
  | 5, 5, 5 => 0x482072031e282404390785941003189fc54a4f0300c62235080f8100f86a82820080e159550090400da4aac0400c1e205050200a0329a824b057118a9460090403c2ca100e03c462a5
  | 6, 0, 0 => 0x480c1e2c118a9815410400c1e206055001003078818000a21820060f5050246c0307b79814090100c1e2e6050253e0307ac58203e04820062c605024113f018b198c09041f01e2c604abc1003160a99740a04820062e6050241003079418003e04820062c54893c12080185d8000a0404806205
  | 6, 0, 1 => 0x278241003078a9814090450c062c65302812080183d814af0400c58206050241003161d5812022c0e4060f60502404034203d814db04820b0036050241003161598000a080201f0d5051d8100f188598154204820062e605020062c690818f20a04808060f605024b00307a19814090100c1e7f6
  | 6, 0, 2 => 0x5024040307ac181403078b046206630281208018b19b20a04820062c663028123f0183d8141004820062c60502410030797d8000a0482006d7505024700307b79814080900c1e316a202812080183d8000a04820062c5000281005078594000a048fc060f505024062c1188188a090400c1e576
  | 6, 0, 3 => 0x4a601003078a98154604820b00360513c100307881814090400c58536000181208018c5414090400c5816605024040f2b859800090400cfc2a50513e8a08018c5814080280c1e2a63e828129f0183d814091100ce40f6050251008019ad814090433858166050255e082c31180c090400c1e576
  | 6, 0, 4 => 0xa2820060f100a9a920a04820060f605024060fa408d814760400c1ede60802410390183d8000a048e0063c57102812080900d8140800814060f6050201e16101e19b63004820060f605020b0050183d81547048201e1660982820080e03d81409043f0060f6000281208019cd414090400c1ea06
  | 6, 0, 5 => 0x53909e08018c5800c6041f01e205050201e16510818140807858405b604820062c15265814080785840de62781812020183d8000a04820071450502424030e08d9c44f59020060f605024dc0307991814080183c414a65302812087b83d8000a2780c6223504820067c07a3581410048e0063c6
  | 6, 0, 6 => 0x5040120f0b08d814b20400c582060483810036203d87c090400c1e5760502410c30187181409578202ce760000c1e23100a94120807858548f604ac81003078b98154b048201e16605040101c078a9812081c80c1e166050241e163a88d814096780c1e236488281003078818260a0480c1e236
  | 6, 0, 7 => 0x400c1e2c100a98154e04820060f605024105801b498140907859ce2360002812020900d414090403c581660513c0c08018c58144f0400cf83160504010580e03d814e4048201e166050269a080183d8000a04004380f563028120f0b08da980a048205816604820062c100a98140904160ae2a6
  | 6, 0, 8 => 0x504012360183d8c40a0480c582360482006f1078a98000a048200680505024100316549814091100c1e206050241003a88b18140801a9c1e2060513c1222078598000a048d8060f563024107c078c5aa00a0400c1e206050268a08018b9a9e0a0400c1e206080f812380183d812af0400c622a6
  | 6, 0, 9 => 0x2812031708d4000a0480c1e9050502402030788d9220a0480c1eab60024412080b8594147104820062c60002812e50183d414090400ea80f605018120807859814dba9820060f663028120801a01814094280c1e3160480c1e31118a99500a04820060f605040120801a01814095782002036
  | 6, 0, 10 => 0x50200729078818000a04a7c062c50013c1003188a9414080183c40d6605026b2080183d814af0400c6220604820060fa40a9814090400c1f58600028ba080183d400093280c1ed6505024ce030e03da98790400c1e2060024812080183d4155704820060f6ab02812080183d81409aa820060f6
  | 6, 0, 11 => 0x281208780594120807858ea2a605020b0050185d81208019f01ee3600028120801ad9414082c01406576048219e03078a9826090400c1e2a605024ca03078b1814d804820581660500c1e311188181408ad00c1e2060482024030e0a9a988704820060f60502410033594d814090403c9c166
  | 6, 0, 12 => 0x48201e16738a98000a6c020066b504820b039018b1814090400c6253663024100f0b0a9814090400d082c608024100f0b0a98000a04810062c5050247003078599220904160061765302812040183d800090403c2c2a50510c100307ac1814090400c1e8d63c8281208018b1814090400c587f6
  | 6, 0, 13 => 0x5040100f0b0819220a049b8062c600028120801a6d414090403cd616600028100f0b0814140807858ea206310241003160a98260a0400c1e2060557412080183d814090400c58b06ae028120807859ab60a04820060f63e82812610183d8143e048201e166630245e083e03d814bb048201e166
  | 6, 0, 14 => 0x502410583903d800090400c5c2a5050255e080280d814080183cf45b6051600a040183d8155f04820060f6048200203078a9814090405c5816604d781c080183d814090415c5816663028100f0b0818141004820069b60502410580295d812082c00c1e2a60502410031e3799c40a0183c46206
  | 6, 0, 15 => 0x513c12082c0598c40a0400c58206051d81208079d5814090280c1e23608024ca03078a98000907020062c505040061c0788d800e2590201e165052bc10050183d814094500c1e5760502410030e0b1ac40a04b54060f605020060f10585814090400c5960605020b0050795d8140807859ce206
  | 6, 1, 0 => 0x278181208018b1814090183e1a2360802404030785d814090400c1e646b302810050183d8141017820060f60502410032e05d814092c00cae236055941208018b181003078c4402a60502410032e15d812020183c582a60559012080183d812081c80c1eb0605024100f18859814090403c2d636
  | 6, 1, 1 => 0x3c820060f0b8818000a278200a035b402812080785987c090400c1ede653028120801b8d812650183c2c2a605040126e0183d8156704820060f6a10241003160a98000a0400c5c20505025080f0b08d814090403e2c1660546812080183d9740a04888060f605020020307881814082c00c1e206
  | 6, 1, 2 => 0x6d8241003078a9a980a048202403605008060f1608190e090400c1e176712c810580183d8fac604820f80f60482072030e03d812020183c2e1660502410540194d9c40a27820063160502407000788d814094f80c1e576051c41208018c58000a3280c1e205050240403160818144f0499c060f6
  | 6, 1, 3 => 0x28124b0183d414090200c1e576710281208078598154004820062c605508100316081814090183d0c2060513ed408018c58140957820b05760502410120183d814093700c1e1660513c12cb0183dad2080183c402a605040121c0788d800e259020062e505026d208078598141057820380f6
  | 6, 1, 4 => 0x5024040307d21814090404806a0643824100307a3581409b50201e16605026d808018b1ad00a04820062e6080f81208018f1814090e03c2c236000f81208018f1414092c03cae236050241003189fd814090400c1ede6055ac1208018f1814d80400c382c605024ca03078c59c4080183c402a6
  | 6, 1, 5 => 0x801812080183d812080183e1a2a605024105407859812082c00cae2a605024041201871813530400c1e2a620824100307b798156d04820060f605020b0120280d8000a2780806315048200a03078a981409178201e16608020061c078a9814090400d083160536c100307881814080183c627f6
  | 6, 1, 6 => 0x504012086203dad63e04820060f60400c1e20152c5814030788c407a60504012020785981409b7020060f605024100f0b2c59c40a04820062e6000281208018f1400020183c402a504821080f0b0a9812af07020b003605024105801bd5814090103c2c7560502404cf0183d8260a04808060f6
  | 6, 1, 7 => 0x5024100f0b5c1814082c00cae20603024100307859814090103c2ce7605518100307881815420482194036048200700078a981409019c81e2360513c1208018b18120e0400c1e576630281208018f1814090405c621660502410312b8598141004820063c66302812020785981409045bc060f6
  | 6, 1, 8 => 0x49600803078a9812020183c622a6050244e080183d814090400c7816605021080f0b081814090400c920f60502564082c15d813450400c582a6310281202018b1815420482006976000241c08018c542009040701e2a6688281208018b1814091c00c380f63c828100f0b081814082c00c2e206
  | 6, 1, 9 => 0x5024100307dc9ae20a04820063c6050241003172c5812080e03c2c2a6050253008018b1814090400cfc0f6000281202018b95220a04820062c60502007000788189e0604900060f60031812083e0b1412082c03cae2a605024102c0b2898140901004060f6278181208018c594cc604820f80f6
  | 6, 1, 10 => 0x5020060f690819c4b20400e000f605160080307881814020183c6220604820060f6b2658140904160ae206055141003160818000a049681e1650502411730183d8fa0a048201e1660502410120185d80009018b0462a5080f812080183d89e060400c1e3162782410390183d8000a0400c1e505
  | 6, 1, 11 => 0x5024100f0b5d5814e404888060f60400c1e203d0a98144f0483c2c23605020380f0b0818000a04048063150002812670785941408019701e5b60502072050183d814082c03cae20605026e8080900d87c090400c1e1660482006f70785d814090400c1e566b102812082c15d814090400c1f156
  | 6, 1, 12 => 0x50241003163598004104820060f53e8281208018b981265018701e2a600024d803078a96c40a0480c1e2366c82812080183d81208019c81e2a60504012080183d81409018b0d623605024100f1e05998c0a0499c1e166050251008160598000a018b046205050244403078b19c40a04a7c1e166
  | 6, 1, 13 => 0x5024dc030e03d81408019f0582060502411300183d8140933960060f60502406311608d9c40a0100c1e20648828120f0b08d8000d04820060f504de41003078a98140904568062c605026f0080785981202018701e17605024100307ddd8821004820060f600028120801a814157604014060f6
  | 6, 1, 14 => 0x5024105407ac1814100100c380f648820060f0b88181409a28200697604820067e15359814092580c1eb06b882812080183d9c40a04a7c062e6030241003079fd81409040482a0363c82410033e03d814090416072576050241003bd03d8c40959020062c64882410030b88181408019c81e206
  | 6, 1, 15 => 0x256408018b9415790400c1e20604a7810030785d98c0a04821ee0f605026bc080785981408019385820605024100f5a8598140901160065760504012087b83d81408018702e316a60289e08018c5814090400c1f7b6050247e080183d8140901014060f60502596580183d8144f048e0060f6
  | 6, 2, 0 => 0x480c1e57118a980008018b0402a50550810050183d8000a048205816504820060f100a9812080183c557c627824100f0b0a994c0a048201e16604821f203078a981409040b02c7560502410cf018b181409012101e166098281208018b1814090400c1ebd627824100307911814090100c1f0d6
  | 6, 2, 1 => 0x560012080183d81409045fc062c605020060f1026581409040b02ce7605020b0031016d8144304160060f605024100307df9ac4090400c1e2a663028120816059814090100e000f60002812ae0183d5c40a0480c58236050401208160598157d0400c1e20604820062c358a994c0a23020060f6
  | 6, 2, 2 => 0x500cb80f11881b020a04820060f6048200631160a9922090403c2c2a6050264e08078598144f0403c2c20605024102c2985980c090400c380f663024107c07a359220a0482007166052bc10032e08180009041f01e8d53102812030788d8000a1100c1e2050504012020e03d814090400c1f526
  | 6, 2, 3 => 0x5d02812030788d812080183c55826050257c03078c58144f04888b00360550820080e03d814090400c383c605024041c078598140904004062c6b1028100307881814092a00c58236050241058018b180009040e41e16505020b0050785981409011601e57605020062c35881814030795c46206
  | 6, 2, 4 => 0x50241003079fd81408018c45820648828100f0b08189e090100c1e1760560c12080183d8144f04820a803600028120307a554140604820b00360536012080785981408018701e3c605040129f0183d8154204820b0576000281265018b1412085f80c1e31627824ca03078a9814091100c1e316
  | 6, 2, 5 => 0xc302812080183d814090100ce40f6710241003160a98141004810060f605024100307e15812082c0e4060f605008060f101e9814094f80c1e166050253c0807859800090400c1e6350513c126e0183d9c40a4c020060f60008412080183d414091b020060f605020060fc2081812ae0183c54996
  | 6, 2, 6 => 0x5020078907881b100a04820060f6055a4100316081814090200c1e16605024100307c3d814db04820062c6310241003078a98140957820b016605020720307881814090400c1eb06048201e1615359812080183dea2a65d24412080185d814090183c58866050270e080183d87c090400c380f6
  | 6, 2, 7 => 0x4820a803160a9814bb04820b0036ab0281208078599c40a0400c5820604820060fc60a98000a041600a5750400c1e57100a9810032e03c402a60002812082c1c9414092c03c2c23605024105c07859814090462c060f60502714080183d812b20400e000f6050241154078598154504014060f6
  | 6, 2, 8 => 0xa621c1208078598c40a0400c1e20605040123807859814090400c92de6053601003079fd974090400c1e2a6000240403160a941a090400c1eb0604820060f0b99195e0e0400c1e20600028123807859414080183dea206050241003c683d814090403c2d58663024107c07b8d8000a578200a035
  | 6, 2, 9 => 0x5020a80316081814090400c590d605020060fc6081814080280c1e2c605024100f0b235814e404014060f62781812080183d81409a9820062c605024100307c5d8154604820062c6050241005018b1814100400c382c605026e808078598000a3b0201e755080241c080183d8000a0280c1e235
  | 6, 2, 10 => 0x50240403161ad8145d04160060f6050268a082c15d9740a0400c1e206000280403160814140904640062c60513c1208018f19581004820060f6048381003078598140904210581660513c120207859814090400c598f6c702812080183d81410a2820380f605024b00307a41814090400c38a06
  | 6, 2, 11 => 0x28201c0788d412081c814060f60002812110183d414086783c2c2060504012080900d94c0a04a90060f605024102c0b2c18f2090400c1eb16050241003800b18000a04820240350502410032e1fd814080280cf80f6b102812020183d814093280c1e5760502470580183d8000a3882006315
  | 6, 2, 12 => 0x539020080e03d9220a048081e1660536010030e03d812082c03c2c2a600028060f4308141409a0820060f60002812582b88d414090400c1f9365d38964080183d8120801e481e2a605024100307e45812082c0e406576050253e03078b98141004820382c605024105801c5998c0a0482024036
  | 6, 2, 13 => 0x1f13c12080183d81409b6020060f600024ca0f0b0a94141004984060f60502410030bac1814090400caeb060539012082c15d8000a0400c627f505025e8080183d814030788c405b605024b004018b19220a04820063c605040101c078b18153704820060f60002410030797d414090100c622c6
  | 6, 2, 14 => 0x28aa0307881414090403c2c6460565812080183d814090183c628660539012030788d8140801e481e206ca82812080183d800090103c2e165108241003079fd8000a04820a85350513c120801ad5800080280c1e2a5000241003079a97280a04820060f6050201e16100a9814090407058166
  | 6, 2, 15 => 0x5024100f718599c40a04808062c604994b003078a981408018b0407a60482024150183d8140925820060f60513c12080183d812082c0e41e57604808060f2b8a9814093380c1e20605024100307e61812581c810060f6050241003cb8b1814db048200631600028126e07859414082c03c2c206
  | 6, 3, 0 => 0x5024100f2bac18c40a04808060f60502410120785981410048200649600040101c078a9414094f80c380f604808b0030785d814094980c380f66882812080183d8000a048200649505024100f0b1e18140957820064e605024080307ac1814090400ce42c6cc82812080183d90e090403c2e166
  | 6, 3, 1 => 0x13c0c08018c54100307880b62a605026f208018b18144f041600a03605008060f2b881814090403c2c5b605008065c07881814d80480c5823605024100f0b3798140904668060f6000281208019f94140937160060f60002410582b8a9414090183c9c23605024100307d29814101c00c380f6
  | 6, 3, 2 => 0x720241003078a980006048201e165050241003691ad9b20a04a14060f60497810580183db360a048201e16608024060f118a98000a27820064e55d02812020183d81409042106216605025100307bd5814090200c380f6052ec12082c15d8140901150062c66304012083e03d814101f020380f6
  | 6, 3, 3 => 0x50219e03079e98000a04888062c50504012380e03d89e091100c1e2a60502496580183d8140957820066b605024100fce059814e404820e40f6a802812080183da9e0a04820060f6050401208019598000a0400cb85b5052ec12030788d812080183c582a60002810582b8814000a0482006565
  | 6, 3, 4 => 0x513d3c080183d8c4090400cf82c6050241003160818144f04820581660502410fd07859814090183cd62360400c1e201523d81409440201e1660504012081e059814090403c2c8f60567412080183d9c40a04820061a60480c1e16118a9812080183c54f66710281208170598000a0482078165
  | 6, 3, 5 => 0xa61e412080183d814080183c5820605024100307e7dac40a04820062c6051755e080183d814e40400c1e206490255e080183d9c40a04014060f605508120801b05814090195c5823663028060f11881814090400f3c2c605024100318b49a980a0400c58206050242203079fd814100183c46206
  | 6, 3, 6 => 0x50240458078598126c0183c54d660500c1e16118818144f0496006236710256408018b1814080e03c62166056841208078598140904680060f60502410037883d812080183c9c2a60502410039483d8144f1100c1e2060502410031e0a98120e0400c380f60302410580183d8140807c342c206
  | 6, 3, 7 => 0x502410031668d81409044fc1e16605024100f0b5c98c40959020060f60024410030b881412af0403c2c2a6712c81003078b18003e048201e165488281208160598140904004063c6050274408018b1814060400c1e206055ac1208078598140904160063c60502410586203d9b0090400c582a6
  | 6, 3, 8 => 0x5d8241003078a9814760480c1e236050409e08018c580087048201ea25050241003390c59c40a08020380f6000289e08018c5414080183f4c2060002804050183d4144f04a7c060f6000253c080185d4203e048201e16604820720307881814090400c34b1605024100fd2859b480a04820060f6
  | 6, 3, 9 => 0x281208078594140907858462060502410ca0183d815a9048201e1661093c12080183d814af0403c2c20605024100f0b1d581408019c81e316050241039018b18260a04820060f6056a012080183d814d80400c582067102812082c15d98c0a27820063166c8289e08018c581409d3820060f6
  | 6, 3, 10 => 0x5020061c0796d98c080183c402a605020061c07b7998c0a048201e1666c8281208078598144f0400c62166000288c080183d420080183c402a605020b0030794181410048201e16604820060f358a99b60604820060f60513c12040183d87c0904160060f600020060f100a949e090400c1e636
  | 6, 3, 11 => 0x4de4100f0b0a98000a0480c1ea95050255e082a00d814091100c1e576050245e030788dab80a0400c1e2060002820020e03d414090400c1f61604abc1c08018b18143e0400c1e206052ec100307881814090415006d26630288c080183d814090403c2ce7605020f60307881812080195c582a6
  | 6, 3, 12 => 0x5024100316631814080185c58206050200657160818140904004060f605040e2080183d81408019705820605024a8030788d8140904160060f605008060f1016d8144f04820b072663028120307aa5814080183c41aa604820060f188a98000a04808b05750400c1e16100a989e0904160062a6
  | 6, 3, 13 => 0x278241c080183d814090403f5816605024100f0b5ed81409040701ede6630281208018b99b20a04820062e60504010030e0f18144f04820621663c82410030785d814091c00c1e20605024060f11ac58141004820062e6056ac12080183d8000a0400c383c5000281208018b9412080183e2c2a6
  | 6, 3, 14 => 0x536c120801ad581409046b4060f6052c8100f0b08181a0904160060f604da41003078a98f20a0183c462060513c100f188598140993820b00360513c105801881815790403c2c2060539012020183d8ec090400c1e2a6048201e16152658141004994060f60502406312b88d9740a04820062c6
  | 6, 3, 15 => 0x51d81003078818140904161ee0f60536012082c00d814090400c1fb160502760080183dad00a0400c1e206050275e08018b18000a0480c5886505024ca03078599584f04820060f63e82820080e03d90e0a0480c1e23605020060f8b081814090400c1fae6048201e16100a9814090400c5c166
  | 6, 4, 0 => 0x53601202018b1814090400f242c605040101c078f181471048201e166050240403079398fa0a0480c1e236048bc1003078a98144f04844060f605024102c0b0a98136a0400c1e2a60504012080e0f18203e0400c380f60513c12080900d812089080c1e2a60480c380f118a98001304808060f5
  | 6, 4, 1 => 0x500c380f118818000a04a7c1e16505025aa030795d8140957820063c60557810050183d8144f0400c627f605024100307ec9814090405c2ce760002410030b991412082a00c1e2a648828120801b8d8140904160581660982812930183d9c40a0400c1e20604820062c151918fa0a04822000f6
  | 6, 4, 2 => 0x52ec12020183d924090400c1ef56000281005018b16980a04014060f605024060f1e08d94c0a04014060f60482006312b8a98156a0400c1e2060502410030d03d814090403c5c166080240403078a99220a048202403604820060f152c5814090183c467a6001881202018b1412650183c402a6
  | 6, 4, 3 => 0x5024dc0307881814082a00c1e2060302410033903d814090183d9c23605025c0080183d812af070200631605024100318bd58f2080183c402a60502410010185d8140904004065763c828120807859814090403c2c7f6080f812080e03d81409042101ee7605024ce03078b1812020183c2e206
  | 6, 4, 4 => 0x502404032b8b198c0a0100c1e206050253e580183d814100100c1e20605020060f106d5814090400c1fb4605020060f102c5814090100c1e6b60539012cb0183d81409d9820060f6051c41208018b990e090400c1e2a604820b039078598120801b101e2a604808060f0b0a98000a048101e165
  | 6, 4, 5 => 0x50271408078599220a049b81e16605024100307ee18000a08020382c53e8241003078a9a980a08020380f605020062c101e1800081c814060f505026bc082c15d812080183c5463600028129f018b9414090403c2cb06db82812080183d814090400c1fb660502006171888181408018c4ae206
  | 6, 4, 6 => 0x6313c12083e03d81409046ec1e16605024060f2ba19815a127820060f6a602812082c15d90e0a0400c1e206048202a030e03d8140904000060f60502006c40788194c0a04820b05760513c12770183d81408dd00c1e20605008060f0b08181409dc820060f60513c12022c00d9c4b20400c1eb16
  | 6, 4, 7 => 0x3e828100307881814100480c582360502406f70788d812080183c782a604a201003160a981208018b0548f627824060f118a9812080183cf42a65302812030788d810030e03c402a6000241c0807859412581ca84060f605024100f0b5818140959020063c605020062c1016d8144f048227e036
  | 6, 4, 8 => 0x519812080183d80009040482a0350002410581c95d414090c80c1e6460502422080183da84090403c2c2a604820060f670a9ad00a0482006c16050264e082c15d814e404820062c60302410030788189e06048201e166051d812020183d9a80a04820060f66302812031608dacc0a04820060f6
  | 6, 4, 9 => 0x5024100f0b6f18144f0183c4620605024062c2988d8140904014061763eb8964080183d814080183c407a605024100307c718260a04820240360502410050195d81409018b02c23600028ce0307881414090400c78206055ad30080183d814af041600a03605024040f0b0818144f04888062c6
  | 6, 4, 10 => 0x28126c0183d414080280c1e5760502410030e0b9814580280c1e2365324412080185d814080183c782060002812082bac14000a04820241650513c120801b9d8140604820062c60002404580185d58c0a3380c1e206052201003160818120e04160060f6710293e0307881814090400d08b06
  | 6, 4, 11 => 0x7202410390183d81540048201e166050245e020183d820090400c1ebd64702812080183d815420403c2c20600188120801b49414090400c58736056f812080183d814080183d9c20605020060f106f5814093280c380f671028120801b05800090400c1ebd54882410037b85d814080280c1e176
  | 6, 4, 12 => 0x5d028126e0183d87c090400c1e2060570412080183d81408e000c1e2060502404540183d9220a0183c4620605024105801b8d8135e0400c1e2a605024102c690598140904048062a65602410580183d812080183d6a2a60536012030788d814093380c1e316050277e080183d812081c80c1e2c6
  | 6, 4, 13 => 0x5024b0040195d8140801f081e206080241003160a9814090100c6257604820060f1517d8120801bdc1e2a605026fa080183d8140902810060f6000241003160a9414090100c1eb160502410580900d814094f00c1e236530241003078a9814080183c40506050255e0816059814104c020060f6
  | 6, 4, 14 => 0x6d8241c080183d814e904820060f60557810030788181409e1820060f6052ec1208018b18f20a0100c1e20605020060f5a8818140904160065b60982404030e03d81409090e8060f60036412080185d414094f80e000f67102812270183d98c090400c582a6050241e2c0b08d81410040701e176
  | 6, 4, 15 => 0x4820062c298a98c4090400cf80f65302810030788181410ba020380f60513c12080785981208018b02c2a60502410f90183d90e0a04808060f6ae0281208018b1814090433c1ede60504012220183d8000a080e0380f504820b0030797d8145da2820060f6050255e08019718143e04820062c6
  | 6, 5, 0 => 0x488289e08018c598c0a0400c58206b102812080183d922094f02006176041600a03078a9814100400c582060502006f7078818000604820b0035050241003161ad814080183f8a2060502411c40183d812e50183c548f60002810031608141409019701e23604c9c1003078a989e080183c402a6
  | 6, 5, 1 => 0x5d01812080183d81409bc820581660539012380183d8120ea9820060f66c0241003078a98140944020b0036003896408018b1414091380c1eb163e82812020183d814090400c1fc66050245e670183d8000a04820b0c45054e81208018b1814091100c1e16604d14100f0b0a981202018701e2a6
  | 6, 5, 2 => 0x241e16118a95220a23020060f605024060f11a35814090400c1fa360502411c70183d8000a0433c1e7a548820060f100a9814092c0101e5760549c100307881814094c0201e166055ac120801a5d81408018b0a6206000281003078515220a048201e166050247003078b181408018b02c206
  | 6, 5, 3 => 0x281003390c541208078b02c2a6050240403078f1814060482006316b40281208018b18144f04994060f60513c4403078c5815450403c2c206e402812080183d814090100c1e7a604a781003078a981402018701e2060513c1208018b9814095902058166000207203078814144f0488806316
  | 6, 5, 4 => 0x5025c0080900d8140809014060f600028120801a5d4000a0785846205048207203078c581409b4820062c6055081208018f189e09041607203604ac8100307ac598c0904160f80f60533c060f11881812af04160062a605024040307b398147604820062c60002812086500d414d80400c1e206
  | 6, 5, 5 => 0x50201e2c0b081815cb04820060f60513c120801ac1800090100c1e995710281208018b18000a04864060f504820060f2b8a9812580183c462a605040120801a5d81208019701e2a605024100316729800097280c1e2a5488281208018b9814090400c1fc9605024102c0b0818141004822b40f6
  | 6, 5, 6 => 0x50245e08018b181409078c42c23604dd01003078a981409b5020062c63e82812670183d81409045681e166052bc105801881820091c00c1e2a6050279a080183d8140901870582364382564080183d81409bb020060f60400c1e2015359814090400c1fcc6050255e08188598000a04820b0ce5
  | 6, 5, 7 => 0x289e0818859414094f80c1e2060002870030788149e090100c1e2a65302812020183d8141004048380f6048202415018719c40a048200673604820060f15235814080183cae20605160060f11881814bb0482006316000281203078b5414090183c4664604994060f160a9814083e03c2c206
  | 6, 5, 8 => 0x55d010030788198c0a04808062c6050255e080900d81410040701ede605024060f7188d814760483c2c236050401202018b1b9e0a04820060f605040700307881814090100dee0f6050244403079fd814090400c58b1605024dc03078b18000a040701ede55d02812080183d814090400f9c0f6
  | 6, 5, 9 => 0x50241003620b1814090100c5816671028120f0b08d8144f0400c622a605024080307881922090400c2e646000201e16100a9414080183c408d63c828100316081814090900c1e23605020062c101fd9240a04820060f60433c060f100a9814090433c1e166098281208078599c4b20400c1e576
  | 6, 5, 10 => 0x2820080e0f14120801870582a67102976080183d812af0400c1e6a66302812080083d8144f0400406316050241003e80b18144f041600631605008b0050183d814090183c465b605024060f11b79814100480c1e8660513c040307881814090100c58536438281208018b1814091c00c1e316
  | 6, 5, 11 => 0x48828040307881814091100c380f605024100107859810580183c402a64702812080900d81409041601e166000281259018b1412080183c546460536012020183d8fa0a04820062c605024060f0b2199c40a0482006806048201e310b0a9814090400c1f2d63102812081605981409a2820063c6
  | 6, 5, 12 => 0x4820060f47b59814094f008060f65302812670183d8000a049941e1657102812031708d8000a0480c782350018812020183d41409e9020060f6030241003078b1814760400c1e3167201812080183d814090400c1fd16000281208018694144604160060f600028120817059634090400c1e2a6
  | 6, 5, 13 => 0x5020060f1074d814090103c5816671028129f018b1812080183dc62a60002810050183d4ec090403c2c2a60513c12031608d814090400c587a62781812220183d9740a4f020060f605020061c16081814100480c782360002812084239d4000a0499c062c504838100307881800650183c402a5
  | 6, 5, 14 => 0x28dc0307881412080900c1e2a6052bc10030e0c5814080183c4064605026d20307d8198c0a04014060f6000407c080e03d400020183c2e20505020065c0b8818141004014060f605020065c2b8818156b08020380f6050201e310b08198c0a0499c062c6053901208018f18147104820b0036
  | 6, 5, 15 => 0x5024ca580183d8203e049c0060f604820060f2d8a9814080280c1e16605024100f0b6c5812080183dbc2a60502404032e03d814090400cf83c6050241058018b9812650183c622a60500c380f1888d9c4090403c2c2a605508120816059814db278200631643828120f0b08d9c40a0482006b66
  | 6, 6, 0 => 0x510c12080183d87c090400c1e2c6050202403078819c83e04820060f605024dc03078c59740a04a7c060f60002820080e03d415690403c2c20605027a808078598203e0480c1e2360536c1208078598154704820060f6050241058019fd814080183dc6206051d8100f0b0819220a0480c58236
  | 6, 6, 1 => 0x5024060f3a88d800090103c2c2a505024040307a3581409af020062c605020060f51081814080183c405b66302812082c15d814080183c40de60504012082c15d8000a048200257571028100f0b08181409ea820060f6001e41003079e14000a04820b05756302820080e03d9764504820060f6
  | 6, 6, 2 => 0x502410580b859b360a0400c1e20605026a608078599b20a0480c1e2360551812080785989e090400c582a6530281208018b181409eb020060f605024100507859814095782006e7604a201003078a9820090400c782a6050241003620c58fa0a0482006806710241003170a9800090400c782a5
  | 6, 6, 3 => 0x241c082c00d4000a0103c2c20543824100f0b0a9814026780c1e20663020067c0788198c0a04822000f604838100307bd5814090183dce236050f81208018f1815d704820060f60504012088003d800060400c1e2050539012080183d814bb04820063c60502410037b8b19c40a17820060f6
  | 6, 6, 4 => 0x513c100316081814091d00c380f6b58241003078a9814093380c1e57605220100307881814100400c7820604808b003078a98000a04014061750002810050195d400093280c1e8f505024060f2988d8135e040e4060f6710281003170818000a0400c782050400c380f188a98fa0a048e0060f6
  | 6, 6, 5 => 0x50268a08160598144f57820063160502404030e0b1814090400c1e736000241039018b1414082c014062c64884012080185d80c090400c1e3165302410390183d81409043f0062c62781812082c00d81208019f81e2a6488241003160a98140993820062c605027b0080183d814080080c380f6
  | 6, 6, 6 => 0x4882410030b8598156b0400c1e20600028120307a51414022c00c1e20663024107c078818144f0183c6223605024100307f65814080183c627a605024040307991814090403da416605684100307881814092c0101e166050247003078f1814090103c6216643828100f0b0818144f0480c62236
  | 6, 6, 7 => 0xed82812080183d8000a0484874035080f81003078818000a048b02c235050227e030788181409018701e8660480c1e23100a981409ed020063c657820060f100a9814100480c1e94600028120801bc14003e0400c1e20504820060f3a8a99220a0400c5820605024ce0307a3581409d9820062e6
  | 6, 6, 8 => 0x504012083903d814090400c59dd605024107b0183dbb80a04820060f605024040307b8d81476048081e1666a0281208078599b2090400c1e2a60416072050183d820090400c1e9d60502548580183d8153904820060f6050253c08018b1814090400e002e6080241003078a98000a02810060f5
  | 6, 6, 9 => 0x5024107c160598fa0a17820060f6710281208018f18000a0400c1e205540281208018b19c40a048081e16604820060f298a98140807858407a604820060f0b0a987c090400c1e316050200a0307ac18140901048060f604820062c153598144f0400ce4316052ec12080183d812080183dce2a6
  | 6, 6, 10 => 0x5020060ff00818140801f7c1e206050255e08018b998c0a0400c1e2066c828100307881814092c00c582360502410032e0b1814090400c1fde60550812080900d814100400c1e2060502404030796dad6aa04820060f6048bc10033e03d8144f048202ce7605024040307b798155e2e820060f6
  | 6, 6, 11 => 0x550012082c03d9c41059020060f605020060f0b081814ad04820062c60513c12082c00dbc20a04820060f6050401238018b18000a0496008575000281238018b1414090183c5c236278241003188a981409af0200716605026f20307e31922090403c2e16605020060f738818153a04820060f6
  | 6, 6, 12 => 0x281202018f17c40a04820060f6050247e0307a358820a04820060f64882812190183d8000a278880631504820060f152f58144f0480c1e2d63c82812030788d814090183c467f604abc10581c80d814094f80c1e2c627820060f188a981409ba020062c605020060f298818144f0482002036
  | 6, 6, 13 => 0x513c1202018b19c4b20400c1e1665504012080183d814095782006b06050401202018f1814090403de016600028120307aad412081c80c1e57605027b4080183d812581c80c1e2363c820067c078818140901a101e23600024102c0b0a9414090400c588d6710281202018b98140904160aeb06
  | 6, 6, 14 => 0x50219e031608190e0a048081e166002c8100307ac54000a040480a03500028122207859414090183d602360502786080785981003078805499605024100f0b265814090200c1e2c60539012040183d814093380c1ee36050264e08018c581a0a04820060f6053601208019ad800095700c1e2a5
  | 6, 6, 15 => 0x502411210183d8203e04808060f6488281202018b1812082c00c582a6b102812080785981409040b0d61660513c120307a19814090795c2c23600028102c0b0816980a0403c2c20605008061c078c5814090400c1fca6052ec128a0183d8604f04820060f605024100f0b0819740a049dc060f6
  | 6, 7, 0 => 0x2404030b8b1414710400c1e206048381003078b18000a08020241c52781812030788d81409040c4581660502410030b9ad8120800afc060f60502410032b9ad81408018b0402a60502444580183d8140900af8060f63e8281208018f1812080183c5c2a671025640807859800093280c582a5
  | 6, 7, 1 => 0x5024100307ac5814093280c1e206000293e0307881414093700dee0f60502411c4018b98120801a101e2a6050241003170818000a049b8062c5050240403079d5814082c00c5820653028126e0183d814090400c58646050268a080900d8000a5d820063153c8241003078a9812080183cfe2a6
  | 6, 7, 2 => 0x28120801b054144fa9820060f605024040307b9d812080183d602a6050241039078598147604820581660002812120188d4144f04014060f60502432080183d922090400c38176722b012080183d9b20a04808060f60502470030795d814080183c5c20604d78bc080183d814090400c1fb56
  | 6, 7, 3 => 0x50253e03078c5810581c80c1e206048201e570b0a98140801a101e206712c81003078b98000a04821860350502404030794d8000a0200c1e205050241003079458140904048062c605020b00307851814090400c587862602812080183d9c40959020062e63e8f812080183d814080183c407f6
  | 6, 7, 4 => 0x502410030798d8c40a048201e16605020060f5808190e09590201e16604820061c078a98420a04820060f64882810050183d812080183ec02a604820060f47a65812af070201e16605024100f0b3d5814090400c58a260502411e307859814090400c58de6710293c080183d9c40a0482058166
  | 6, 7, 5 => 0x5024100307f9181409af021880f631024100307991814082e03c2c206cd8281208018b19220a3700c1e206050240803078c59740a27820063163e82812080183d814080183c410f60002812270183d4144f0496008036050409e080e03d8144f04808063161f0241003078f181409090e8061c6
  | 6, 7, 6 => 0x50241003167999740a048201e16600028120216059412020183c402a60579412080183d814094f1b8060f66302410033e0b1814090415058166048201e16152359c4c604808060f6050201e170b0818000604820062c5055ac1208c903d8144f0100c1e316050201e570b0818144f04820b0576
  | 6, 7, 7 => 0x4882812082c15d9c40a0480c1e95627818100307881815e904820060f605020060ff40818000904048062a54882820080e03d814090400c588f604994060f2b8a9814090400c1f7560504012670183d81409b7020062c6000381003078814154227820063160502411e70183da980a04820063c6
  | 6, 7, 8 => 0x5024113e0183d8140901160062c605684120801b5d8140801870622c6056841208018b1800090100c2e315048381003078c5a6e090400c1e2a6050401208c903d90e0a048205816605024ce0307859814093700c1e57600028120f0b219684080183c402a604820b00307b418141004b2c060f6
  | 6, 7, 9 => 0x156b04820062c6
  | 7, 0, 0 => 0x281208018b02cd4c05024100307859c00c6050241003163000141004820062c65331814090400c1ee000502410037b83da980a08024100307b800000a04820062c5710281208018701ee00278241003078a9800a605024100307b02812af0400c1e20700028135e0400c1ec0005024100307ad58154204820b00307ba4414090400c1e2c7
  | 7, 0, 1 => 0x50268a082c00c1ee00050253c080183d80000050241e1611a801220a0400c1e2060513c12080183c62e000536012080183dab89105024100307b8001409a28201e166000281202018701ec0a6dd0812080183dc000004820720307a80014082c014060f60024412080183c54c00050264e080183d8000a27820060f10300014090400c58536
  | 7, 0, 2 => 0x502410580183c58e0a7202410580183dd8c0a04820060f2bb82820090400c1e1770504012080183caeee20513c12080183dc000a04820060f2bb00014092c00c1e236050241003078b054e000502410032e03d8000a04820f80f0b3000140957820b00364882812080183c62e0004820060f153598140957820060f7ab80014090403c58166
  | 7, 0, 3 => 0x2812080187058d4c0502410030e03dc000004994060f152801220a04808060f60002410580183c54c0000028100f0b0814000a0433c060f103000144f04808060f66302812080183d1ae0000024100f0b0a94000a04820060f46b389220a04820060f7050241058019f01ee0a04820060f0b859c000a04dd0100307b0001410048e0060f6
  | 7, 0, 4 => 0x2812080183cb6c0005024100307b79800e205024100f0b302a84090400c1e2070002812080900c1ec0a048200203078c5c140904160060f18bb1814090400c1ee370002812080183dc6c00051d8120807859814090400c1e3115380014082c00c1e2060002812080183cc8c000002404030785d4000a048201e310b300014080183c402a6
  | 7, 0, 5 => 0xa60289e090400c1ee000502510080183d8000a0802410031e300014090400c1e8f60038814090400c5cc00000281208018f14000005024040f0b2b88140904160060f7003181208019f01ec0a04820060f0b289f36c605024100307b800000604820060f5050255e080183c58e00cd82812080183d814090400c1e2c69382820090400c1ede7
  | 7, 0, 6 => 0x407c090400c1ec0005024113f0183d9220a0482006f707b82ad61004820060f7000255e080183c54c00000f812080183d40091050241003163000156b04820060f65324414090400c1ee000502404580183d8000a0400c380f18b00015a104820060f605026e808018701ee00438281208078598000a2782410031630281208018701e177
  | 7, 0, 7 => 0x2812080183ca6c00050241003078598140957820060f18b82812080183c2c7570002812080183dcec0a04820060f16081d8c0a08024100307b8018c0a04820060f60036414090400c1ec000504012080183d8000a0480c1e2310300014af0400c1e2060002812080183cead5c050255e080183dc140959020060f16382813450400c1e207
  | 7, 0, 8 => 0x2410030788054c00052c81003078819220a04820060f2bb82812080900c380f7000289e080183c62c0004820060f152658000a27824100318b02a84090400f240f705024100307859ceee20502410038003dc144f04820060f0bb8289e090400c1e57748828129e0400c1eec605024100307859c141004820060f0b38281208019f01e207
  | 7, 0, 9 => 0x2410581c80c1ec000502410034203d814095782006c407b800f20a04820060f60002812080183cfec00050241003078b98000a04820b003163530140904160060f75302812082c00c1ee00051c412080183d8000a04820062c153028135e04160060f7050268a080183f18ee2050255e080183dc000005024102c0b2802980a048201e166
  | 7, 0, 10 => 0x502410580183caee00a10241003078a98004f03024100307b02812080183cae2a7630281208018701ee0a0802410030e03dc000004838100307a80014090400c380f60002812080183ec0ce205024100307881c000a048201e170b300014090403cae1660024414093700c1ec9105024100307991c000a04820060f58302a84090400c1e2c7
  | 7, 0, 11 => 0x50409e090400c1eeba7102812080183dc000a27824100307b02812080183c407a7b402a84090400c1ee0005024060f1608d8154204820060f18b800140957820062c6000281208018b1a4c0a04d141003078b1c1409af2bc100307b800154004820060f60002a84080183c40c000002812080900d4000a04808060f10302812082c00c1e177
  | 7, 0, 12 => 0x4882812080183c2ce0004820060f160a98000aa2820060f103000140959020062c66324414090400c1ee0000024060f118a95220a08024100307b80014094c020060f60024414090400c1ec000031812083e03d4000a048201e165130289e090400c1e1677102a84090400c1ee0004d141003078a9814090400cf80f163b18144f04820060f7
  | 7, 0, 13 => 0x7102813450400c1ee00000289e08018c54000a04820060fa430001408019f01e206000281203078c446c0005024115a0183d8000a04820060f6b302813450400c1f167050241003078b0d6e00050255e08018c58000a0400c1e2c10302813450400c1e317000281208018b040d4c05024100307881c140957820060f2bb800000a0183c46205
  | 7, 0, 14 => 0x504012080183c54e00310281208018b19c40a04820060f16380014090403c2ce760031814090403c2cc007102812030788d8000a08024100f0b302812b20400c1e5770000010030788054a00000281208078594000a048201e163ab00014090433c060f60513c12080183cfee000982812080183d814090400cf80f18b800140904048061c6
  | 7, 0, 15 => 0x502410580183c2ce0005020060f188818000a04808060f16302a84090400c1eb570513c1208018701ee000002812650183d414090400c1e16153d8814090400c1e5776302812082c00c1ee00000281208018b94141004820b00307b800140904004060f60502410030785c40e000502410580183d814090400c1e5710380012080183c622a6
  | 7, 1, 0 => 0x2812084203c2cc0005024100307c359c40a04820060f18b800140904160061760002812082c00caec0005026a6080183d8000aa3024100307b000140904014060f6000282008018701ec00000240403078a9400e205020060f10300015690400c1e20600029b6090400c1ec910502410030e03dc00e204820060f153000154204820062c6
  | 7, 1, 1 => 0x2812080e03c2cc910513c12080183dc000a04820b00f2bb02812080183c405b7098281208018701ee0005024b0040183d8154204820060f2bb80014090100c1e3160002813450400c58c000504012080e03d814090400c1e203c3828135ea2820060f700028120801c001ed687102812080183dc1409b5020060f18b800000a0100c1e205
  | 7, 1, 2 => 0x504012b20400c1ee0005026f2080183d8009104820060f0bb00014090400ce40f6000281208019f058ce205024100307ac5c140904160061c07b801c40a04808060f600028100307880f4c0a04abc100307859c14090400c380f153d3014090400c1e2c76302812af0400c1ee0a04820b00307ac1c000005024062c11a828200957820060f7
  | 7, 1, 3 => 0x38812b20400c1ec0a278241003078a9c016205024100307b31814090400c1e207000281208018b0d6c0a08024100307881c000a0480c1e5711b000000a0400c582050053014080183c40c00050241003078818000a27824100f0b302812b20400c1e1670002812080183d32c7d7102812080183dc1409a2820060f2bb80000090400c582a5
  | 7, 1, 4 => 0x2810032e03c40c0ab5d0812080183dc14db27824100307b800c40a04820060f6052ec12080183caee0004abc1c080183d8000a04820060f7ab02812af0400c380f70038814090400c58c0004820060f2b8a99220a04820b00307b8289e0904160060f7000281208018c458c0048828120807859a980a04820060f18b82812080183c2c207
  | 7, 1, 5 => 0x513c12af0400c1eee20502410030795dc000a04820b00f0b300014090400f240f60550812080183c2ce0005024100f0b0a998c0aa1024100307b82a841004820060f7cd82813450400c1ee0000028120307a19400ba05024100307b000000a04808062c50002812082a00c58c0005024100307e318000a0400c1e1710300014080183cae206
  | 7, 1, 6 => 0x2820090183c46c0a04d14100307859c00090400c1e2a47b0289e0959020060f700028100307880b6cc6050268a080183dc00000502410582ba8282009a2820060f7000001410040701ea0005020060f101e18144f04820067207b80014090100c1e5764882812af0400c1ee0ab58268a080183dc140904160060f153800000a04014060f5
  | 7, 1, 7 => 0x2812080183c9cc0a04820060f1614dc14090400c1e2c0b382812082c014060f70000122090400c2ea0a0802410033e03dc144f04820060f10380014090183c2c2366302812080183c58e000513c12220183d8141004820060f163829c81004820060f70002812080183c58c000539012080183d800c605024060f11b002980a04820062c6
  | 7, 1, 8 => 0x2820080183c40c00050241003079ad8140957820b00307b800000a0400c1e2050002410030785854c00ae02812080183d814101f024100307b80014bb04820060f60031812080183c54c00080241003078a98000004820060f15282a84090400c380f70002812af0403c2cc0aa1024100307d81d220a04820060f10380014d804820062c6
  | 7, 1, 9 => 0x5a014090400c1ec0005024100307c598140993820060f2bb8001409590201e1666302812080183c62ed9050241003078c5c141004820060f18b80014090400c1e3160002810030785840c000513c12082c00d8000a04de4100f0b300000e259020060f50002812080185c58c000502410032b8b1800c605020060f10353014090400c1e577
  | 7, 1, 10 => 0x28136a0400c1ec0a04820060f100a9c000a0480c380f11b3898c0a04820060f75d24414090400c1eee20504012080183dc00e205024100307b02812b204160060f7055089e090400c1ee0005024100f0b08181409a2820061c07b8001409b4820060f60536c12af0400c1ee00051d812080183d814090400c1e310b3ae8144f04820060f7
  | 7, 1, 11 => 0x28120801b101ec00050240403078598007905020060f10300014090400c2e316000281208018c4aec006302812020183d8000a08024040307b00014090400c1eb160002812082a00c1ec0a04820b00307881d8c0a048bc100307bb8814090400c1e1674882a84090400c1ee0a04820061c078b1c140957d4c100307b800140917820060f6
  | 7, 1, 12 => 0x4882813450400c1eee2050241003078b9c000a04820060f1e30018c0a0499c060f60002812880400c58c0071028129f0183d8000a27824060f11b00014090400c1e7a60002810030e03c40c7d6302812080183dcfa0a08024100307b8289e09a2820060f7001f414090400c1ec0a04820b0390183dc00090400c380f1530010e0a04820060f6
  | 7, 1, 13 => 0x289e0604820060f70513c1208019f01ee004882812030788d8000aa1024100f0b300014090400c1ece60513c12080183c58e0a7213c12080183dc141004820060f1e382813454c020060f7
  | 8, 0, 0 => 0x502564080183d8140957820060f60502410580183d814090400c1e2a6000281208078595220a04820060f60513c12080183d814090400c380f60502410030785998c0a04820060f60504012080183d8000a04820060f50502410030785d814090400c1e576000281208018b16980a04820060f6
  | 8, 0, 1 => 0xa04808060f57102812080183d814090400c1e31600028100307881400090400c1e2a50502410033e03d814090400c1e2c60002812030788d41409a2820060f60550812080183d814090400c1e206
  | 9, 0, 0 => 0xa04820060f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x228812cbfa30000fc0fe413fe3c7c0b3fc1beffe30000fffffffffa30000
  | 0, 1 => 0x6e8bf6dbfe30000fffc00013fcffff4e83f6dbfff0000fc0fe413fe3c7c0
  | 0, 2 => 0x6e880001300f904fe8c00000fc06fbfffc0003fa3fdb6ffff1f27fffffff
  | 0, 3 => 0x173fffe4a104b26d7bed36c030000fc0c1bedba2ffffff8f1f25ba20249
  | 0, 4 => 0xff8f1feffffc7c9ff8c0002c0300000070e0fffa3c580fffc09240fc06fb
  | 0, 5 => 0xfc0c0001ba2f9040000e0da45d0249fe8c0000000ffffff8c000375dfb4d
  | 0, 6 => 0xfffc0927fe3c7c0b3ffe413fa3fdb60000e0dbfe300006c0be413fe30000
  | 0, 7 => 0xff8fff13fff0000ff8ffffdba2fdb66e880003fa3c580fffc0003fe3c7c0
  | 0, 8 => 0xb28c0003f03f904fe8c000005cfffffc0fe411b5efb4dfffc0003fa30000
  | 0, 9 => 0xfe8ff6da4fd06fb00700027fff0000ff8f1f03fa3f9046e8bf6dbfa30000
  | 0, 10 => 0x228812ca45d0249ff8c1b02cff06fb91740927fe300000003fffc0fc06fb
  | 0, 11 => 0x3fffffff0000fc0fe411bfeffff028012cbfe3c100ff8c0903fffffff
  | 0, 12 => 0xff8c1b03ffffdb6ff8ffffc00002490003f6dbfff0249ff8f1f0135cfb4d
  | 0, 13 => 0xfe8fe413fe3c5800070e013fe3c7fb90040000000fff6ff8f1f00000fff6
  | 0, 14 => 0xff8f1603f03f9044c03e413fe3c10091740002ca304b2fe8fe413fe30000
  | 0, 15 => 0x1700925ba2fffffffffffecff0000b3fc1bec0fc06fbfffc1bec0fc0000
  | 1, 0 => 0xffffe41001c0000ff8f0401ba2fdb6fffc000245d0000ff8ffffdba2fdb6
  | 1, 1 => 0x3e413ffffdb60003e413f03f9046e8bfffffa3c580ff8f1f27fffc7c9
  | 1, 2 => 0x6e8bf6d9ba2fdb60070e01001c383fff8c0003fff0009fffff6d801c383f
  | 1, 3 => 0xff8f0403f03f9040003fffeca304b291740927fe3fdb60003f6dbf03c100
  | 1, 4 => 0x6ff80003fffffff91741beffe3c7c0ff8f1fc93000000ff8c000005c0249
  | 1, 5 => 0xff8fffdbfe3fff6fd7fe413fff00000070e0dbfff0000007000effff0000
  | 1, 6 => 0xfffc000245d06fb6e8bf61001c0009ff8ffffff03000000001bec0000000
  | 1, 7 => 0xfffc0003fe3c7c00003fffffe30240fe8ff6dbffffdb6ff8c09240fc06fb
  | 1, 8 => 0xff8ffffffff06fbff8f1f26ce306f2b17c0924000fdb66e8bf613fff0009
  | 1, 9 => 0xb3fc1bef75dfb4dff8f0400000ffffff8f1f03fe3fff6ff8ffffc01c3804
  | 1, 10 => 0x6e8be41000006fbff8c1203ffff904ff8fffda45d0000fffc0924000ffff
  | 1, 11 => 0xff8f1f000000000ff8ffffffffc7fbff8fffdbfa3fdb6ffffe413f5ffb4d
  | 1, 12 => 0x4c03e41245d0249ff8fff13fffffff6e8812cbffff904ff8fff13fe3fff6
  | 1, 13 => 0x9174092401c0032fffc0925ba20000ff8c0001ba2f904fe8c12cbfffc7c9
  | 1, 14 => 0xb3fc12c8000000000700027fa3c5b2ff8f1feffe300006e8bf6d9ba2f904
  | 1, 15 => 0xff8c000245d02406e880002cff06fb007000effe3fff6b3fffffc000ffff
  | 2, 0 => 0x3f01beffe3c5809174000001c383fff8f1f03fe304800070e0fecff0000
  | 2, 1 => 0x3801bc800038364ff3fffffe3ffc4fe8ff6dbfe3c7c0ff8fff13fe30240
  | 2, 2 => 0x1ba2c5b200001bed3a0fdb6ff8c00000fc06fbff8c1b03f03f904
  | 2, 3 => 0x70e0fffff0249ff8f1fec05c0249ff8f0403f03fdb6ff8fe411ba2fdb6
  | 2, 4 => 0xff8f1fc9ba2000000700003fa3fdb6ff8c1beffff0000b3fffffc000ffff
  | 2, 5 => 0xff8f160001c383601701befffffffffd7fed37fffc7c96ffbfffffe3c7c0
  | 2, 6 => 0xfc0ffffffff00000070e0fffe3c7c00003fffdba2fdb600000003ffff904
  | 2, 7 => 0xfffff6dbffff9046e8bf6fc05c02490003f6dbf5ffb4dfe8c12cbfe3ffcd
  | 2, 8 => 0xfc0fe413fa3fdb6ffff1feffffc100b00c0003fe3ffc4ffff1feffff06fb
  | 2, 9 => 0xfffc1beff03fb4dfe8ff6dbfffc7c0fc0fe4100fc06fbffff1fc88020000
  | 2, 10 => 0xffffffffffff904ff8f1f01ba2fdb6fc0fe41245d0249b17c0927fff04b2
  | 2, 11 => 0xfc0fe413ffffffffffff6dbffffff6fffffffffff06fbff8fffd9300f904
  | 2, 12 => 0xff8c1b03ffff904fd7c0003fe3fff64c000003fff04b203f01bec01c003b
  | 2, 13 => 0xb3fc1beffe3c7c0fc0fe413fffc7c9fffffffffe3ffc4ffff1feffffffc4
  | 2, 14 => 0x1700927fe3ffc44c03e413fe3c7c0ff8fff11300f904fffff6d93000000
  | 2, 15 => 0xb3fc1bec0003804ff8f1fc8000f9044c03e411ba2fdb6ff8fff13f03f904
  | 3, 0 => 0xffff0403ffff904007000ec8a204b2fe8ff6d800004b2fffffffffa3fdb6
  | 3, 1 => 0x90040003ffffdb66efbf6fc0003804fffffffffe3ffc46ffbf6dbfff06f2
  | 3, 2 => 0xb00c0003ffffdb6fffce013fff003b000000eece306c000000002cff0000
  | 3, 3 => 0x26cff06c9ff8fffd9b020000ffff1feecff06fbfffffffc0000249
  | 3, 4 => 0xfffffffdba2c5b26e8bf613fffffff91740927f03c100ffffe413ffffdb6
  | 3, 5 => 0xfc0c00000000000b3fc1bedb02f904fffffffc0a004b2fc0c0003fe3ffc4
  | 3, 6 => 0xffff16c8000000003f012c801c383fff8fff1001c380d4c03e413fe3c7f2
  | 3, 7 => 0xff8c1bcbfa3fdb603f00001300f9046c0be412cff06fbffff16c80000000
  | 3, 8 => 0xb3fc1bec000fb4d23f81beffffffffff8fff12cff06fbfffffffecff0000
  | 3, 9 => 0xfffff611ba2fdb6ff8f1fc800006fbff8f1f0244102400003e413fffc7c0
  | 3, 10 => 0xfc7fe437fe3f904ffff1fcbf03f90402800003fffc7c000000926cff0249
  | 3, 11 => 0xb3fc1bec000f90490040003fff04b2ffffff13fe3fff600700027fffffff
  | 3, 12 => 0xb3fc1bee45d0000ff8ff61000000006e8bf6dbffffff6fffc1b01ba204b2
  | 3, 13 => 0xfffffffc8a20000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1bb71c7fb82020384ed860183878030ee58e31c0000038eed8e0fbbb638
  | 0, 1 => 0x2eaad6dbbe82020fff1a187228682008a08083ffc2020f84ff8631c3c7c0
  | 0, 2 => 0x2ea080833c469c73ee080831ec49e7fffed8e0fbbb7bec71f1f07e3bfe38
  | 0, 3 => 0xc11f7f7f5b94bae291ad144c139618f840871cbaab5f7c70f3f24ba96a69
  | 0, 4 => 0xc70f1f1f1c7cfc1ffe08080dd797df38f0e0ff183c780fff081841ec01e7
  | 0, 5 => 0xf84ed860baab43038e0e0fb4554a4906000000003dfdfc7112104791238e
  | 0, 6 => 0xc71001071c7c7c730e1279cfffb7ff38e0c0f8fb82020280ad043ff82020
  | 0, 7 => 0xc70f3f1fe382020c701271ca2ab4302ea5a8a018387803ee08083003c600
  | 0, 8 => 0x30ee58e3e13b618f8e08080047dfdff95ff964a02b410fff0879f1800000
  | 0, 9 => 0xfeeffefb5fd4bef38f0a0a7ffeb430c71f3f04e3bb6382fbad7dce382020
  | 0, 10 => 0x20aa50c34114a08c7000703c7fde79104408231c142000001271c1a801a6
  | 0, 11 => 0xe5e7bff82020f84fd860beeb5f706a0069b1c041c0c7050900fbbb7be
  | 0, 12 => 0xc70e1803e3ab430c70f7f7c0014a49000f7e7bffd6a69c70f18033c469c7
  | 0, 13 => 0x3eeed8e31c2858038f0a09f1c3d7d8d0452820003d7d6060e1800003dfde
  | 0, 14 => 0xc70f1e03fd7ffdfc801a0031c00180d1552820c3b9638feeff8e30000000
  | 0, 15 => 0x1100104babb7befffff8e0c38002036ee5ef80280020fff0879c1ec0020
  | 1, 0 => 0xfff1a79ce3c2020c70a1003beefdf7fff1a79f4544841c70f3f1cbaab430
  | 1, 1 => 0xf7863fffb7be0001271fe13fe592fbad7df003c600c70f1f075d7cfc9
  | 1, 2 => 0x2eaad6c0baeb5b738f0e0e0e383838c70e1803ffc2829fffad6d8e38303e
  | 1, 3 => 0xc70f1803e12b410071f7f7fc3bde38d7552f3f1c29596000a565bc13d618
  | 1, 4 => 0x2fb08083fffb7bed15f79671c38780c70f5f433c42000060000030444841
  | 1, 5 => 0xefafdfdb1c3d7d6f95ff863fb8202038f0c0dbff8202038f0c0e3ffd6a28
  | 1, 6 => 0xfff0809f4554bcf2e0ad6430444841060e5e7be1020000000071f0444841
  | 1, 7 => 0x38e080800038600000f78631c10200f8eff8e3fffffbec70529241ed4bef
  | 1, 8 => 0xc70f7f63fffb638c71f3f2482b9630f15f7964003979e2eaad6c3ffc2021
  | 1, 9 => 0x37fe5fff7d56bcfc7010000003dfd8c60f1e00fbbb7bec00f7860e3c3030
  | 1, 10 => 0x28aad0c00039618c70a1003ffc21a6c70f7f7b4540000fff488a3047dfdf
  | 1, 11 => 0xc71f3f1c1c401c7c70f5f7b1c7c7c7ffeffff8e3bb638fffad0c3e57fe59
  | 1, 12 => 0xe00861b4514a48c70f7f63fbbffbe2eaad0c3ffffe38c70f5f43ffbf7fe
  | 1, 13 => 0xd1552820e3c3030fff0879ca282020efa08080ba82020f8ead0c31c7cfc9
  | 1, 14 => 0x30ea50c0003961810502027dbbd7b8c70f3f3f1c401c72eaffef8ba821a6
  | 1, 15 => 0xc70007034554a48efb08083c3bde3838f0809ca2bb63030ee5ef8003d7de
  | 2, 0 => 0x7a0079b1c38780d0452820e3c303ec70f1f1f1c0018038e0c0e0c3b9638
  | 2, 1 => 0x7a00798e383838cfb1a79f1c7cfc7c60f7e7b1c3d7d8c71f3f1f1c00040
  | 2, 2 => 0xc711271c9aa95b000052f3c3a821a6c70101001ec01a6c7000003e17fe19
  | 2, 3 => 0x38f0e0e3ffc6861c71f1f1c1c401c7c70e1803e13ff9ec701271cbaab5f7
  | 2, 4 => 0xe7af5fc0baab43038f0c0e3fffffffc700071fffc282130ef78e00039618
  | 2, 5 => 0xc70a1000e3c383e0110071fffeb5f7384ed8631c7c7c72eaad6db1c7c7c1
  | 2, 6 => 0xf84ff863ffc206138e0e0fb1c3cfc1000f7e78babb7be00052820e3ab430
  | 2, 7 => 0x3eead6d8fbbb6382eaad6dc0000000000f7863e13fe18feeed8e31c3cfcf
  | 2, 8 => 0xfe4ffe7bfbab5b6f7ef5fe3ffff638f04f7863fd3ffd8c7af1f83e3bb638
  | 2, 9 => 0xfff08083e13fe59feefdefbfffe7e0ff5ff8601ec0020ffffdfc08029410
  | 2, 10 => 0xfeeff8e3ffc6820e70f5f43baafdb6e80fd8434514248304e5863ffc21a6
  | 2, 11 => 0xf84fff7fffbf7fef8eff8e3ffff7f6fffed8e0fbbb638e8afd8c33806986
  | 2, 12 => 0xff4ed863fffb638f9508003ffbfff8c8008003ffeb43007a0078002c0027
  | 2, 13 => 0x30fe58ff5d3cfc8f85ff87f5d3c7c8ffefffe3bc3f7d0c7bf1f9fffffff8
  | 2, 14 => 0x1152927fd3f7d8cf01a703dd3d7d83e4ede633c46800fffad0c03802000
  | 2, 15 => 0xf1fe58e00000807c7af1f980029410cf108618baafdf7cf1fbf1f203ee00
  | 3, 0 => 0xf7ef58e3ffff63010f020bc9aa95b6feeedef80029410ffffffe3fbbfe38
  | 3, 1 => 0x10440823ffffe382ebad6dc20428073eeedee33c3efc02fbad6dbfffb630
  | 3, 2 => 0x30400003fbbffbefff0a09fffc20270000001cc13961800102007c7c0020
  | 3, 3 => 0x20244138608f8eff8e0a002000ffffdfe0c3f9e39fffffef80000041
  | 3, 4 => 0xffefdfe01aa85a60e0a961bffff7fed1540823413ce08f8eff8e0fbbb7be
  | 3, 5 => 0xf845a820004000730ee5ffcb82b596ffeffff80280020ff508003fd3f7d0
  | 3, 6 => 0xfffad6c000001c707b0069822c2827efafdfc0614280fcf01871bbebf7f0
  | 3, 7 => 0xefaed8c3fbbffb800a000802002000e80bf040dff9638f7ea56c00004841
  | 3, 8 => 0x30ef79e40014bcf20aa50c0fbbb638cf0f9f18c380020feeedef8dfc0020
  | 3, 9 => 0xfffad6c0baebdb7f7ef5fe01c401c7ff4fdf634514a480711271fffff7f8
  | 3, 10 => 0xf85ff867bebf630f7ef5fc3e10680006a00083dfbd7f8c1152924c390228
  | 3, 11 => 0xae188304449c7d0400003fffb638ffffdfc3bebf7f000100007e3bf638
  | 3, 12 => 0x31fe59e44100000ff4ad6400440041efbad6dbffffffefffed8e0ba821a6
  | 3, 13 => 0xf8eed8e08280020
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 490 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 490 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 490 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 490 then wireAt i else 0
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
  | 4 => 32
  | 5 => 1007
  | 6 => 2108
  | 7 => 382
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf743abf9ed7ccf8cec42544fd95949e3d56ff3bbce94de50cbf2de12cab19f6eca2ff174c9f658b2b80da5e3b60eb2d3b4d61475a97fb3df9962595595ff75bb9383773e933140e28cc46503891920eb78bfb71074acf70a60740d365323cb9e40564bed382ced0a3800aa7436a11d5c2b2c513816a1596d08c4963e00b2e062
  | 5, 0 => 0xd8c5e220d4f09520d4095210d1520d30cf639770cdf7c580cdb8aaf0cd4d1730cc7b6410c678d7c0c0ee7d60c0626120bca96950b871e880b1d2be60af1ee9b0ae59d170ac26d8e0aba712b0ab94ae50aa7ee770a82f8dc0a7b19d20a78a5e60a6e55b509e9bf360987f2510948e2cb08fee58c08eaa3e808bcc4080852327c0837dadd0830136f07f9a9bb0790d9fe06faeb9406cfb0b906591013064eeaf80631958a062a480906160c13058fe465053a66e7051f0b4c0406d0f904048be203c1af34036f10370367dfba0322a40f031a2e07031079e702e717e702bdabaa0261d5e101edd8a1016b838701154d8a0102cd4500e8fcf00062d542001db1d6
  | 5, 1 => 0x1f9c9feb1f3dfc801ef38e6e1ee5d9171ec1beb01e9d2c0b1e3f81531e38c4ce1dc51b581cd654e51caadb171c9159101c71cf551c3786351be9cacb1b8af34b1a720e0c19893b27195bcfec1936d61018d43f6118cf6efa183f37ce17c851ae1780b00f172f4eda1727dfb116ff263416b4c83a165fe773165520ef15b3db3215aa106a14fa890414ef6d5d149a1db613e251c513bc67821352abe512f3181e12cc991c1187b9171161fbc710d0264410ca171810c8231c10ae03341058bef0103f5b721001f6ae0ff29be10fa22c4c0f8615460f7b9eec0f49110e0f3209830f20456f0f0c6b6d0efbd07d0e44e3c10e13303b0e10540d0e0257680dd0f4f2
  | 5, 2 => 0x308ecb70304f458e3029c4c72fbfb5e12f2604472f2513772f140c832f12b2da2deb890a2db739f42db479a82d8bc5a62d755fbf2cde324f2c8ca88c2c7ccae52c1477fc2bc397a42bb017d32ba1319f2b9c47322b81f7ca2b76f8282af66e792aef4ab92ab055822a916f9b2922d556290f45cf28bcc5ee28bc1549282fbf582760f57826d7c72226cba2422624dad925de69f025dcfae225b8c13e257867b52575575b256121be251c9da624f0f5ea24af74b5246b0ba324049ec22318092d22b0f8f522aa718f22933ede229249692283041421cebffc219415b22185b4d72183d9cd2156b4952154ba42214590ad20dd9a342094e84b205ddc192008ff50
  | 5, 3 => 0x427a7f3d41f49167416b1a7740f7240240f3514a401344be3fd1b9543f97a8c93f8af37f3f642a0e3f28cce03eea7a0b3e46cf5b3e0f06213de442f83d703dc63d1746b83ce7fedd3caa2d903c16750c3ba04c273b576e793acf56263a94ae713a9251ee39e087ec39cf29cd39c95126398a53b938c18f4438b0729d38ad36e93880366a38721f3a3846c47a3760383e3752cdd7371896cc369c870136302c97362a5f563620b53d360f759035f5b44335a2d59335a02b253521febf34e432fe34c8d57133e6f76f33be1a05336e2a71335ade8533271255331bceff32ce522b32afd7ba32a048343282cf1f324bcc6b31fd468e312744ec310f3eb930b39970
  | 5, 4 => 0x5211296251fecb4b51f6b4d551de8af5516ae30b513be03d512587d550fa51f650f5ab2a50dfec9d506e7f2e503b4dc94ff6f6624fe5beed4fb1bdd24f9388914f745f444e7e3d654e138d5b4d7d68b04d7851524d70eb764cf6d8ee4ce32db04cb866b34caf1f2c4c8824704c8377704c6462294c26bca64c081f7f4c07c07d4bfc22cd4b791dd44b41700b4b35272a4ac21318499b3db849670979496047fd494ff38c4918365d48dd25c248d9f68248d812334899f8d348410dbe47c9c9cb472985db46cd4e5746c7b968464558cd458ba7ac44c336574438417544363c404400bb1b43e0e6d243b5726b433d378e430299bf429c5b87429882df428f4055
  | 5, 5 => 0x5fbbe17b5f9de47a5f611ede5f10427a5e918ebb5e85aaf45e81c4ba5e03350d5d77bd705d5fa5105d4be3e75d0ee0315ccab6f35cbeb56e5ca5eef55c77a6c15c70fa045c524a0a5c38973b5c16f0fa5c02eb9d5c005d6d5bfa82665be03bad5bb27f4c5b3f2d405b041cce5af93d455aa148dd5a84e54b5a7add865a7ab30b5a3ff5f95a32c9ba59dd31dc59648c8c594d26e459045b7258e8c40d58bf3fc558b9c67258889c2858771c2f5871f73b57dcd3de57be753e571c4eaa570e514256c69aad568f45b055e0f69155a02590555082df54fb504c54da28e654a88dc6546068b6539db7285313bf9c52e393ad52d2f5ac52b05ca7527d6d49522564a8
  | 5, 6 => 0x6fa443de6f130c416ecd3e056e72b8436e5fcfdd6e1b6c276daa920b6d7b1e896d13d7c56cfeecdb6ce020e06cd585f36c93ca6d6c55b7dd6c4a63b06c0927036bbb02ca6baa400d6ba44e3b6b6a5fa76b533a386b26a68c6ae0a6816a11d4646a0037c26943448268632992685d06e2683ee32a681f4e736813567f66bad8bd66b5c0bc66660fa66616cfa266024c7f65e1fb8e652f3f1464f23adc647a8063642c173e63ff103663d43c5163c74da8638bcb0a634a8f5f6323dc1863219272631015ba62c64a3e627e07b56261d7ac61f4802861dde3ce61af4fe060df8e6f60bdb4d4609b0c5f604d0c92603cdaef6021cfb45ff470145fd49c0c5fc496ca
  | 5, 7 => 0x7fc24cd47fa6dc4d7f1868927ef8698d7e9f9c477e4234577e0b66677de445747db9ab387d9b50407d4ed0207ce331f27c7ad8a77c4141777c21c2a67c1ba1ea7bde9db27bc62dbb7bae2e577b1b024d7ae627857abcae1c79d621c579b7e62e79805c3f793c73ac790d8a727904442878fd649178fd1a20789bb2b67852da71782d737477d2a05f77ca6fd2770e328a7706e0ca76b18e8f75cc901b75b27d5775ad93c87545c9b974d3b79f74be76c5747a1db673d3d02573004fcc7207aa2b716ea46c7167d63b7160c3fe713c73b17136bdda712b309a7115faa970e2751270c17cdd7063a8ee705923047056ec0570563df5703f278d7031f5686fad3380
  | 5, 8 => 0x90f27f9d905e0e638ffa53ce8fdd365e8f99029d8f4f16de8ebc513d8e8150868e333d298e0da50a8dcedd008dc27d7d8dbb0c5f8d8aae9e8d7e8e118d7e08278d56c5b38d46f5838d3b43108d23e5d48cc1c09a8cb922868c8eefb68c8dab7b8c8352068c6e181d8c322c8f8b753fa18b6449c88b4942518b43ea448b3a3ba68ab413f88aabc59c89ab87ce89848a1c88df7329888aec5c8757185087317d9086cc880686951467868e0434867ce0f08658a061861e76c28580c2d08565082d84e536ee84b2040b84a161b7838ffdb68338758a83238ac082b7462882a8bfa0829c54dc824b0184823f9d0e8081705c805e4680804b40df802a4eb08014894d
  | 5, 9 => 0xa2eae583a21ee7cba2156acfa20c6f6ea17ac769a0eaee12a0323f26a01952369ffba9289fd48ad79f6521e59f4e9d019f0380e99ec029069ea6a3d39e8bee859e89091c9e87f9809dfeeca99dd11c219db229909da71bad9d181ac49cb88d189cb1171b9c6958e89bc410a89b91a7209aa84f999a6589a79a5a6a169a4dc3ea9a420a779a1157aa99cf0d1d99807f6f98fa57c198d1bd6198bdb22098ac17c69823195b97c476ee976ae5dc9713dfbf967f0d2e96734b309612e96f9605551295c0b45095bbfa289511836e9464901493df0783937a92de93405d8b931172ba92805cf892764c85920174ed91e17ca191de7b0e917d68a391082d0390fbde09
  | 5, 10 => 0xb2f625e8b2b85cc1b2528e3cb2213450b1ef0574b1a68fc7b1899fa3b137935db0e693fbb0c91540b04aff0fb0325288afd6fc75afc597e5afb9cd7bafb2bcf5af9c2dddaf01f2ddae4581d3adfc46a3adfb2fb5ad97e301ad675019ad5101fcacf24c17acce6adeac997cf0ac7c5f43ac56c1b2ac2de6b7abe36b13ab8006afab7ada60ab67d5baab464fcfaaa492c5aa6e7b52a9df173ba9ca5acfa99d862aa90e368da8cdcfa1a8a49bfea8a08889a859e0b9a7e51b21a7c00f32a6a9ff26a69dfedba698e261a67a8be9a674ab1fa65eddcaa617fd35a5c2a7c7a55bdbc1a5456639a507abdea45bded3a4344b1ea42759f1a420773fa3a22b84a33fbf13
  | 5, 11 => 0xbfbba37abf9fe1adbf66efaabf5f5862bf2e0b00bf26cb80bedd7a9bbec24894be5efd5abe1f81b7bd63aa25bd556e7bbd1f7124bd1ea264bcf94d49bca4ea84bc9cf2d8bc4b0027bbd7e9a1bb9a32b4bb8cd7e0bb898f60bb8351b9bb63f907bb6242bfbb5225c2bb23209fb9fb990bb9f72442b970fc94b937b413b92c785db89fbaf0b8904d17b7f19341b7f0fa6fb7c2b786b794e964b7622296b7453f1eb740121cb72c7b84b7220c4bb69b6b44b6562bc5b62072a1b60b6c3eb573e3b0b5615e86b54d8de5b5393358b525ee01b512a958b4e58fd4b4d30745b49debd2b4505e97b3f40bd2b3e71b70b3e08c40b3c84f75b3aa9ef6b37259e7b33be19f
  | 5, 12 => 0xd334bfd6d303a11cd2f55dd5d29c07f0d265aa47d2113e3bd1eabfe3d1cbf8add0917d70d0818307d07ef444d03a3154ce7710a9ccc40849cc80fe59cc5c4fd3cc33711ecc2ac516cc2490b0cb17515eca9e9b15ca72d768ca40ffa2ca142afdc9a5a2d7c9333019c90d48efc8d0858cc8c0b334c85ef1dfc7d72a20c7110009c70c0348c7041029c6d44f0cc6c551e1c68b9890c5ffbbfcc5b1333fc59f0ba7c5620fc4c4efad0fc4778142c444ff07c44398a1c3fca8fbc3bfa4c3c391ce9fc3238415c2fdd879c2f50278c2d230bdc27f03fac26efb4bc25e5750c1f16c3cc1bf51f0c19da270c19858e5c13761f4c12337d3c07b9e0cc07706c1c04eae55
  | 5, 13 => 0xe411011ae3dd81ade3bda8dce3531b91e2a4712ae28cf2eee1f17ee0e18e1a91e17f7e38e14a81d3e14790c3e12a390ce0ed3e26e06b88bae020a313dfd5cc3adfa4afd3df6d954ddf131dbedf076eebdecb6636debcc21bdebc6972dea460ecde842d4ede6ffb4ade4ac442de03839bddfd62dfdd0a9167dc47991edc10d787dbca6e32db1c29bedac939b0da5835d0da06bdc4d9e3067dd9b54f97d982cc04d98186fad975ad84d96bbc16d8f72371d8d4a0b3d8d053bcd8b090f9d8834da8d7e489bdd76b2e77d72eaf63d6af2a40d6947463d647e389d6397b8bd62aee63d5d80359d5afd82bd52cabf9d52a6487d4da759dd4683e24d43ef448d3353849
  | 5, 14 => 0xf46e5faff45689cff4058bc5f367965ff33276ddf32cc9f3f3147394f2f48b35f250928df17ac392f1780f4af0d22e48f0069f7befe21a1defd1e305ef9ccd54ef3886a8ef1e2b1feeac70a8eea9a09ceea3818feea21733ee8cbe39ed737a77ed68077eed559a17ed37a055ec9f3d46ec9c7c70eb8f2a81eb09a952eaa6637bea2638f4ea1a61d8e9f7b0e2e983edc2e97f4ed9e93ba7eee917dfa1e9133157e8677616e8653708e842d56ee817ac5be7cc90ede7b08ef1e79f87fde78e98e7e73bf6b4e7312e5fe70ffc06e6f05935e6a6af81e69f2c6ee66ffc21e65f4cc9e64f485ce5e4f7f6e5d7bd28e5a001dee55f90f6e547c4e6e4aa83f8e48a8095
  | 5, 15 => 0xff19c211fefdcd7afe73166afe68bcf5fe4b19ddfe05f6bafe030a87fdfda251fde2d5d5fda5d19dfce3cdb4fcbe3df1fc8a108efc4763c0fc36e3c2fb2d49d9faf0828efaf01b04fac7415cfa95e5ccfa7c18d7fa0b22b5f9f82bcdf9dbae6ef95e7a33f94ff966f8b73623f823fef6f7e1d34af7d5fe02f7bf9541f7a27545f79dbb1df75d016bf74b4626f6c51e78f6b5e64ef6acffcdf65ea178f6416ad2f630bd9af5ea931bf5cc6073f57d24f5f55e19d1f4dfb10df4de1392
  | 6, 0 => 0x8950e49088e27220880b3610865146d0815841d0809143807a9ba6307a6a24307a1365807a08cec07956c21078db4ad073d4ee406c32a4b06ace8df069e79d906922bef067ab1a1066da5f0065d7da3064b0def0628cfec05c60ffd05c51afb05c2e5b805ae651205abfe72058d4978058847cc057e6b8d0577dcef0574b3cc05616d1d05427a1e04559a08043f57a203f01e2703b7a8a90352024a034377b20301517902f700fd02ec552c02ccca40028140a0027e054001f3239a01e1643001b79836018b3ef60171f03a01675cc8012b00940101d65e00ff8a8d00edfc5c00c28fbc00b85f2a00988272007e1eec0072984b005b38a900345dfa000c61f2
  | 6, 1 => 0xffd50880fec85670fcc8af90fc5616c0fb8b96f0f9401e00f73c17c0f49110e0f31366a0f2a314a0ecf7e430ebdad4c0e99663f0e8c6c060e88dd680e77035d0e3b6a980e39fb930dd7c9ea0d9bc4600d955a9e0d8a78630d15dc7d0d0afcf90cf639770c8379ff0c5d471e0c5bfe770c2e373e0c1d021b0c1405810c0820c50bde243f0bdc0e820b9f8d6d0b6c02540b432dcd0b31ea9b0b1190180b0c4c850af1ee9b0aec0c210ab8b9710a7363370a5425c50a19af1f0a10494509e9bf3609e86dfb09dfeacd09cbf06a09ca2f7909b0c352098b4d370975abfc0968ea900961e1840931a3dd092d1693092674080923517c08d851ad08d2d43708c94a79
  | 6, 2 => 0x187d2c39186912ff185200671801c43817fa5bd417da745217cafa6417b9864b176b1a41176629e41755a4a51747ef931741e762173d961e1735155d1720d1bf17115e1616fe00d416d645fe16b4c83a16afde931650005c1603506515a524e41569adc7156609b4151b9c0414f99a1c14de6d0414c61f7c14bc681a14b0c0ec14abc5461458fb21144d16c7143f18e614313dd8140214ae13e581fa1377275b1375a6a11365a9b11348d9f8133196e912ef853512a2c9fe1266245d12550207123608d91210df1811ba513a1187b917117b9b0a116209cb1146dcb3112d08c5110ad0fb1108d4d81100b5f310e3b3d21047ecf11042f0a01023b56e0ffda382
  | 6, 3 => 0x20f4c3bf20ec007520976a3f205e97e6204879842038078e201256332008ff501fe04fd21fd48a081fc401311fb3fd691facb8561fab471f1f98cae31f6d56951f4b77d61f3a673e1f2bc3b41f17085a1ee02dd91e78d96c1e5e5bd41e2cc11c1e1b95bf1e0a5f821de38f9f1db20a241d92e6271d8a50a51d3667181d2777031cd7ff681cd0dba81c512d821c2daf401c2c9dca1bf470101bf181331bdb2b091bd883b61bb76bd81b5bec861b02b49f1afb959e1aeb02d71ae6a9b31ad032d31ad010b41a787dd21a74ad3d1a720e0c1a63140a1a58787e1a4d739c19a50bc1197f6a84196b3a75195a4f7b19592c1418dd5d5318d5e84618cf6efa18b491b9
  | 6, 4 => 0x2925df8f291d9294291d79a6290bb31c28f9de4e28c37e7828bd821a28bc154928bba05c2857403328436f922817db2b280695ea2802d1d12800360327ff330127b91a1227b3f3b727a896c3276b1910274709eb2723449526e19bf926cd203e26c9fd0f25cf3be725813dcd256ed3c325631d91253929ba251e7d0d24a2698f249d33dc246b0ba32466582724424416242e3b5723e9c98723e4002023cd840723c08c092385a21d23625ab62337cdc0231d206c22fc448722d7a0e922a4b1e5229797a2228bf96922761c7f226ce6bf2264a94e22583b1722186b3421f5701421ef4e9121de4b0821de019b21ba2313219e33fe2156b4952139348f212e498e
  | 6, 5 => 0x2ffc32442ff352832fbfb5e12fb357da2f64f1df2f64e3912f5f66f32f3d66202f3058612f2604472f01bb342eea24e32ece6e812ecd3e5b2e9caf902e4829542e1088652e0bff712e0a8cdc2deb890a2ddc104b2dd0ec1b2d55b0c42d532f8b2d3fc5182d08502e2ce4118c2cdeb0ac2cdde00d2cd3ec302ccb24ed2ca2685e2ca0dbd52c8ca88c2c73743a2c66f4a72c06f89e2bd1d9282bc397a42bbcac362bbb15d22ba742a72b85c7ea2b7765592b6077f62b4d31872b13ed9b2ad6e9632ac37c4c2ac1145c2a7ed6b22a7de32c2a1e13e32a1704bd2a10aad12a044a0f2a01f20a29e43aaa29c39fc329bf58432985a5202976bc8a297347f9294187fd
  | 6, 6 => 0x36b25e0b36b08dcd3654b14c362a5f563623f9933619d264361783c235f894c035f7e10935ad773a359b38fa3585e6253581cf543536883635330ced352182433511a8573500c66734d0ccde34cc12b634cad06c34c64e1134b01af634a85e0334a7db26349e05c7348c76163443f9a43434db8e33ec86d533d6bde433d0a50a338ab390331e190f33196ed1331424d13301db3132acd744329b1889325cc3c5321321f33205e4bd31f4d5ad31afb4b63160a0e1315cb0ff31568d0c31531556314741ec3145bafd31402d1a3128655e311dcebd30e710b830d6ffe230b5a7a73084cbab306555bd305d61bf3050d7273042cb2d303c473e303af158301552d1
  | 6, 7 => 0x3d4c93d93d3a40dc3d3043a23d2120be3d0ebc513cc7a0e73cc4f7dc3caf80493ca7f3e73c971ff33c7474d23c6da0a33c5b1d4e3c16750c3c032a9c3bea5b103be2ca0d3bdf984d3bd19a6c3b80ccf03b76e4a33b71d4df3b6bce423b6818073b64af123b576e793b46b5873b2eca0a3b28c1d23b034c3f3afcc8723aeb52103ae9ce7c3adc66a73ad2bed03ac4186f3aad94143aa47c0639e4241039d79fc639cc30af39c54d5839b86827390e61663904469838f6a34138d3f7d838d108ad38bc91da38840a553876355838496a343848cab437f66e1737e1f7e8377e315b3763c88137409180373c0a2037397a4e3726836636febbfb36dcd79e36c63be9
  | 6, 8 => 0x460f770545e89c5645d2da7a45c9a95745bf42a245812a0a457f48174511461f44f9939744f6190744f15e3244f063d144c51b0f4498653e44774d60443e8d7144363c40441f0b1543aa6ef04393c53f4386f19643816087434e45bc432df373431fd29c43029e3c42fc5ada42f49d6e42ed666042be05b7429c5b87428e1724424539e5422e010e4206d5fa41c74fdc41b6074f41a5dcac410db20140ea7f7e40ad272b401bafd94000f4103f84ea353f4a0a253f42ac8c3f155dd73ef4a0a73ee302ef3e72efb63e6ec0e43e6bd96b3e3b74313e26948b3e098afa3e084d953df382973de21dbd3dc4c75f3d9e1bd63d95d1eb3d8289b63d7f209f3d6e2c57
  | 6, 9 => 0x4daafabb4d96d09a4d81105f4d23812f4cf6d8ee4ce2c0cb4cc2d9d84cb46cdf4c8824704c7768a74c7076614c499bb24c4079e34c2186e84c067c424bfc22cd4be588764bd2f1294bcee4a94bb3b7914b80938a4b4df22b4b3137db4b0c16cd4b0a01de4aca54fc4ac213184a9c29114a8da9904a37336b4a2cf4f24a2496634a24911049ea030f4995e5154970cc8e497083214965b331491062da48f62b1e48cde50648b57621484382db48410dbe4829ebc5480ea6f14807ec624801b42c47fd92ed47e1973347c4bdf747960377472788b147259038471816cf46ff5dd146ccef4046c965eb46afff2546a41d894672af5f464c7b3d4634c66d4625a08e
  | 6, 10 => 0x551e5568550dcb4154e8324a54dfc56454ddcc1a549adc5954706193545da673544ebf1b5407ed0954070b6753e31fd3538ac9a4538378885376750453320c155329f93752d8680352bc4f2c52acb12a529f45c3529ced27528418ab521129625202ca4351e55f6051e2937551c9750c51c8754f51be5441519473905184b1585173cb1d5142afcd51356abd5133291d5113558c50fc70ea50d3c35450c82f3e5097bce7506e7f2e503fa742500e42c14fefb5604fe91c144fa6fd344f9553574f45f8dd4f3abcab4ee2a4a74ed543ef4ed2d6c44ec413624eb8e0a84eb610b04e872d384e615d3f4e4caadf4e32eab74e0d0b184ded688c4dccdb544dae70c0
  | 6, 11 => 0x5cdaa12d5cbe457c5cae4a125c625a425c54592b5be879b25be1c8b15bc69b995b9f66a55b69a3745b5b18b55b3f2d405b3ce16f5b38b71b5b1664ef5aff5cf45ac8c95f5a95b0635a8c2bac5a57825f5a3609185a2de23b597a627359731f02596d48145966bcbc595ca21b5929e4ca5916ad995903f0ce58fc99d558f816ee58e1c91e58d4a76858c5430658c1b66f584a8e285814ab3b57efe34557e5053057d54cb357b66df357a800f857a6cc6357a065a5578c603c578aea2557733f9356ea267d56d3635a56c82a1d566d068756430671562f311655fa053855d9e04755bdcd8d55bb59ff55a7d9e655a5bbbc5580c95555659c3d554219605526bfc9
  | 6, 12 => 0x64c87b3564b68267649f67446495afe864792bf76467c4b16456e81a643bcb12643589ab63f7f19063b8e0e2634917dd634254ed633e846c633ac85a630cc1896304566562fe4fc862c2dbfd62ad1452629aac9e62915d786288ca3662703397626ee82d62630fda625fb24961ff62d061f5c09961d226a761ad5a5b6199633c6173da806162fb8360e5074d60df8e6f6070ebc7605650ce60524606604338f96033e78f6026d5da601f0c93601235f45f8491825f74796e5f507eba5f4d2d325f22c40c5ef73f025ee994895e877a5f5e850c2e5e77b27e5e5e49815e1545ca5e0f9ac35df55e6a5dbd96515dab79635d6620b95d3756e95d2c8bd25ceb35a1
  | 6, 13 => 0x6cfeecdb6cee0d7a6ce311c76ce020e06cd9f4b06c8a615a6c84a0df6c2814d66c0c3f446bf371d96bf35fce6bcd89a76bca2ef06bc496fe6b80a6b16b6a5fa76b5ba5a86b4bdbc06b4aab856b0e92386afe124a6af01f846abdef546a9010526a11d4646a0c89e869ef469569e2276169c87f9069bf521969b4314e699957806975341169361a1c68c3667268bd3f06688ea9d4687e913568759f9c687437c06813567f67d2b18067d0f263678b68cb67542b2d674d4df2674c6b7c672d01cc6728f69667243b136718a58466f6b30566cfb79666c4266566c37efb66ac3273669d1fcd664ca8b26641537665fb3f7065c3bc586595a3c7657ecc5b652c7bf3
  | 6, 14 => 0x7511812c74b2041f7447e5527446ee6574420e7974410c4a7436c2fc7400abab73f7311373d2db8873b755de73a8733e73a09e0a7393cc02738ec33373861908735edaf1735d5bff734f0cd6733a260d7334067d73114db6729c83647275b5c6727057127266b21e7247d0be722cd1ce7228fd7f71f52df671cc713371b1e52471ac0f907167d63b714717507135788a709a48e470491f2f702733177026a4b67021fbd96fc5d6636fc4a5d16fc260496f93bac36f577bd06f559dba6f53f1966eef36216eef21166ecf588d6eb36d2e6e5f70c66e08a19f6dfce96c6df6530a6ddefcc36db822146d9cfc3a6d9515aa6d828dc86d36cfc46d2b11b26d13ab90
  | 6, 15 => 0x7d504f137cf5af417ce24c877cb1d1a97c9cfee07c3a39737c382e607c07fc297bd98f817b7f4d847b5e3e907b506fd77b461abc7b0c15be7aecf1c17adafec67abdbfc77a4ed0b27a4ae9927a4229387a2ae7427a0b477f79d8852979d621c579ab391c79a3825f796f93887960ac8f795943e0794e7baa791cceae78cea3c078a4b60c785ab0c47855a13878490957783a31507832213a77fae6e477d9f84377c0b9cb77c0a98777b46d71777d593576cf861976ccd83976b337ae767fc3f97620d9db7617ad4975dcd57775cd8f6675b1eb3275b07650759fbe6d7599fbc275994368757fea12755c30017557fc17753efa3075374a2f75347fec752a9aed
  | 6, 16 => 0x852d914d852a7c47850246bf84df39cb84de057c84db3f7784b477f384b26fe58457dd74844ea7b4840076bf83ff3c1183d75e8a83b53491837afb388338758a82fcd50682ed9a3b82d6571c82cc691e8276a94082582df88249247e82168d2982137aee8204658181b5a09e8180a3e8816493d9814a0f6b8143d521812df40481205ee981073200810252a181003caf80e13fa5809d8221808f1b5b805f0292800c196e7fe6bc2b7fba28d87fa40e6c7f91d1e87f720ac97f3856a27f1803c67f0ca7ae7edfc0717ecb957d7e863f967e388f657e35b85d7e07ade57e050aab7df748e37ddb7ec47dd631057db8a3807d95eb8a7d73d1577d6999657d62a7a1
  | 6, 17 => 0x8c3ae6ca8c1f46998c05080f8be4cc038bd521648b8e425e8b8b76018b84ab8c8b6d45d08b4d8a9e8b2d67068ad2158a8aceb8458aca8cd28a9f60008a9f430f8a8ceb338a713b188a37eba78a343b478a2872cb8a2530878a23defe8a0aa9428a05310a8a01a16c89bd03a789b67c098967393d893dff18893cd5f88934d3db892a7a668926020a8916b7d08905058a88e17f9c88bd4e9f889245b9886df9358864773b88495653883135b588256d5b8822085e88036d4d87f06ab187a90de187a2f95b879ddb53878f4a5787659d588752edfc871aeaaf870a39e186ff062b86e3004086ba0207867ce0f08602c54d85ec493485b73f7485afaf36856f6557
  | 6, 18 => 0x946a4f0c94649014944f6757934b6f3193451e3193412b54932cb1b9931328379309631e924eedca9209cee691de7b0e91de789591cbeb60916febaf916c85bd915b0116915af28d9151d39f914fc9709146b2d49135630090e289d6909dd7ea909c2ce990813f71907824a9904fc08c903fdc74900b01e59003d3339001bed48fce20a38fb2ad108f977ff88f75dc348f6d2d8d8f400fe18f3f80fb8f27155b8f21860d8f2086628ec841908ebfa1028eb4426e8eb098a68ea3d6e38e97a4ff8e89fa008e8150868e7b60388e6cf7dd8e25bdcb8dd75d228dcbe0b08d9cd6c78d73380f8d40dfab8d2024298cf5ae908cca56bc8c9eb9a98c6645748c450a76
  | 6, 19 => 0x9b87d2599b7f4a399b6396949af175289a8494db9a75f02f9a682f619a65cb4a9a420a779a07ed6399b1140399a54ddc996760a899454893993f93ea9910a1f1990507cd9901af0398ff27d998fa57c198f45c9d98c5d9dc98bfae2a98aced7a98ac17c698a9a45698a08e68987e188298367241982961c09812195e9807e41597f3fe0897ecfdc397c271aa97ba48629799b0bb9774e46f9750f7ba97437d0c96c0ce0796bc75a696ac9161966bc4d59669057396644a7196610f809653a0bb962b14479616634095adef02958f6af295887804957ac23e9578e5c1956f503595482ab1953095cc9528a8f294fd2eef94d83cf594c489d294bd9338949ee1f0
  | 6, 20 => 0xa4d65e63a4c9bdc5a49f9f11a49e4fe9a4977c21a47af742a4771b92a42759f1a426fadaa4161404a3e855aea3bffb04a3a686d7a343de46a3156597a2db35a4a2b25658a2aaa62fa2a9d070a2869209a2209275a21d41f1a2031e7aa1c4a38da171ee6fa145a79aa11cf321a11365d4a0f32e15a0ebc566a0cd8fffa02712c29fd45e6d9fb6d0a99fa9b1759f834c819f4e9d019f48979b9f0c3b679eb07fe39ea3d7ca9e9917779e62079f9e5c61f79e0de6089dfb7ec59db35b619dae26819d86dd349d823e5f9d52e1579d4d8f379d4a5e299d28767c9ccc3c139cb109e29c8bb0799c1f9c239c06557a9be412859bdd201e9bc5e5059bc529e79bb01c53
  | 6, 21 => 0xac22d016ac1ee57fabf98d2dabb64e6eab8622a0ab786a16ab64cf30ab087c5aaaf71750aacabcc1aa848fd7aa2d4474aa0e7879aa005c60a9d5dcb6a986c50fa9495659a9037209a8f9c56ba8db2695a8c52d0da8979874a8549e0aa848e060a82e3c32a823e441a8164581a8076183a7fb1289a7eccc30a7e86e84a7be4e76a7b173aba7ab6a4ca76c880aa750faada74d65bfa7402bfda7391c4fa730a6daa72e2f5fa6d9b773a6b44ec7a6b40f0aa6b296d1a6a9ff26a6a73267a69fb408a65eddcaa659f891a63606d4a617fd35a5d59cc1a5c2a7c7a5bf7563a5be277ea58c2fe5a589ca69a586a4e6a568b28ba541ae18a5010919a4fcdd8ea4e60e66
  | 6, 22 => 0xb53f10cab5234b8ab5029f87b4d30745b4bdf235b49d7906b4883016b46a9230b43845b1b4218f70b40686c5b3ece837b3e48b38b3e08c40b3dad92ab3d2fd2bb3ab3601b381355eb2a397e8b29873a0b2572170b248a6f9b22e519ab228b8a4b22053b9b1e05bb8b15f024bb15e4747b1563b22b12632a9b112d1bcb104dc88b0d0e79db0b497b9b09baf2fb05ee0eeaff53db3afc5fafaafb05e68af7f7042af7a2840af3ea4e5af009ed3aed83f36aed0c42aaeced79caec4eea5ae962dd4ae4b5bc5ae223ad8ae1b8f93ae0ac472adef3cafadda56f9add6f87aad9546d3ad7ecabaad54fc4fad4f7575ad4d82f6ad1f0b18acd8c130acce6adeac6dc0fd
  | 6, 23 => 0xbcaa8a54bca7e6cfbca066bcbc5c9e7bbc292535bc26c126bc09ac58bbde0667bbb42cbebba30b7bbb77394abb69a65dbaf63e73bab2167bba68ebcbba5db8c6ba3dfd29ba326855ba2ab198ba05fa9ab9f6c2c1b9dfe51ab9d5aae3b9c6c625b9b0a5a9b9a3fde7b9902437b970fc94b932b118b923924db8e1de6fb8dcd071b8b4edc8b891f26ab859688eb853fe54b843a17cb83c4765b7ffbc90b7f24659b7f046b8b7e63746b7c2b786b79f8e82b792fcc1b78bdfccb77d7b31b75b5db7b751b9acb74a6235b7453f1eb744daa7b7331a79b6f88becb6e269a8b6d03a33b6b996e1b6522288b625d094b5ff1cd7b5fb4cdfb5b83f51b56b9880b548be64
  | 6, 24 => 0xc49b647ac49a228cc4518414c441733ec41a36d8c40eaa68c3da31d1c3d08adcc3cc50d2c38d12cec376940bc320f7ddc31f4212c31a444ac3010892c2a7d97cc2894aaec269f597c252acbcc238e1ddc2125477c1fab0e7c1e6f73dc19da270c18152fbc155fc66c13068fdc0bda2e7c085ecb8c07b9e0cc0734fb0c06d1445c01bcdbcc00d3a8bc004a3c2bfeb065ebfbf85dbbfbf3c6ebfaf4f20bf19b31fbed306cabecbe1cebea909b0be9b70cabe7e781cbe78a512be5d603ebe34d48ebe2defa8bdeb0f97bde99272bde633fcbde62241bdcaf761bdc9862abdc60a32bdc102fcbdad43a2bd7bdb4ebd42e0e6bd2a4df6bd1ea264bcc168acbcbc36e3
  | 6, 25 => 0xcbd8d633cb8cd648cb716e96cb56f506cb36eb97caf0d516cabf1ae0caaffd9dcaac5fc0caa52767ca61715eca1b0129c9f5e5c5c9de9d6dc9d51793c9bf24a8c994d2b2c93f3e2bc91db855c917ea96c908b568c8e1bb57c8bf8533c8a5e75ac8712f85c85ef1dfc84e35cbc84e1e44c849636fc8303d1ac824bfbec7f6e972c7e32cddc7b99448c791691ac7689abcc733d069c7195db3c70e3ce8c6fa7902c6d09d64c6361a36c629e5e3c622c890c6208537c61d720cc60f0006c60d5eadc5e6a6bcc5e40ca4c5d05ce5c5cba86ec5aecc9bc5a3ae04c55cb339c53ba72cc5195ebac50e20f4c4fb849bc4f818f7c4e010bdc4d7508bc4a4b80ec49ff672
  | 6, 26 => 0xd1e22b2cd1c19b09d192e7add192dde6d18640c2d169b90fd1577f64d13f8310d12c31d0d10d5f1cd1086eaad107f901d104c6bfd0ff53e2d0d157b6d0a61bdcd0754c6bd04289cfd01eaf31d00292edcffd0b6dcfe0bd01cfd813ffcfc0bdb8cfa5678acf99e309cf8a4c08cf7af00acf73437fcf46d03bcf46a469cf0cd2a7cf028f71cef53eedcec1e1d5ceb30203cea3e91dcea30211ce99db76ce853c34ce68187cce51b5a5ce4dd652ce4d370dce49f4c9ce46da03ce3e9c92ce3d62acce291258ce240600cdf26876cdc57779cdc45730cdc2df21cdbdb488cda75362cd921d63cd8c0102cd7ea5d3cd5ba52bcd39c765cd14a0efcc7dea63cbdb7403
  | 6, 27 => 0xdb657eb1db61b97fdb51547ddb303c9fdaff73badaa49f69da8bdfaeda6eeecbd9f8bd70d9df6eb4d9b54f97d975ad84d9530fb2d94d0915d91d87a3d9119119d8eb9d66d8cdd173d8bda17ad897c3c4d897a095d7c2ee4fd7a6bacdd7706210d76b4308d714e24cd707a15fd70574bbd6b34f7ad68abdacd67d5215d63fc7d1d628af5ad6032d7cd5da6f5fd5c7386bd5c332bbd5bf6337d58c2cd4d57e704ed5710815d55f4066d557b959d52d886ad52cabf9d522c7eed4fbed3fd4da8766d4ceccd8d4683e24d439ec08d3e2f7bed3d29e6ad3ae3228d37cf448d37ae575d3406419d2ad1fe8d2aab521d29fc851d25afb77d24f51aad24569e3d1e35a86
  | 6, 28 => 0xe20c0fa5e1f189e4e1dfbda2e1ccd6d3e1cca139e190cff6e15947abe14790c3e136c8f3e13447bae12328bbe0ec02eae0e21503e0bec6dee080e14be06e05bbe053340ae04c4019e020d30adfe810cddfe418d6df875863df321008df2b0703df26f6abdf16e2f0df0dcb2cdef9a2b6deadc72ddea4947bde9ee2e2de9ad4b5de971f2bde82adfede5a4849de348b6fde1cd909de069c6dddf61264ddccbb59ddb8521adda924badd8f6551dd610e79dd5822a9dd5423e4dd53887add38391bdd091a9bdcfdfee0dcf65f7bdcf4c96cdcdb3feadcbcbfbbdcaf1398dc4d143edbed0874dbeb5971dbe04b30dbdb78dedbba461edbb410f6db8ab990db79ec3e
  | 6, 29 => 0xe93ed79de926e1aae8eb3cb1e8ba681ce8b56b6be891f62ae86d8e45e866eccae85f04a5e7f26c21e7f042b8e7edacb3e7cb4b19e7bdfbcbe79795afe7965837e7827e65e7340502e6ec9d79e6cc669ce6bd360de6b5e2ece669969de6676291e645f105e610f9a2e608eb82e5efe1c4e5a9c9c7e563fa1de541b910e51407cce4f8dab4e4de95fbe4c828e7e4b81811e4ae2a13e4941a3ee4784961e44287ece432f9a3e42db610e41ed0a4e41a4f2ae412e5d9e406db61e3dbdd98e3d856bfe3be9f8ae3acf8bce3a302b8e39f6915e36264dde34654cee31e7e4fe30d902ee2f6d141e2f0ff60e2af86b0e27dc7bfe27a0903e25dc2ede2354b11e22676d4
  | 6, 30 => 0xf1c8b647f14fb42af14b846ff11a11e5f10ee3d9f0d8f68ff09d89fff0960363f07ad64bf056f3ddf04eb8d2f0378da1eff74a55efe9e852efe6b45aefc76035ef56a7b3ef39534cef3886a8ef1d5d0deed5a9c8eebd7ed6eea96a11ee9fcee0ee8cbe39ee333cbbee2c81ccee2687f0ee075b1fee03d179ed9162dbed8222bded08d471ed06dab9ecd2e958ecbd7b82ec945826ec530074ec224d2aec1ea65aec19ac9cec06e3c7ebcea35feba23452eb8d48c3eb28e89aeb1517f9eaf55d81eabc3cb5ea9aeb45ea95a7b2ea91a5fcea6be610ea4fba2aea274c68ea0b7785ea05e76fe9fcc277e9f8e55ee9e52e42e9c36439e9acd11be98e8f69e9475e4d
  | 6, 31 => 0xf9c9b485f9bb2aa9f99d597df98af614f975dc0cf9624239f95a9edff95958b3f923c680f905b447f87fd4adf86aae08f81c625df812dd0cf7f587aef7cc09e0f7bf9541f7a27545f79dbb1df79a094ef7974364f78b871ff7665bf7f74823d5f6ddd4a8f6dc9948f6d951c1f69f542df6891439f67e0070f6723346f64d9423f5d95b89f5d8007bf5aa9f47f59b346cf5036a60f4f98a48f4f56812f4f10f1ff49a530af47d9263f461457cf44f7aa9f416d68ef3f81f52f39f0860f365579cf354282df34f8eabf34e46b2f323c4bbf322a839f2fc0b25f2ef04def2e6fb38f2baf216f27d00e0f23ab475f217a41af2015edef1ebed43f1e63184f1c9d71c
  | 6, 32 => 0xffdff38dffb7a247ffafebdfff7a83e6ff5de535ff34a24cff0488a2ff034658fed83ef1fed4d303fecbfa09feb51ee1fe8453fffe7d4140fe6d716efe5e6f02fe52269afe438c4cfe2abab7fdbc5955fda9f5a5fda2d08dfda1a749fd9febcffd7b0c6ffd6b6e3ffd59b9f1fd51e4bdfd508b96fd31b98dfcfb5a7dfcdfa76dfccec7c2fc9f07b8fc8a108efc6489cbfc495cb3fc2a3ab4fbddde87fbbca1fffb87bd84fb6b3818fb69e634fb49219dfb39a5defb2154dffb1f86a4fae6c8c2fadb820cfad61d92faaa32e7fa8c0fccfa629f43fa5a9e1afa4df55efa40e678fa30de8bfa1933f9fa0b22b5f9d66c4f
  | 7, 0 => 0x2ffa94c52f9f757d2f60ded22f3d66202d7d106b2d2846762d183feb2ca0dbd52c66de412ba0e59d2ac37c4c2835f8ce2823b51a27ff3301246b0ba3243e54b4242e517f241a32262318160b21bbc378212ac2e41facb8561f337dd01f1124c81c8c6d131bd883b61bb76bd819898e1c18c9ab1717e3da93175bcd9e1720d1bf16b4c83a160fcc4614f99a1c137fdc2e12a2c9fe117b9b0a112d08c50fdb77810f4215a10f37dd2f0f1082c50d066b980ca19b180bf0396e0ba2fd16097385df08df91c3084d2848075a67fa06fa6a96069e79f606779f470639a976060909e405eddccc058847cc05616d1d05427a1e0447b54c03eda5ec0349ac30008b727d
  | 7, 1 => 0x53e95e6253e31fd3539d73c75303909051eabfb351dc9fc351d3815550cb257850ae33c7506e7f2e5014fdb04fd121974f66dc0f4eccc6904e9c2b0e4e7a1c6b4cf6d8ee4caa10e14c7768a74c178a704b82ce114ae581bd4a08bc2349b9123c49ad0c0e49692ff54942554648f8b064489a59ed47fb747d47971c9c460f7705456c5a9342b403ca40f974af3fd7d3593eeadb903e90d48d3e8882fa3c62f9e53c4a71d63b576e793afeaca0384fac783815205b380f406737ba67653752c90a37397a4e3645a90035fb084335d42d9433e95c013321440533196ed132dabc3132cc106d32b0e355321432e1316976a1315275c33111e8b03059e93d30521c54
  | 7, 2 => 0x804e88cc7ffebd7f7fec20777f3856a27f380d357df175d97dd631057d912c127c7d61477c3a39737c1933297b86ccb67a2ae742794e7baa7857196b77af344e74b7e80b73740099735d5bff7353b39b7261648671ef27c971d89de471a722617199248070aa25dc708ba2837047c66a6e3dbf6c6d6cc8776d0c0ef76cee0d7a6ce534486ccdcd166b2fc32c6a6fe81768cf3d3667cd6ed167243b1366e558d1662cdfd16451e801638da07f637a6c0262674b94624070e56199633c604660c65f4d2f345ec168625e850c2e5cd99eb85c83587a5b7628385a6022245929e4ca58da824558808c9958310c3856bc4dd355d9e04754ce015054bf01675494817d
  | 7, 3 => 0xaa585641aa0e7879a8640d78a82e3c32a6c6be5fa617fd35a568b28ba53a3b43a530e5ada4f920a9a426fadaa413b06aa3f167cea3a686d7a37fac28a30461a0a2db35a4a16a22aba0b0688b9f60e1949dabbec89d84e4199befbffb9bc5e5059b0231099a099c7098cdbe3e98cbe07998c5d9dc9836724196c12d4b96ac9161964cb5f79587ce599560f3aa953c038294891ce493eaa56c93e75aab92f78934920c23b38ebfa1028db76d598d9cd6c78d4355498bf6bb2a8aafbc5e8a37eba78a25308789f567b68945e20989202c73875bfda4870a39e186db63a786b488f8855cdd6b843d23988387b1bc837dbab6820e1937819395d9816ad5498112a543
  | 7, 4 => 0xcfc0bdb8cf924670cf0cd2a7ced404c9cec1e1d5cdb0a6fcccafed12cb56f506ca851d4cca55b684c8dab24bc8a5e75ac7228b2ac7195db3c70e3ce8c70858adc660f9f5c6174aa0c5bbd83fc5a0ab27c48a553dc3f1ca22c2e989f0c1e0c77ec066cd23bfeb6912bf0eb150bdcaf761bd1a7810bcaa8a54bc6664cebbd776b4bbbc499cbbacd8dab9e02942b9c6c625b942854cb8b5244fb817ab25b7f960b1b73e4428b656a56fb6522288b623ab40b4d26842b4b73b2ab37837a0b3515cf1b317d927b2ce1606b0b497b9b0165ac6afab1719aee8949fae962dd4ae223ad8adb9fa1cad1d1118ad01e400acaba055ac662464ab477426ab05233caa738359
  | 7, 5 => 0xffba396cfe6d716efe68c6bdfd811e5cfae0e8cefaa79ad1fa0b22b5f93e1e1ff7ccf55ef7c23afbf763b84bf75d2e2ff75095aff6a54d38f69f542df670dce5f3adac55f14d5bc6f004eaafefae6121ef3886a8ee8098a7ed2fdec6eccb0e46ec8120f5ec19ac9ceb7fc965ea4fba2aea312f18e96d180ee772f5bbe6bc1dcde5926511e57737f9e35cd0e7e34654cedf3c9290df2a736fdf1b7ab2df0f4657df0398c0dc466ec9dc175a6adbed0874dbe19e49db51547ddb303c9fda56ce15d7662388d6bab829d6825908d628af5ad61b42b8d5fa3812d491179fd42991b3d3ae3228d3975d0cd37ae575d34df61bd344bad9d2e049c2
  | 8, 0 => 0xec19ac9cdb303c9f2c66de410bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x806202000180a202002400520200000c4103003440220200340812020000041101003140a202004008520200344842020020480202000180e202000080e20200240412020000080100000000000100400c920200214c020200000801010032005201000000000094014c030200320412010000006101000000000494104c0302000000210100000c0104000000a101c02404130200000000030023041201
  | 1 => 0x344062020010402202002040e202003440a202000080a20200404842020030041202003000420200204c02020030080202000400e202003040a202000400a20200314022020030006202003240a202003000a2020010406202001040a202001040e2020034041202000000510100104c0202000000a10200324022020034085202000280e20200104402020021406202001040420200000081010000000002
  | 2 => 0x3400a20200314c4202000000e10200000c010200000401020000084102003400620200000411020000080102001400220200204022020041002202000100a202002040a20200014c0202000100e20200314062020021402202000140420200324062020001802202002140a202002140e202003000220200000061020030406202003040220200204062020024002202000440a20200214842020000002102
  | 3 => 0x2400e20200340022020010006202003200a2020024406202002100220200404c820200144c020200310022020000004102002100a202001440220200414c8202002100e20200244c0202002000220200324c8202003100a20200000c51020032006202001400a202003240e20200304c0202001440a202001000220200000c1102002000a20200000c91020000081102002000e20200244022020000085102
  | 4 => 0xc810200000c4102003040e2020004006202001000a2020000005102001400e202001000e2020021006202003140e20200310062020024006202002000620200044062020032002202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb000008010c0b000a0608030302090500000807020606010500040302000100
  | 5, 0 => 0x1210160810101505140101130f120d0b110107100f080b0103040e05080d0507
  | 5, 1 => 0x1221008200710051b151221201710101f0d031e1d1c1b03121a041019101817
  | 5, 2 => 0xd050807161124011e2601111024070d10101020252414051014241423030b08
  | 5, 3 => 0x51011012a061f04102910101020200128080b010110030311270b1020071008
  | 5, 4 => 0x1a1b150b0320070705172d301020202f01012e071c0819032010012d012c0d2b
  | 5, 5 => 0x203201141003030710101008101510211f10310508101210032110030f05070d
  | 5, 6 => 0x70d082020131036100f0f0b053a3938241c370836050e073534101f0d032933
  | 5, 7 => 0x3c033a200d05050110101005052210072b03100b3b20030708080d1010010110
  | 5, 8 => 0x40081037200715200305083f3e10201001031010172f1c3d04103a361010201b
  | 5, 9 => 0x2b1020111e0d150b012a20104219111903100b0807052014413e20270b311020
  | 5, 10 => 0x10451508212e0d0105110b01442f01352a12100d0b151b0b0405414310071003
  | 5, 11 => 0x10240500142241100b10412f214410013f11103b011004071010101e20102501
  | 5, 12 => 0xf2a2017290346053a1020100124070317102005210821201c07101503050303
  | 5, 13 => 0xd071908052e1701082025390b4801081049120b0d200b201c0848070d014700
  | 5, 14 => 0x10310030508101001050d170420201000251020072523052025171010204a08
  | 5, 15 => 0x2010204120001010361031071c28002514171003013e10051920100b1f010412
  | 5, 16 => 0x51f130d153c0500083b0501291508000f2d481010083c10112001103b032c24
  | 5, 17 => 0x103a20010d4d01103b202f1c030b174c253a481005103f314b1005040708090d
  | 5, 18 => 0x20100b0d1308131a034e0d010b043a36101000200f100b041235010725084024
  | 5, 19 => 0x1123a0310354101200510072a0d0b24200b19103a1217182a080310032029
  | 5, 20 => 0x150b07240119121b0b0d190b080405204f0120411020200f0701240d10012041
  | 5, 21 => 0x1100d011e2b0110081c0b071110101003252f17070314200720100307041505
  | 5, 22 => 0x325103f20003610071251502908083d4805080f10074901011c0d200d1c100d
  | 5, 23 => 0x22260841102e522020210719052020101625000d201103410d1153520d131215
  | 5, 24 => 0x10080f36541000473a07100b32030805112e1c4c370f17034120010741200d41
  | 5, 25 => 0x4a1910101e101c030346072d070301100101100b1020121b100f05083c260d34
  | 5, 26 => 0x203b081c123a10031f25031001030801100d050d13080b104808100539010d11
  | 5, 27 => 0x1013151e311201550824070d4e1b2008102f0b1014200304010120002501080d
  | 5, 28 => 0x2013120510200710003b132b070303293608070104445510102020200b103b10
  | 5, 29 => 0x100510011c012d05170f120b080d160320102f10053b2c0103080b1010050110
  | 5, 30 => 0x1203314e0d0b201f20050301050d12102020100d05171e101035071010073a10
  | 5, 31 => 0x2410293e2a04084103081e08200d20
  | 6, 0 => 0x201007344740580757202f075601280b0b40322803101008171b100508261007
  | 6, 1 => 0x105d5c200b5c08011008081057261047105b0101100b0b5a5910102620400b10
  | 6, 2 => 0x47075c5a5e052814105d010301074010105b01030103330808011f5b40200340
  | 6, 3 => 0x2010105d101e28471047105707105f01103a2010100128102001105d10100b10
  | 6, 4 => 0x7012803600b400719101028585d5d104020101010010110600740281f071007
  | 6, 5 => 0x205801105a0710014760205c084012203a1c10201f40035c6140570101055847
  | 6, 6 => 0x100307645e25570b4747106307104001102010280d62405d104710071015100b
  | 6, 7 => 0x5150368200b6710015a20101066100810200864652421284e5d200728200b63
  | 6, 8 => 0x4020055b10074744695a0110191057030110101057010f205c03282010101701
  | 6, 9 => 0x728011040280510405c6a105807101001573a201010010b5710101001102010
  | 6, 10 => 0x471007076c45106b2c070b47010b0308100148101010100703100b1540646401
  | 6, 11 => 0x430b475a05011001101010200b016e473a100b1064192f6d1047102025073010
  | 6, 12 => 0x47075d100f200710070505585c05070b101060100540076d0b0528602d01646f
  | 6, 13 => 0x1105d100b01200b10605e200b01580b1010202010014740070b1010470b0b01
  | 6, 14 => 0xb28014007191010010820100710070701194008200b03070b1007201f0b1020
  | 6, 15 => 0x5a1010010b5c0b5c0507101020105e013640050b072825471020101428100710
  | 6, 16 => 0x1010281907070b1c4701010b630b0b1f071010071010280810410163050b5d01
  | 6, 17 => 0x4747010840070510100b0b281047470110101019135857156310011011071001
  | 6, 18 => 0x20101505405d070b5c170b20053b5c6340085b5710011a5703100b0770251003
  | 6, 19 => 0x75a01102073102520470f0d72105c40015a010110472071030d201010052840
  | 6, 20 => 0x19051001105a0b7501206d10741010050701580110570b263a63575a10282007
  | 6, 21 => 0x105b4810665a1327031047201010010b080f0310010501100810401010010510
  | 6, 22 => 0x20105b10100140253e0b1e5b28100b07205d07072077762003100140080b1047
  | 6, 23 => 0x1010010b0728010128632810105d28075d1007101010585b10101001201c033b
  | 6, 24 => 0x200b0520030710200807016610052819070110105d58101003030b0b102b1010
  | 6, 25 => 0x1210101010100b405d20790101100b034013100b100378074010101010010120
  | 6, 26 => 0x5d070328105c10404710101020105e6d0110100b2013100110200b2020102010
  | 6, 27 => 0x2047015d075b0747245a0b0710470310103b0810014107102015400103030340
  | 6, 28 => 0x1028100b010166472010012001100b6d10604740050b2810130507076d0b2505
  | 6, 29 => 0x5a105d1310690b0719575c470820582001100f10470105105c3b5d0347071001
  | 6, 30 => 0x577a016419070747204f0b5b2808070b03076010125b57581040203f07470710
  | 6, 31 => 0x5247b646d20600b411020200107281010051060101010100b201403075d203b
  | 6, 32 => 0x6f406d07106005470b2810010147104757104003101007631e4728200b5b1001
  | 6, 33 => 0x16901101007204010100d3b475740101040100820100820190110083d200701
  | 6, 34 => 0x4020201001101010101010074005200b630b10104010100b4076102852200120
  | 6, 35 => 0xb0b1007475a100b2001010b10105d05015a5d47282001201007632020010b5c
  | 6, 36 => 0x10190b0b570b2b28101207280d07472040100b107c015a2003280b0701470710
  | 6, 37 => 0x2320100b20015c0510106f28105d6f35050b050b01470b6647470b4007205720
  | 6, 38 => 0x5b10015a010110081058105758247d2807574740121069104107101007011357
  | 6, 39 => 0x10b2810100b031920630b0b0d3b100110015d40105d64101010401020100b20
  | 6, 40 => 0x472001571047086610694010200b0510281010255b64240b135a2803100b2841
  | 6, 41 => 0x1019050b10400d100b01200b5d01100707011008465c107e3c47013b05013103
  | 6, 42 => 0x10808630b201076100120080120101010580b2001201020011f5c4047695a10
  | 6, 43 => 0x5a076663206f5a07472b01205d032010200740406060085b280b102810200307
  | 6, 44 => 0x7100b6601570b105d104010011c472801207f10015810405547102008012001
  | 6, 45 => 0x256610100b5c052058031001082010031010070b04014701086f0b0110104701
  | 6, 46 => 0x11c07071001101010072003200710200710100b580757014040281201800103
  | 6, 47 => 0x2010102820415e012b20011010085c570b0b812014151428104720401010100b
  | 6, 48 => 0xb10017608470135101001201e081e101010400b401010205b60102407208201
  | 6, 49 => 0x28584010010707010110051007101010102803102005172058105a6d0b204766
  | 6, 50 => 0x805080b01100101581010160d10100b58086610200110834010071013101010
  | 6, 51 => 0xb0b1020311b14204c0310101c07105d10070b6001105b4058100110100b0b10
  | 6, 52 => 0xb1020200720075d20631007202847600b2e0d071a105d0b572007100120845a
  | 6, 53 => 0x63202005100b015d100f4710660b0101763a0b170b106d4010400b05601e1028
  | 6, 54 => 0x40261a28080307105d0b8507102b100d10100b0b0b10070b5c47100b10102807
  | 6, 55 => 0x5072020292810072818101047140d5c03014701100103200b10012001105701
  | 6, 56 => 0x10b070107105d01401064101007070b5d01205d05665d0b100b101010052b07
  | 6, 57 => 0x2007074710283b10286d071710200720101007470b5a01085c0101011a10070b
  | 6, 58 => 0x16440100b100110281410105b080b20201041030820100b0d2010280b100120
  | 6, 59 => 0x70108101e10100b102801285d5c7628285b26010b24100b0b1f011f58075c01
  | 6, 60 => 0x75b281010280710206d4757405c105a1028141010070110012010050d0b6010
  | 6, 61 => 0x7100b012035080101106d0b0b6010105707201e40288608105d100310011010
  | 6, 62 => 0x4007100b0b0101200b6388050b87080b285b2047201010102807015749070b01
  | 6, 63 => 0x471001280103121010018a471a47100b102020895c102010080b1f404a640710
  | 6, 64 => 0x3a47015d0b1c2001018b10284201100d016d4064011069630b171e1007072028
  | 6, 65 => 0x108c070b5a661b05071020081a102010080f07282010470b075d4005
  | 7, 0 => 0x20101020101010470710636d60206647015a10636d10605c5b20201010100710
  | 7, 1 => 0x5d205b106d106047202010205a102010108d575a5810015d664747200b631020
  | 7, 2 => 0x108e102020205d660b20106d64206320201066100b20101001015810630b1047
  | 7, 3 => 0x7208e8e580107102020205d101007102020472058011007205d10205a102847
  | 7, 4 => 0x1020202020101010105c10102020205c20201066200b10101028631020100b60
  | 7, 5 => 0x101020102010280110202020105d2801108e108d582810201040205d20208e47
  | 7, 6 => 0x102020100b8e4057662820202020205d2010206410102020108d280157401007
  | 7, 7 => 0x15d1028102040200b10108d105d1001104001208d102010406428205d200710
  | 7, 8 => 0x10764282020100b101040205c5b6410105710101010282020100b0b57201001
  | 7, 9 => 0x40202810201010205d5a10401010101001205c5b8d0710401010071020202001
  | 7, 10 => 0x7105c5b2020475c475b106d1010602020640b10014001201020105810105710
  | 7, 11 => 0x102007102020201010105a100b104020200b470b20016d60202020100b10
  | 8, 0 => 0x2020202020
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z4 : ∀ i, 0 ≤ i → i < 112 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1372 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 1360 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1372 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496)))) (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576))) (range_split (range_split z5_592 (range_split z5_608 z5_624)) (range_split z5_640 (range_split z5_656 z5_672)))))) (range_split (range_split (range_split (range_split (range_split z5_688 z5_704) (range_split z5_720 (range_split z5_736 z5_752))) (range_split (range_split z5_768 z5_784) (range_split z5_800 (range_split z5_816 z5_832)))) (range_split (range_split (range_split z5_848 z5_864) (range_split z5_880 (range_split z5_896 z5_912))) (range_split (range_split z5_928 (range_split z5_944 z5_960)) (range_split z5_976 (range_split z5_992 z5_1008))))) (range_split (range_split (range_split (range_split z5_1024 z5_1040) (range_split z5_1056 (range_split z5_1072 z5_1088))) (range_split (range_split z5_1104 (range_split z5_1120 z5_1136)) (range_split z5_1152 (range_split z5_1168 z5_1184)))) (range_split (range_split (range_split z5_1200 z5_1216) (range_split z5_1232 (range_split z5_1248 z5_1264))) (range_split (range_split z5_1280 (range_split z5_1296 z5_1312)) (range_split z5_1328 (range_split z5_1344 z5_1360)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1937 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1936 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1937 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)))))) (range_split (range_split (range_split (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 z6_1072))) (range_split (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200)))) (range_split (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312))) (range_split (range_split (range_split z6_1328 z6_1344) (range_split z6_1360 z6_1376)) (range_split (range_split z6_1392 z6_1408) (range_split z6_1424 z6_1440))))) (range_split (range_split (range_split (range_split z6_1456 (range_split z6_1472 z6_1488)) (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552))) (range_split (range_split (range_split z6_1568 z6_1584) (range_split z6_1600 z6_1616)) (range_split (range_split z6_1632 z6_1648) (range_split z6_1664 z6_1680)))) (range_split (range_split (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)) (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 z6_1808))) (range_split (range_split (range_split z6_1824 z6_1840) (range_split z6_1856 z6_1872)) (range_split (range_split z6_1888 z6_1904) (range_split z6_1920 z6_1936)))))))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 473 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 473 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (2251552680696601907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128406__k11_aux

theorem PEqualNP.Outside.V_meta_128406__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251552680696601907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251552680696601907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128406__k11_aux.upper, PEqualNP.Outside.V_meta_128406__k11_aux.lower⟩
