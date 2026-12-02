import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130659__k11_aux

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
def goal_11 : Nat := 0x5533553355335533553355335533553355335533553355335533553355335533
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccccccccff33ff33ccccccccff33ff33ccccccccff33ff33ccccccccff33ff33
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xd5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3d5b3
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xccccccccb3b3b3b3ccccccccb3b3b3b3ccccccccb3b3b3b3ccccccccb3b3b3b3
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcccccccc55335533cccccccc55335533cccccccc55335533cccccccc55335533
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xccccccccd5b3d5b3ccccccccd5b3d5b3ccccccccd5b3d5b3ccccccccd5b3d5b3
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffff0000f5a055ffffff0000f5a055ffffff0000f5a055ffffff0000f5a055ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffccccf5a0d5b3ffffccccf5a0d5b3ffffccccf5a0d5b3ffffccccf5a0d5b3
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (9, 1), (2, 10), (9, 8), (11, 10)]
def r1sG : List Nat := [2, 3, 9, 2, 9, 11]
def r2sG : List Nat := [0, 1, 1, 10, 8, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x767389af68659dd021e7ded9183c7911125798bf00f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00505c0cf0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21e6a63529a84da26883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2f426bff4d94
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c0e68e38197
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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

namespace S_42
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (2, 10), (2, 34), (40, 8), (32, 34), (40, 42)]
def r1sG : List Nat := [2, 32, 2, 2, 40, 32, 40]
def r2sG : List Nat := [0, 0, 10, 34, 8, 34, 42]
def mpG : Nat := 0x7f
def pool6G : List Nat := [44152934891520]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3411202c
  | 3, 0 => 0xff0e8adfedfa8c967dd0b8ef4758da60472023434002564a
  | 4, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80000000801414000014000000000282d0000000500a0a0000000001400000016828000020040400000404
  | 0, 1 => 0x10100000101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x348330736303405334033023
  | 4, 0, 0 => 0x3403
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c86d0e4bf90d
  | 0, 1 => 0x72
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x89f0bd4d0af66c
  | 0, 1 => 0x13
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 5 := S_42.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (9, 1), (2, 10), (3, 7), (6, 4), (13, 5), (6, 7), (6, 14), (9, 8), (11, 10), (11, 15), (13, 12), (13, 15)]
def r1sG : List Nat := [2, 3, 9, 2, 3, 6, 13, 6, 6, 9, 11, 11, 13, 13]
def r2sG : List Nat := [0, 1, 1, 10, 7, 4, 5, 7, 14, 8, 10, 15, 12, 15]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9c4dd13f320d3cacfb8fbacca7ea1d2bc66d40bbbc896f8a0fae5aa9c77ee4994c51dbf7b9564e851b10e3646a4896c1f384416
  | 5, 0 => 0xfd8d7772ef2c2d88d5ebc126cb5d2961c43dd8e261952de640208292366ccbf522bb940816bd3049129291b90c3cc1b2
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f3f3aaaa3333ffaaf0f0ccccaa00
  | 0, 1 => 0x8888ffcccc00ff88aa8800ff5555f5f5
  | 0, 2 => 0xee00eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x14425438a0f43a0294709a541148a46082543982543882b41052a43892443a0254398a44188204
  | 5, 0, 0 => 0x1c45221c41695407105287104af53882502b8e20954e20952a7104a4538a012a80412a9067104aa7104aa5
  | 6, 0, 0 => 0x388254
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9133e4f95b244f95b1e036efe44
  | 0, 1 => 0x304bfff3003e56f9581bb06a71e9
  | 0, 2 => 0xf913fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc23bf7a359267ff7b9f0b662800
  | 0, 1 => 0xa243f98b423f98a2400f75ca7ff9
  | 0, 2 => 0xb422dde
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 16
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6342353ebcf1a94e87a2ff5ce926d079a070b518451450380d7527a72589be959359c2e5928e31257e3d3b052afc3575121868141cfd5bf31872cc60f63dc2a
  | 5, 0 => 0xdb2daeb8b37f3f509a7ddb1072cf6ba857e3d3b0508a7f91365e6ce42c89b5bf251558930fdaabe907006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x85100061008010000000021000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x891160313488
  | 5, 0 => 0x92492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (33, 1), (2, 34), (3, 7), (3, 35), (6, 4), (36, 4), (37, 5), (6, 7), (6, 38), (32, 34), (33, 35), (36, 38), (37, 39)]
def r1sG : List Nat := [2, 32, 3, 33, 2, 3, 3, 6, 36, 37, 6, 6, 32, 33, 36, 37]
def r2sG : List Nat := [0, 0, 1, 1, 34, 7, 35, 4, 4, 5, 7, 38, 34, 35, 38, 39]
def mpG : Nat := 0xffff
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6e052cb6
  | 3, 0 => 0xd72b3e6f9edc67e98fc693b95e54d9eb4664a9cc3aa850510756d72d
  | 4, 0 => 0xd72b3e6fb2f4a1b5a71197399b5b931976e5fe7b3e9727f53bfc7fd129f1a578
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8000000080aa000000a05f0000005fff00000000a0000000a03300000033ff00000080cc000000cc
  | 0, 1 => 0x5500000055aa000000aaff000000aaf0000000f0880000008800000000ffff000000a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x4033039384034073406340534323
  | 4, 0, 0 => 0x40334b0344bd244b0e44b0d4b0d94c4b044b0a4
  | 5, 0, 0 => 0x4b0d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa2087dfff30a8200f30af30a0cf5
  | 0, 1 => 0x5d93a26cf36ecf8000640cf5f30a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8420a66079dff8508620038ffc70fc70
  | 0, 1 => 0x5993a66cfe7ccfa0a46007affe70
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (9, 1), (33, 1), (2, 10), (2, 34), (3, 35), (9, 8), (40, 8), (11, 10), (11, 43), (32, 34), (33, 35), (40, 42), (41, 43)]
def r1sG : List Nat := [2, 32, 3, 9, 33, 2, 2, 3, 9, 40, 11, 11, 32, 33, 40, 41]
def r2sG : List Nat := [0, 0, 1, 1, 1, 10, 34, 35, 8, 8, 10, 43, 34, 35, 42, 43]
def mpG : Nat := 0xffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb984efbd9b2194bbbba077a7f92c801
  | 5, 0 => 0xbda03d2abaa424b4b4f5a5f554429f0f36835fef126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0ca0f00000a0f3030000030300f0000000ff0f00000000f0c00000f0cc0000000c00a0a00000a0a
  | 0, 1 => 0xf0000000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x38764376443054432104
  | 5, 0, 0 => 0x38054387105387055387045037044328705
  | 6, 0, 0 => 0x38704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce5bdfff31a30f7f212cfed0c00ad9c
  | 0, 1 => 0xcf08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfce0b8df031f30dff8c0ffe0cc20a89c
  | 0, 1 => 0xcf20
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 13
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8912180f036248fd27c8c12ba27dbcbb8856774a6707a5885b522c24b5faed74144b9063fa244af3869959f1f539d1d0edadb01
  | 5, 0 => 0xf14aad25de0dcf38c26cf6d0bc0e117bba6b9d24b9e75b0cb1a546b7a82f04c788bebc24859934fd7b039cff6aff7d044f517d914d45e4874c77250b3869959f2139d2cd1ecaff54
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x45080821008020018404308000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x552d8ca408
  | 5, 0 => 0x61b6030d80c00
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (32, 0), (3, 1), (9, 1), (33, 1), (2, 10), (2, 34), (3, 7), (3, 35), (6, 4), (36, 4), (13, 5), (37, 5), (6, 7), (6, 14), (6, 38), (9, 8), (40, 8), (11, 10), (11, 15), (11, 43), (13, 12), (44, 12), (13, 15), (32, 34), (33, 35), (36, 38), (37, 39), (40, 42), (41, 43), (44, 46), (45, 47)]
def r1sG : List Nat := [2, 32, 3, 9, 33, 2, 2, 3, 3, 6, 36, 13, 37, 6, 6, 6, 9, 40, 11, 11, 11, 13, 44, 13, 32, 33, 36, 37, 40, 41, 44, 45]
def r2sG : List Nat := [0, 0, 1, 1, 1, 10, 34, 7, 35, 4, 4, 5, 5, 7, 14, 38, 8, 8, 10, 15, 43, 12, 12, 15, 34, 35, 38, 39, 42, 43, 46, 47]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 155
  | 5 => 1300
  | 6 => 1639
  | 7 => 364
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6179f94761382868612cfe2b5f3f1bbd5e020a9f5b9a63315b1e033f550b96e054e0929154aa14fe5018b76e4eb2166c4e8e458d4c62dfde4c39f443491526ee49015a97484b917e48155f264750996e47369cb145463730452ad88243edbf0a434621a3414589163e781cfb3e30a2f73de59b3c3ca0441e3c82e03e3bc3d65f34e7ba0832da726231d6ace3301d3b3f2fc9653d2d613cfb2d58d2cc2b0842372ada66622aced1182972bbf7275abafa27075fb724da329f23f92e5022013a621ee081661e291abb1a8be3f3159299ec11131ccf1047e2fd102226230ff4c9440b86902d0a49adae09b5a3b50927f09807641bae06e3c9ff04d4e822004deb20
  | 4, 1 => 0xd637ff76d3c5c9ffd3c1755bd3a4819cd1be9b65cb21df3bcaaf625ac69282bbc57ee7bbc229cec4c1da6923c041fbf0c029848dbff5da4cbede9144bd024623bc57909abbc17431b7a8e856b79f5404b47f5c44b3b94fabb2efdae7b01a86cfae68258ca97c2603a38d4996a3835b6ca25f7630a1b27cd9a11ff68a9f3e2d739e2f25f39d258d8c9ca33c4d99e225179429054c926865c19154eb038f4989be8d9228f08d006a8a89798027877d1d7f85d7a9418480b92f83bac8cb8171d26d7f76a9e57edcb1027ecd67697e515aab7e0bf0157d5a0357784ed4027829b65c76be75297650f83071a80ed86b8f7170664e2ee065823e2762ba7e576261852b
  | 4, 2 => 0xffdef9ebff0e38fefef83d66fad198dff7c08bbaf563ec14f478eabef1244bfbefb0ee1dedb236ebed67d99fed33abb1ed034198e920685ce9159f84e85a19b6e6e2956ae6d131cedccadc9cdc64773bdbc6d60fdb7c222cdaec16e5d91ef94fd845471cd7082956d6d95bfe
  | 5, 0 => 0xac4f3720aa8cbcf0a9286ae0a3335a60a0b4e0e09f8afa809d3f15209cfcc6009a04711099f511d096fe91e0938b79b09230eb70913cbb3090d5dc908ebca5d08e3add408c7830408b066430840f56f081ecdd807d1636e07af38b407982f420792c690074fcbb60738026506cbbfce06bd446706a9a9c306905532065a3c4c064edbb2056b85070532cc470522b46c0507471804d9c68404cac7da042af6c5041b675c03ffde5203f1b95303c1af34038582d503438b1903366a1b0327021f0314dd5402bef26a02358f0c0230fc350215b14e0203860d018890600185bc2601710e11014ccaa501463a8600ef531700e5ed3d00530e6f003e24d0000d4ddc
  | 5, 1 => 0x13e18a9013bde2f513bc678213b89af21356e8661334975f12eb57ac12ea06b7127eca2a127cf45e1279bb3c1265ac17124ff75d11880ed81187e5fe1186014d117ce98c116c7d3f115ef47811575bbc1132fac010f42e7410a78dcd10828b19104da54e1049e681103cef80103ab46e101d109e0fe050000fca50c30fb812570f77fbe70f4708980f2a8e990f01383f0ecf330b0ea925a90e84b6c20e762abb0e65fd220e477b4e0e34c99b0dbf34970d9b810e0d80aa5e0d0ff82e0cf7a48f0cf534310ce4c7e40cdef2b20cd556730cb7c8ca0ca7fd6c0c6dbfcd0bf9fb070becb7520bada3a10ba5f8450b5375290b315f1e0b19fc790af08d3c0ad4caaa
  | 5, 2 => 0x1fa24e651f94d2af1f4d47b01ece06621e8c09c61e3a39e81dfcceaa1de2369e1d5c38941caa3c511c78fbc81c472fc91c3b7b8c1c1f98ef1c03ca061b8584651b3bd2e81b22c1c31b1a990a1aed01c71aec8d4f1ac1c7321a8decfd1a7fb8461a7315031a5ca6f41a5ba5bd1a59591b1a34b3211a16dcfa195d06d1195c3bae1950089d1934ed33191326ce18fc4c1918f5097d18c10cb218b3915118a310d01898d89f186eec95182ca02a17f70019178030ee1742c0f71733b7e1172cc2031720529a16cb086a16c413f4166bdd4216654c6c16610feb163db9df1630f7081606c83815d9081615a814db15031687147882891459cf1f1422e5c5140d2d8b
  | 5, 3 => 0x2c6ef4622c444c9f2c2775bf2b33e2f92aec014f2a9fe18b2a5ad9982a546ac12a2ee2052a05c55e29db709f299093852954c73a28e3b96828ba3aa628b6b30c2881d49d282155ec281edfb427e8467527a898da2785c586275e940a27473b5a2727d37f268c3bab25fd898525ba481225a4ed15257409fa257142d42511afce24d00ea7249683aa246c6c3c245b160d24271e1223f041df23c6ad06234a555422d6deaf22c3ad1c22af921b22a3d5d3229bae5122941e39225b5a372257e093224cd0b3222b6e5522104a6621e81cdf21746d5f214990ef211cc75820fc5f0320d784f520ba93e72082ca3a20284a931feaa83c1fe9f4ac1fda30c41fa62057
  | 5, 4 => 0x3958f9393937de28393268bd3881a7d5386800e238521a0a3823986037c7a4c937a94b9437a2bc34375ca3b0370a847a36f204dc36ad77513642b31c361a988335b20ca435a6c43f3595748e357ff3a7357a2fba34d6dc2334c56a83348bfe0b347cec9033e0a92533b003cb33aac899339ba2cd33823bcc337d8e36336e06553340252732e1079f32e0708632dd6eae32cad521323cd90532232e7b3201f2cb31214ddd3111ba90310a13b230f27a5f30b7b7ae30af16093051463230442fd530424a153036b7ad2f7d4d422f7c6b452f521e432f4629f92f18a6ff2f13ed722ed24cc12e4fc5ed2e36bdd02d4662062d309fc62d2316512d2007fb2c999882
  | 5, 5 => 0x4678604746639fb7465ff06445b59caf4561742044bef5a54492ea2a4477aeaa446babc94448a05b43f797de43e8c47943bee7fc43b4451e42ce974e42bcbe4542b7f7e0429ce087427862ee41fa4fae41e1173541dbea5c41c136df416e13c3412de75440b64eaa407055e33fc1350e3fac1e783f9f94f63f99a8563f380aea3f10107c3eef7aac3e7787d63e4638303de657ec3db918a23d61bc243d5daf3e3d32c4573d113fc73cbd5ddc3cb2a3803c9a64243c97d5203c9229173c71ba913c6739063c2e994f3be687ed3b96e62e3b7fcda93b6afbb03b21a0b33b0681993aa4ad7c3a96f2b83a2fe5ed3a1d0c7339e9088439e278e339b50fc339a02309
  | 5, 6 => 0x53500e0e5305f96352f58d1652ecdb5052d25d5d52924423528f6447528683645279a40f525e4069522572b151de8af55120a612510e887350e84762503f735b50383f6e500d447f4fb6745f4fb1bdd24f2490e54eaf526c4df53b804df42a3e4dbc5b614db111f04d900b0b4d8b1edf4d207b7b4d072c984cdc85004cc54eb74cba6ef54c6e88404c4581344c3aafb34c34d2da4c0e4dc14bdaa4624bd079944bc488064bb88e574b82c3654b7790da4b677e914aec311d4ac91d594ab12bac4a7500bd4a562ea24a23e29a49df523949d58329492f96aa48eba79f487c17004846543e4752ef07474473a0473096b7471ba7de4716129c46dfc93646ba367e
  | 5, 7 => 0x5da7f6ba5da314fd5d9b88255d40fab25d0ec56e5d0e826a5c78df7d5c76119e5c50ee8e5bd857175b9ee5b55b7a4e575afa443c5af857c35acbe5425a8f66f75a4498ac5a071e4959f24fc259cc92e859b022cc59931fd0597c38b65976afdb596fbc1f594e0d915942972a592a400958e9a64f58b3cf6358787dd9586b5fe75854e6865845c0ba5843bc9157eac9e857c9393357baf84757a288645778fbab573bf773570cb60656e716ac56e4441556d580b456446cc65617b81055a865a255982e0b5556807955286d7154dff83d54c728b654b9f82a54a9d6cf5471da745464297c54318c1353ca9b7853a9c0b2537a4757537135f05370800f53541b08
  | 5, 8 => 0x6a17c2be6a10662769824cf7696ae8a16907af3b6904710f68e7a3e168d798e8688b6ab8682152d567ec44fd67a26cc7677547a06746fe746741799966f88bb166eaf36d66e98d07663a2c8965f6cf1c65ea35186565a8336543f559650882b764d7eba864d67e7e64ce9d1964c027db6450aa756442389b643650b864324fe46409c9d063bbcd5a638ad1f0637e8ff162fb284562d9277b628ba87a62633e12625ce9fd61b2772e612b5e3c60fc61396097a824607fbfb060615ffd60379b816024d1146023c86c60199c1e60125ac76010df545fab60385f6d08505f4deaa75e5958645e53c8165e495eb15e1addc65e07e6b75df9ae9d5dd534a25dc9390d
  | 5, 9 => 0x7734a68a77033f9176b9332476ac497b76a1c7bc768f379e764aa12376393bdd75b531cd75a997d87598af0f7589384b757ef274756c01947524b2a474f00f0474325c8b73f82d0b73c7546073b0f0e8737db9a5731d28bc731a53da7312f3a172aa5db47295f1a3728b4b4471e915f0719cd982717a6cf07158692c71550cb77154f2c77153775470edf83870c7ead670ad210b70a4fc4370448b207036e71e6fec35d16ed6f5266ec688d96ea320946e9c2cdc6e8c84fa6e56fc946e4090876d841a576d69babf6d2b5a2c6d204f026cdf84366cc97c686cc413b66cc1c7146c62d54b6c093b316bee918d6b9cc9566ab602e56aa8296e6a8cf4976a5fba9c
  | 5, 10 => 0x84bd6b7984a8c807846a8c77844617358425e72b840416e283e60f7e83d52f2883c0252f83b25ff583a3614b8393328c83925a2c83789c0482cc9110823f5e8182049b9481f542fc81ed766d819ed115818f0ace816329678136fdb781128b9280fa48188076118d80034ba77fe2d9f97f83b4a17f6eab137f16be417f0b7d317e8102c37e68c9e77e3ac2a97e2656a37d157dd47ccd79817cbc62fe7c7320147c4874ba7c31cc357c277b607b9134997b1e21f17af4b4f77ad2567e7ac275f67a6bbcf47a4813b17a424bf87a102a6f79ef162479ea0814790dabb7790ac2d2788411997824fccf781ca4d2780ff07c77d749ad779fc6057796f93d77387ca0
  | 5, 11 => 0x9141d86b91376c2c9132b29f90afffa090aaf6da907a7d369044b26b903da398900c22c08fd90fbb8f5abd2c8f3712848f3681a58f1994e68ef158598eda7f1b8ec807da8e7b59778e6311cc8e2dfb888d63b4398d137b178cf08e688cd96a688ccb70c28cbeb1298cbea6b88c9853e68c49f3738c2483098c1586e38bbd31948b9fecb28b93feaf8b28bd2c8af3f5438aaf25cd8a8c8fb78a6ec77b8a42fcf48a28332189ee134689da044489cb059a89c2aa8989586b38894520d488cd837787ecaf8e87900801877b0be6873eac86873074fb870d0ff586e3a7be86e2cc5f86db470f86966548863b1db886224f248595c1e585497598853e6290851bcc88
  | 5, 12 => 0x9ea93d689e85fe339e638d099e5481c39e1feaf99dd9fe659db4e0bf9d2bec219d18710e9cd238e79c969d4f9c3bd1a09c29fad89c12a3539c013e109bef0a589bdec4779b53147b9b47016d9b3932a39b36fc0a9aa9cf5a9a9c1dfb9a70df379a58d4809a4def329a4249c69a2b79c599de6d8399dcebd899c9c6639987b6c29971357e9970d58899595cd49957edde9942031b98e14fa498df75e6985c8331985a6c5c9827716e9824741197c84bc897a2457d9650388d95f4d9a495e12632958024aa94fa12fd9430efeb9420b7f893d60bae939e0dbe9311240992f3151192f1b3f392528353924b90559215066691fa42a7919b30729170e3709168c76a
  | 5, 13 => 0xa98ede74a945f32ea91299f1a8fe8e63a8d10901a8893176a8740344a86b6b93a811796da7c33c60a75454a6a71c96cba6917130a6802190a66be874a65b6631a642ca3ba5e76c9da5e073bfa5d848eda54bd158a4fd0ce9a4f2595aa4ed5c7ba4e1f1aca4db8372a4c7a689a4c76282a4be8024a405bf2aa3eb4424a3e5f9d4a3dc850ea3951b53a382577ea34cac81a33b8e7ea2b2fb03a2762f0ca264d804a2258efca1eeab02a1c92246a1be5a23a1bcfba8a1b0f378a19955e3a18b1389a183fe71a166bda8a165c808a128e05ba1262d3fa11e52aaa117d513a106eee9a033f0599f8607e29f3c82d19f3004f49f1f742d9f1a55aa9f15120c9ed08dea
  | 5, 14 => 0xb7467dbeb74269dfb7395c81b7214f77b7162806b6cb7389b6b9186eb65c1cb0b654373fb64a7abeb6026fb9b5fc7588b5990c84b5616bc1b541c7ddb50ba07db4e2f20eb4d66b1bb4d4b421b4b07437b47e267eb46f3355b46e5445b451283eb42aee88b39e03f4b389b522b371c3aab339eab2b32f3dddb3257764b267f9bfb22f5d5db202776eb199bb44b15fcba5b083eb22aff5503bafaed038afa62509af4db812aea5bbfcae9fef6dae6f0f8aae44eeceae2d12eeae1cf4c5ae165e16ae063527ae055617adef3ec1ada18892ad10075facb617ddacb3c198ac75c0c6ac351f00ab7cbbe1ab24660caa99039daa8b2334aa415ddbaa1db0dfa9a55d93
  | 5, 15 => 0xc762ba86c73da73cc68e0f49c6187fb9c5bc9c9cc5b862a7c5b46a8cc5832f95c53fceddc51c4263c4c94827c4aa6da7c47f9b31c3b311e0c3891e5cc37aabd7c35169bcc33a7ffbc337accfc3238415c31338c6c2db052bc1e5f7abc199bacbc18bcd7dc16dd267c02e0b86bfe7fe3abfde1de9bf6578fdbee2b6a3bedd99d6bead85dcbe64050dbe5cd9e8bdcb6141bdb08b37bda86955bd9cad0dbd8b6d91bd6a612bbd041822bc6d4499bc5b6655bbda3d59bb6048dfbb490536bb467843bb42e4c0bb2192bcbae1c803baa8e39eba9c4cecba4a69a6b9eb6269b9e7fe60b9c346d5b962d939b8ec83e0b8bb1254b84ef79cb7b6f338b78f8d8fb766b95d
  | 5, 16 => 0xd25e2763d1eff6a3d1db87ded1c0b7b6d19f20e5d17ce1cfd170ff66d1278a44d1104c56d0f5ba53d0d7c53fd0bea981d0baf209d0865617d0830125d07bcf03d06cff3bd026d9cecfefa858cfc32784cfaf5234cfa3faf3cfa0c41fcf821606cf4a1f59cf3f142fcf38ad8fcef83ec6ce8e025fce398335ce2384e8cdeefb82cd5748ceccfeb866ccabb9c4cca051becc7fde01cc6e04f8cc68a47ccc5debf8cc4e273acc4460cdcc0b02b9cbe006f6cb35e145cb281c42cb27c903cace30abca5b5cd6ca17eaadc9d31882c9cfe914c9489d27c92116aac91c8000c90188e2c8e1517fc8debe0dc8c8cdb1c82fefd5c8240469c8023b1fc78979f6c764c877
  | 5, 17 => 0xe1499738e11d7c3ce0c261b6e05987d6e03026fae02e6213e0168216dfe8ce1fdf8da87fdf39e774df1b1f2cde65e9cede50bb8adde4355eddb30aafdd9f54e6dd86aabadd4744fedd384654dcc976f3dcb12a11dc9e2203dc8c5035dc1f5142dc12c5fddbc05beadb79445ddb135b6cda7f088fda0f5abcda0a86a7d9f60edad9be8b32d8aba34ad88bf795d82c6218d82974b6d7d3f6fad72b2fb9d6e5dcbed6ce26a8d6a1d2a4d5f0538dd5e4ae09d5d0263fd520e5a2d50e34bbd4ebbf4dd4cbb65cd4ab40f3d4a28163d423edefd3adf55bd3ac688bd35b84a3d35b6a8dd34c419fd32a06d8d3244049d2f24b3ad2ba3660d294e4bbd29048cbd2629d34
  | 5, 18 => 0xeeabc1ceeea4e228ee1ec0e8ededcdb5edd2cb2dedcf51b2edaf8e97ed04e08fecf491b9ece53fbfecdf6a80ecddf0ebecd41559eca8776eec61c221ec3cef2dec300b01ec126949ebe18f8bebc1cacde99bd99de958383ae92a1778e8bd0804e8b52a75e8128cefe7edd5f7e7dd90bfe7d9cfc5e7742d13e74ca1cae73abe16e714340ee6dc30a6e6d0b57be66055cbe648d339e562b2abe55a9aa2e552c33ae546cb69e538673ee5376f49e49b7520e4633fdce444da8ae40c3b9ae3e6c1fde35bb5cae327f68ee2a76281e2a756bfe2a139b9e271bf0ce25a6f63e2442ae1e2417db4e235302be22f7605e22da725e226fb16e21ca69ae1eae8a0e1542b58
  | 5, 19 => 0xfb844fd0fb3012d7fac96fe9fa5a1a50f9fd0b38f9e1ebd9f9e11379f9623d11f940030ff88c219af84b4d9df849e6bff8139ed1f7fa3dd7f7915d9ff750f6f2f74a4020f749c5c8f6c5c8b7f6955b3af694b054f6899ef2f6785f76f6303b66f626fb8df5c8f716f592cfb6f56711c3f55d9a54f55d3e48f55a367ef4f352a6f469b8abf467b41af44c14dbf4467598f43e3b4af41cc06bf3f8f2e3f3e9eebff3d732e6f3aca69df35f8ea3f2a86389f27cb5d9f2485bf5f22f6d0cf20ab78ef1b5a9ccf0c40833f0b2601bf09f7154f09a1ea4f07c7f74f077187cf0765265f05e2baef05cca89efb622c5ef42d970ef3a2caaeef61e09eecc1e07eebbf347
  | 5, 20 => 0xffea8290ff3065b5feb5627cfe866bbefde33e85fddbb57afd8c9b0bfd8b1a89fd55c137fd33e2c6fcc89487fca003c5fc679dbcfbfbb105fbf5de14fbd8ac4dfbb50c8ffbaa2cb8fba22fe4fb8ffaab
  | 6, 0 => 0xa5342360a129ff60a11b0e409cfcc600994c971097b2278096ba66708d2a13f08bc0d810899640408106a5807cef4b9075ac928071e703f06eb7e8706df55bb06d7d66a06bd44670681b7310676f4c0065da0db065899fd0641460f0620cd1f05f81aa305f2644e05eb91c205d8c12b0576dc48056b8507056137be052e6d76051c973804eed91704e60a0004a4dc71044072160414d7cc03ea113f03e493d603435fa9032ccbeb024cf25e0247681502447f300239e0cf02358f0c0215b14e020f46c201b79836019c759f017d8302014a85b600dfbfb200dc52b600d42b0900bc891000a6b81b00a5f552007238fe006e62e8006385330052f327004e8435
  | 6, 1 => 0x12ed435a128872da12695a651265ac17123fce6e123eef5e1228879112073fd511b1fb5711a5f90d11958b27118f654f1187e5fe1176efe1114cf5301111d7a3110a812c11055f37109c7a33107868e4105f4338102112421015036d0ffa72b80fec34cb0f8d91a40f8615460f7d17950f05d28d0efbd4b60ef018990ebd3c3e0e9f36a90e7b29040e4075420e28fd9a0e0011780df2a4000dee37fb0dbb5ba00d9b56d40d104d6f0d08dbd20cec2fdb0ce834fe0cda18cf0ca7ba850ca0a5620c8240e80c3e5b2c0c3880320c1b28770c1405810bbbcef60ba5ffe80afc247b0afb942c0af52c990aea33540ae4e6ca0ae04f580ad1029b0abf0dfd0aa8827a
  | 6, 2 => 0x1cd3b5f21cb5ae901ca526cc1c96c6c11c7627cd1c7327031c5764711c3480f61c2fdddd1c2539241c1f2c001c139a9b1beee2651bdb2b091bd33a4c1bcf6ec11bc9bf551b92ccbe1b8c3fb11b5707431b3cb2331b0c39401afef6831ad756961aae3e671aa0064d1a4a1ccb1a2bff0419ed20b919dc7b77196f1ee6195cea5819530258192fbe8e18ef80a218a310d01850f8ab1807e03c17bc8d58174650b4174209fa1736ec31171b592b1698aab2166de8e6164d9d0b163e9e61162a4ac6161ae4d915c24f4315891699158493d31510fed2150a2aae14fd410c14ce03d314668ff11460316c1458c90414094a4813bea74b13a479c8135a798913170dc1
  | 6, 3 => 0x27db42b2279a239c279820792713bac3270a711d26cd203e26b5e28d26a0d28e2661b62325f19b1525f1402225e44f562565c534256305df255da87e251c6d4d25157a3825013f4b24edc06924c565e924bcc62024839a84244a992523f7e92423d78f4f23b3ee7223829a9723240b7d226b11fd221b0c02221029e02204794121e5d394219d30942185dc322168edd52148ada22115985e209b4ff62091f630200b598f200144091fed9efe1fe544b31fbdc1041f9ac4421f973ac11f8c9b4b1f66add81f608e4f1f57c60f1f35f3c21ee177821eb9f6d91e8492181e7b22251e432ebc1e3699981d6aac491d6753d01d43eef41d4209d41d3667181d14cbf5
  | 6, 4 => 0x323d745e323b04003215e6e931d9a89531a955b8319bd0f1317c85df3165f22131531556313ff6f13123820230db267130a95f283084cbab3073070530501dd530489e8430378bb4301338972fd435682fb96ee72f7931982efd60232ec30dde2e722b722e4fc5ed2e214ea52e14fda32e0a8cdc2dcfcd5b2dc1c7eb2db5bf032d4c41cd2d1df0f32cf8df132cced7b12ca97c632ca42af32c999f432c702c9b2c62f80d2c424d2f2c2ba6c32b7c8cba2b6b5ee72b4d31872aedb98e2ad725d02ab154682a8e38012a7fcd882a580f082a4617db2a20fa352a05c55e29e43ab429daaef729c39fc329a0a1012988f4a628ea41dc285649b627f6552627dd921f
  | 6, 5 => 0x3b43e0af3b26d2b43b133f053ae9ce7c3aa150983a9251ee3a908d8c3a1868773a0b35ab3a07fc2a39be87083994a07a390ef9d938d61052389a511b38867c7e3883939938713fd238355f58381912ca37ebb3b637de6d0e37a4360f3763c881375de22137501a74371896cc3713785236febbfb36c1927036b14d6736ad775136a852593689d74536305869362be7c53605aee435f894c035f1639735b49f1935b20ca4356e6540356d0a81352e029435117fd63502c79134df045a34a490a5349e05c73487447e348472b4343fe8583421f46e341502da3400e6f333d0dcb233ccde0933ada9fd3365ad37332dc8803311addf330e11d132e8b198329855e8
  | 6, 6 => 0x4617139e460f360f45eea10e45c70ab4459c1d88456d3939450e77d244bf25da44ae5c534493177f446008754417387d43eb9c0043e011af43d9318343ba616543ae911b438b956f4381c790437622bc42fc45d242bcbe454299dca04222ec90420b41fe41dd34c941be0b9641b2e95a417aee8941747fea4166473441593b164140cd97410db20140c949ed40a1732b409e874f406068d94014a7a4400b62243fe6d0203fbbd1853f63e6a53f5f6e2a3f58b73e3eab37e83df681a03deeeea03dc571163d9e4e8c3d5213f53cd185bb3c30518e3c19bdd03bf2b2f23bf267513bab1c3b3ba884183ba04c273b80ccf03b7905f03b5f7c263b5a2ad23b502d9f
  | 6, 7 => 0x525ad3085242ab1351f17fa151df685151cb541a51b99edb511fe0d850f4d22150d3c3545084d2bb5026aaa74fbd83324f9403b04f8d01c64f36a8fa4ef7528f4edff19d4eccc3b74eb8e0a84eb4cb024e0c10084df42a3e4dddc82d4dbaf5b84d76cad54d75bd7a4cf47dc54c695f2f4c437d8d4c3192514bc470c14b98afb74b7c5bd24b773e2b4b71628d4b564f6a4aeff43c4a9409a14a6377094a4ec00f4a448f5a49bbcdbb498f96eb492db8714926125d48f0679248bdf19b48486d184846543e4810379347e8534847734742474473a0472d45c84719ee1846fe23f946ea479546c8754846bba3f946b77d4d46b0fd4046afff2546a0b1c8465417d6
  | 6, 8 => 0x5b9368795b883f5c5b6cb8cc5b5e85cf5b29b3015b16d7eb5b0b85175aed01b55aafccd15a8973355a42afcd5a1b90895a17286e59d9d78f59c77d63598b121a59386c4159372e4b5932b7e759264936590f182959040bb458ea064558e90e9258b3d62458818b0d58771c2f586b5fe7585a206b58539fbd57f2f86957ed591d57c23440573bf7735731390e56fea4e556f5181f5691052c563970d35625c89f560fce295601bdda55d1686955cbafb455abcda255a2a075557c877c556daa6b554397535508e2d854f3f7a354ef339c54a3d162546dba3c5459bd415448318053a9c0b25398e7985359d89f532edde452a77b9352928e33528e6f0e525e4069
  | 6, 9 => 0x63d65d6363d33330639eab3a636d759c634443056339daba630dec1a62bc853c626306b3624a8f4a62245fcd61eeffd361e55fa8619cc7976190f019618715b36174691e615f5498611226aa60e1a5e860bf03996097237160913a9b604334d8601f991c5ff763025fbd5cf25fb633b45fa9a6d45fa6fdf85f93ec695f7f8cde5f723f935f63c78a5f4ea8085f4286c85f3bcd5b5f0c0bd15f03e1925eb876485e87be1a5e81c4ba5e495eb15e428dd25e220fea5dee83095dcd528a5dbd96515d83e51d5d5ef8fe5d52cf2c5d16eb6a5d0d15d05cfd57065cf699ec5cd4cafc5cac685d5c625a425c5a6db85c3de81d5c2ffecf5c0f6e165bd964395bb8ee69
  | 6, 10 => 0x6c98bed66c8d4c376c7207636c2599056be9f7296be11edf6bc5f66f6b8a6b946b8547cd6b7e1d866b4843956b35ef546b15673a6b12047d6af58ca86ab0ed606a538e006a51b02969fab0fc69d8b9f9697dc16769508d1c69405ffa693d0fba693ccc62693590696907af3b68ebbc9c68d3467968b03bac688b6ab868834f706873a3d2684a886f6845ee996833f4b1681f4fb26814795068028e1467f1849267ea520867bf64dc6768cb326749d4146741099567341cf766f93e2666c101436681015c6676a01d6673b723667202b2663472cc662e0ddf65ce863665994885655cf841652d822b64f23adc64c8b1ab647f185d641b4c946417500163edc54f
  | 6, 11 => 0x75c34b857589f6ca7553144e752124ba751d5a0375082a0e7490f7cb74881f92748625b6747b217c747a5e3473c684357398dd187377420a7372dd2a7343099c732946597321981072a81a0f727e0865726aee16723fd76f723743d572289932721937e571e1419571d907ab71b38e0e716255aa711a99e3710f716570d06c4270cb5ef370bc8c2e70b0f40070686032701e0ae5701b807a70006a3770004ba36fdbfcf16fc353656faa02f76f9a12296f98faf86f77ea836ef8ddfc6ed965846ed6f5266ec688d96ec447fd6eb67e6f6ea87dde6ea190fe6e9a93dd6df685cd6dec07e46dda5ec46d94a9e16d91828a6d8f2edd6cf75bd46cf2ed4e6ca1fada
  | 6, 12 => 0x7f30ef517edfe7cc7ebbf4bc7e7e19de7e566a9d7e3df12d7e257dc57df9641c7de3719c7dcfb63b7d898c607d5b77607d2ba8fa7d295bfe7d0f09027d00c8167cfc59ff7cf0cbe37ce858337ccd03947ca7fd967ca7534a7c97770a7c8fff5c7c8add4b7c7887547c411d9b7c07fc297baff10b7bac92e97b8c72607b6395e07ab480777a9809b07a39fd197a2360f27a134c4a79edb54079d52c9979be6f2f79bcb67679b63bd279b064617993a4dc796f6c44795577ed78d3ec4478d3c20578a8d4d978a8748178470d6177b90ec0777adbbc77405a77773930c1773843f9772f819277085e5676dbe08576a83d07768ef8cd7689d415767fc3f97634a673
  | 6, 13 => 0x88bf47578899e77187edc77087a90de187848a61873e464e86dce9bb86cfcaf886bda48586a84f8c86a25fb1868500fe8663bcba863e93e886271f0d862489c3861c275685ecce188574abd7856a014e85501bf7851268ab8472cb39846dd69e84674c8284643010841cd801841c812983ddfb2383c2805583b5df3e83ac6f4b83918a0c83838a138383750b836e73238357951f834db686831acfd782ed4aff82e24aed82ce74ac829c54dc829bf96f82753c1a822a8302821bf4bb821aaa56820409e08165ce1c814a4d79812f08a580e1e2e080bd0e7780838226804acbad801db8b6800c196e8006dffd7ff47bee7feb15de7fa6dc4d7f8cc0867f62b421
  | 6, 14 => 0x93041a5392e468d192da036f927d8a189278aeda925df78b924f3e19923a35c19238cf42921878a291d6f82a91b5f4089168c76a915af28d90f5ae6790d1eba0907e7ead904144bb90377a48902da9558fe17df88fbf85278fbdd8338f400fe18f2822fb8ef9abb38ead2ce58e7b59778e508a318e4db7598e3be9d98e083f988dea7de78dcd129f8d90c3478d8796dc8d744d488d38ae8e8cea40e08cdc54a18cd019958cc1c2728c977a618c7a51d08c7904138c1199e38bfe6d648bd7cfe68bbd31948bacf8b48b68dee98b63a74e8b2b1afd8a877a328a4dba738a138ca88a0d6098897796cb89704b598929364a89139c8c88ebe56b88cd837788caec2b
  | 6, 15 => 0x9d3204329cf79f539cf623e09ce595d49cc015c59cb1171b9cb109e29c888f039c4d174b9c1938909c12830c9bf3e8059bae728c9b89b3bb9b77b64a9b4ff8989b01eb149adec4609abbc7df9a6106c89a1089eb99c2fb3c99abb96b99a54ddc99934348998977239983576e98d9d94398b9cb4a98b9b84498aa4ed79880de4e987f61ab9824741197c5da5f97b7a722978bcfae972803e59705975396f435c096a337e19699072c9696fd62965ead859656c983960b4c0295f0f0f495c6ffa795b618d19599b7809564fb539557469b95510287954fc74a95215002948a1078941b522a93cbbaea93b60d1d939cbeb693859cfe934bd77f93461024931ced1a
  | 6, 16 => 0xa766a6bea7428cbfa6c95edfa6b53d18a674ab1fa65f6e00a63606d4a6082834a5f7f6b0a5d92692a5cfd475a5b4b164a58480ffa55f6d3aa54fe0e4a52479cea4d602dfa4b6375ba49e7f3aa49e4fe9a46f0cfba45f851aa4220cd4a3f4a4d5a3c7a95ba36e6f7fa36816dea314574ea30fa849a29da793a2203348a1da96b2a1a8a8f3a1704155a05a0ef8a052ce66a00db3cd9ff96ecc9ff3a0749feb4a129fdee13a9fd7adf39faef6e69f6ab3669f3fa5819f1d576c9ef08d259eb2b83b9e9525af9e6464ef9e54a6b09e4d304f9e342dfa9e221e8b9e17d6a49e1212839e112c7e9e105a449dfb7ec59dc749459d69bf6e9d6274109d580aa19d41fe40
  | 6, 17 => 0xb1ef0574b1e11f87b1c677f9b15f024bb0d3902fb07e66f1b062755baff5503bafd6fc75af982155af76c5faaf68197eaf4dd4ecaf3745e3af170be7ae9f071cae8418a5ae7e83c7ae417a9eadfb173aad675019ad55f269ad4ada1aad29fe3dacffce0dacf73a6bac7aa112ac773d11ac635487ac2116deac054cbfabe14c4babe0abb4abd56aafabd1feeeab8eb72fab603923aafc0879aad60166aacd6aaeaa1f95ffaa11d646aa0ac631aa033b48a9fc634aa98ede74a94c0af5a934affca908725fa8e73a75a8cec452a8c18a2ba8a76fe2a887040ea835d8cba82d92f8a7e5cfe1a7db9f2ca7bae2b5a7b61d20a7a8cba9a7996183a7963b04a7806d5f
  | 6, 18 => 0xbc15134cbb695a21bb5d311fbb517d14bafd2097ba96e963ba56c138ba4e1ae6ba3dfd29ba37939aba257d86ba1ad415ba0c1e4ab9f737b6b9e8d267b9d2eb17b9aafa28b9a58537b99cb93cb98e44a3b985009db9844959b970740bb95abca0b959e440b8db0dd8b8602b0ab801a2a7b769df0cb7625c80b744daa7b70a2e66b6fe90b7b6dc2425b6c2968fb69f46ceb65ac316b6189adfb6112f69b605107ab5eef771b5d95471b5d0bb12b5b61fe1b594d7ccb58468efb56686c0b559476bb531add2b52dd36db4c7c63eb4b25630b467f620b3fe7b55b3a8c749b3a247bcb37e39e1b371c3aab2e7b4b8b2daa725b2d295fab27df39bb2416c3fb225caeb
  | 6, 19 => 0xc6c2c46ec63a11c1c60c3c7fc605df39c5fbdb10c5775f3bc570eb6ac56d5a1fc559cacbc555a841c4eb5f49c4b98a07c49b8533c49b152fc481cbe0c46f53dbc467a9dec452974bc44599cdc444ff07c4131d13c3c8a28bc38718e3c362e206c3535d10c34440b2c2ddb837c2ca8f84c2b8187cc2891e45c2638facc226b132c216282fc1ec0d1dc1dc6d1ec1d923f7c1614bf5c1557cc2c0f653c9c0e307f2c0dab955c0d1fae6bfe9a7acbfe19f1cbfc70104bfb6f597bf076135bee48737bea290b5be35b967bdf8ab5dbdb6cd7cbd9dcd88bd98d8acbd7dd406bd5c0f4cbd3900e2bd056bd2bceca5b7bcd55f2bbca2d123bc865b24bc61c50fbc23a41d
  | 6, 20 => 0xd06145d8d0205e94d01eaf31cff923f1cf96df0ecf785167cf769866cf4d643bcf37c7dfcf2461becf028f71cef9657ccef5e85cceef590dceb8b07bce73e003ce4803d2ce21f670ce180770ce04939fcd49a348cd45c676cd342c67cd33db3accf0b202cce4d2c8cccd4d7ccc7481eccc737491cc6a83cbcc609140cc2d8388cbe69094cbd69ce5cb8cd648cb7f938bcb65bff2cb658819ca88d0a5ca74f542ca4432e0ca3be544ca238802c9f275fcc987905fc97314a4c94c99bac9489d27c91db855c91917d8c8df5367c8daeb22c8ac770cc8303d1ac82b6f88c823c974c80ae1d5c7b9c636c7b80db2c7893b1fc76a2f79c756fa31c7110009c6d76fcc
  | 6, 21 => 0xda548d51da36196eda24e9fbda24aab7da06bdc4d9ad83e8d9a5c5e5d98186fad94700ddd914df85d8faa5b2d8ddc3c2d8cbd31fd8a89942d8a42a50d8941afad86611b5d8536ba0d84a4f23d82c6218d7e7bd5cd7d96735d78115e9d76fb0acd7383308d6f034acd6992361d6927b3bd68545fad63d077dd6169a2bd5de1d33d5b68aa6d5a9c7cfd57680fad55f4066d522a940d5113fb1d4ebf4d8d4c3fa53d4a13aefd4935654d40006c2d3d29fe6d3d29e6ad3cbb645d3a18879d3811ad7d336b3bcd3353849d3316bb9d32e3692d2f2baa9d2cfb92dd27a6097d1c8c824d18926e9d124beffd0d7c53fd098c201d08351f3d07e2ffed06cff3bd068ad31
  | 6, 22 => 0xe3e48421e3dbdd98e3a1fc78e36912a6e326a8b6e2d45c5de2a11c56e264110ee2414348e232d1c0e22ade9be2147f18e1e8a0f2e1c53933e1c14c82e1b50941e1b373f4e19e9fd0e160bdcae14705aae0a36057e0661073e01420bde00a84efdfe418d6dfe3c182dfd25045df9f4669df9a3c55df833448df3a75e9df05dceadeee039cdec61877debb1409de9ad4b5de9941bcde91a380de82adfede5a7b44de403ddfde26f9f0de19b49bddf3d8bcdddf39daddda21ffddaf6a5fdda32940dd8fc2e2dd807873dd3e05addd38391bdcc71c7adc6a7de7dc125005dbb42580dba12a6cdb8c6b62db48d195db0b9d85daccf9bedaa6cbafda704756da65d28e
  | 6, 23 => 0xef23f176ef16e45aeef53c0ceef2025feeee50cdeecaef0aeec8a9d7ee97c940ee9177c6ee69e870ee305f10ee288b79ee156342edf0947dedec645eedaa26b5ed54e805ec5b33e9ec2c25c5ebef5d24ebbd1d66eb6fe10eeb0e59f8eadb86d9ea99057fea704a4ce9ae427ee9a8a9b5e9a5ab94e919ed6ee8c2d732e8bd0804e8b4c231e88e90bce866eccae8523097e8447054e82f83d3e7a0fad8e7810687e6d0cf1fe6bd360de69f2c6ee6995140e6676291e645f105e5afcdfce59a62a8e58aaaece5765a4ce5734da4e56a6bdce4a13d3be49d433de4940147e48a8095e43e36b0e43552a9e418dcaae40c1ef4e40ae089e3f4c537e3f47d4ce3eeff18
  | 6, 24 => 0xf991393ef969bdbef95b49aaf95670f4f92de08af918f3d0f91140acf8eb6c57f8cf18e4f82262e4f80b90a3f7f87894f7cc09e0f7aed73ef7a3f732f78ba577f783c080f72fb610f7221c5bf6dc9948f694b1d5f68c3fb3f62fe155f60338c6f5f5e5bef5d4d24af5878b2cf5744e06f5626d86f54eb6f4f4ceeb49f4c6adedf46a1ac9f416d68ef4070372f405691af3e1e5ccf3acad5ef383db48f379b7baf378154bf322b7c8f3147394f2f65ccff2f1a6adf25147f7f1e63184f1dc9d60f15b0f33f14d1ceff14b846ff125d6c5f105962af0a01b43f088b666f07a807cf027e6d0f02704c5f023e5e6f00d287ceff74a55efd795b2efaf8874ef3c6d16
  | 6, 25 => 0xffe5ed26ffb30a36ff81393dff766f6fff72f83bff3086a2ff2fd54cfed26b6dfec4906efe7dbbcdfe785e44fe24fcc1fe055f72fdf660c8fdb0aed1fd6f4485fd6ebdc5fd436684fd3b7238fc916b77fc59510bfc296011fbd84890fb9a5299fb952e21fb8a11d5faf89e70faf84ccdfad89077facb8309fac8fe66fabc8febfabc845ffab605cffa824fadfa483469fa1139a2f9b7fb4cf99a293c
  | 7, 0 => 0x2f22d3be2e6961b52d532f8b2b3f99ab2a8e380129ce8d8628b930c127f7ce2326cd203e25ef70e42512194c23f7e92423941d5b2371b0c922bc7a4a21dbd77a21c360112194e8c92037d4601f7033c91ebb578f1e8492181b5235001af698e819fcdcbd19e066be18c9ab1717fa5bd4176629e4167dd83815f49f2e158fceae15118c4414bc681a141ca22911d71130115886ef11517b4b0f49110e0e7023560e2d9bc90d2f80320cef9b9c0bde243f0b101f820aea33540a68c50309c790d609bd6021097b2278094cab3008ba44bd06a6168f0641460f062b20790628cfec0612cec7058fe465053fdb7b0514ee4f049d523e0352024a0333322c02a51099
  | 7, 1 => 0x573077e955659c3d54ddcc1a54bf01675406ddd2532edde45191496950d3c3544f36a8fa4d09940e4bf1d4da4b8a6aaa4b5bf3624b50a0ad4b0f74944986315f494c888f47e3055c47669837462662154617139e45e89c5645dc8d81432eb00542d065e6428384d841ee0ce141596a6a413b5f0540c31e4040a7d96c407063f94058deb63ff40e363f84ea353f42ac8c3e98d2273d3837b33d1f024d3c699caa3c2024113c08d0233bb9ee623b28c1d23adc66a737bfde2837bdd503369b9063365ed8e43654b14c3602a4dc35ad773a3587aec63499f58133f32efb33ec86d531b0149c315a125c312b9b143111e8b030db26713088422c3029c4c72f41e492
  | 7, 2 => 0x853d32d182bd1179826826e88230e94382035668819f81f98151f4be81454d0180538a1c7ec1478a7df55b907cf4cfdc7cb1d1a97c8fff5c7c65767e7c1ba1ea7bde9db27b34c34d7b00d6f17ad601e67a0fba2a799e4e4d7946e4da7923caef78fd1a20777a736e752ef0a873774c1c71f6c46271c84d1a71ba3d067167d63b6fb56d036f10f21c6eef96c16dfce96c6ce020e06c7b909a6b5a1d126b0cda836ad909ea6a9a7a286a463b75699866c669753411683a5af26837ce9a68028e1467d2fe1a6779fa3d67219c706631b1d66580f8fb6417500162887910600da1ef5f507eba5dacfec15cdb44d75b7628385ac8c95f58a11c4f5852aa0a58329c11
  | 7, 3 => 0xb784616ab7009315b587319eb5005bf3b469ededb37fd439b2fcac0fb2f0e612b2d69316b1c4b535b001872daf9cb6adaf85f943ad1c22b5ac515e29aba98c89a91e7c5ba8d480a0a892be35a835d8cba8076183a7a8cba9a530e5ada50cf6aaa49e7f3aa473f9b2a3ae2370a1ed2319a1ba140fa145a79aa13a1d49a0d98e919f1817309eb346b09e1212839dfb7ec59db90ea69da04c4f9d85706a9d0893a99c21b054994ca46b9929642998fa57c198e7d3eb9812195e97945ce796690573958f6af2935188d7934b6f31931a594092ce85cf926b8b70915af28d8f977ff88e7b60388bed52b389bd03a7899c58c988c56a8187fdaa9c86e3004085850d46
  | 7, 4 => 0xe4de95fbe4669130e3fc6b4be34b7d3be1e8a0f2e1ccd6d3e10fead8df5e157adf139509deaec489de89143fddfd62dfdd60eb97dcbcbfbbdb97fcc7db4c0b13dab582fada270f2ed8bda17ad88393c4d8310eedd4bc95c9d4ab1eebd3df60b8d2ad1fe8d1e789e0d1e22b2cd182b960d134b39dd08351f3cfd813ffcf99e309cf73437fcf423319ce74a57dcd6708c2cc6d2730cc52e996cc33711ecc1e5397cc0856b0cb1ed0afcb17515ec9cc12fdc9c5acbcc90d9a38c8e4772ec6644f4ec5acfdc7c4efad0fc2ce5cd8c1d923f7c13068fdc095c867bdf12f0bbdc0bc7ebd5bebfebd52b618bcbc374bba3560b2ba2ed696b98a0a69b912fa03b7e37ecf
  | 7, 5 => 0xff34a24cfd67bf67fd31b98dfc4d7feafc1c99c2fbf2f866fbc9b57dfb710033fb2154dffa8c0fccfa629f43fa1a215ff90d7141f8333900f7ce6880f75095aff72122fdf71d06d6f5a92930f57e7fabf4e5db48f3fd437bf3b8b91ff365579cefb05c7bef72843cedb8d4bbed387f54ed329c60ed1d4acbed04d362eaf55d81ea312f18ea2a252fe9fccae0e9f8bff7e9bee8a2e874b84be8457dafe78a70b2e68341e4e645f105e6208924e5543860
  | 8, 0 => 0xe9475e4de2354b11ddfd62dfd975ad84d0d157b6cec1e1d5cb56f506c8331584bcaa8a54aeeb5503a7be4e76a088bb9f9e01e506983672418151f4be7bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e791f8672b614de6d04058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc0000ff88ffff0000f0c0ff000000ff00000000005555ffff0000f0f0ffff0000aa88cccc0000cccc00ff000000ff
  | 0, 1 => 0xcccc000099995555000055550000000000ffffff0000ff00ffff0000a0a0555500005500ffff0000c0c0ffff0000aaaa
  | 0, 2 => 0xffff0000ffcccccc0000cc00eeee0000eeeecccc00008888aaaa0000aaaa3333000033ccffff00000000f0f00000f0f0
  | 0, 3 => 0xaa000000aa00cccc0000c0c0ffff0000a080ffcc0000ffcccc000000cc00aa880000aa88550000005500aaaa0000aa88
  | 0, 4 => 0xaaaa0000aa00333300003333000000007f7fff550000aa55ff990000ff99999900009999ffcc0000aa88ffff0000ee00
  | 0, 5 => 0xffaa0000ffaaff000000ee00000000000f0fffff0000a2a2cc330000cc33a0a00000a0a0ffff0000c080cc880000cc88
  | 0, 6 => 0xff000000aa00ffff0000c0f0ffff000080ffffff0000a0f0ffff0000e0e0ffff00008080c0c00000c0c0ffff0000aa00
  | 0, 7 => 0xffff00008888ee000000ee00eeee0000ee00ffaa0000f0a0ffff0000c4c48888000088880000000011ffffff0000ffaa
  | 0, 8 => 0xffff00005500f0f50000f0f5aa550000aa55ffff0000eeeecccc0000cc330f0f00000f0f333300006666ffff0000cc00
  | 0, 9 => 0x55aaf0f30000f0f3ffff0000ff80000000005577ffcc0000f0c00000000055ffaaff0000aa5500000000ffff
  | 0, 10 => 0xffff0000aa55ffff0000d0d0ffff00000055ffff0000ff88ffff00007700f0c00000f0c0ffff000000ff005500000055
  | 0, 11 => 0xffff0000f080ff000000aa55eeee0000e0e0ff110000ff11ffff0000cc88aa440000aa44aaaa0000aa55aaaa0000aaff
  | 0, 12 => 0x55500000555000ee000000ee3b3b00003b3b0c0c00000c0c003300000033f1f10000f1f1aabb0000aabbaa000000aa55
  | 0, 13 => 0x808000008080c4c00000c4c0337700003377557700005577f3f30000f3f355440000554400ff000000ee0f0f00000a0a
  | 0, 14 => 0xaaa00000aaa0f0b00000f0b0f0f00000c0c0fff00000f3f0cccc0000cc88eecc0000ee00ffbb0000ffbbf0f00000f0c0
  | 0, 15 => 0x88ff000088fff4f40000f4f40a0a00000a0af5f50000f5f5f0f00000a0a0f2f20000f2f200000000f3f3f0f00000f3f3
  | 1, 0 => 0xffff0000f3f3f0f00000f4f4eeaa0000ee00f0f00000b0b00000000000eea0a00000a0f0f5f40000f5f4c4c40000c4c4
  | 1, 1 => 0x4444a2a00000a2a0ccee0000ccee00cc000000cc555500005550f0f00000f0a0000000005500aaee0000aaee
  | 1, 2 => 0xb0a00000b0a0c0d50000c0d5bbbb0000bbbb11ff000011ffffff00000c0c3333000033ff0b0b00000b0bcccc0000dddd
  | 1, 3 => 0xff000000ff11ffff00005555aaaa0000a0a0f0a00000f0a0ff330000ff33eecc0000aa88f0f00000f5f5f0f00000f0f5
  | 1, 4 => 0xf0f00000f5f0f3f30000f3f0aaaa0000aaa0eeaa0000eeaaffff00003300a0800000a080330000007700007700000077
  | 1, 5 => 0xf0c00000f0caaaf0000aaafb3b30000b3b3ffff0000f5f0ff880000ff88ff000000cc00e0e00000e0e0f3f30000f7f7
  | 1, 6 => 0xff0c0000ff0c0c0000000c00ff000000fe00ffff00002222fc000000fc00aaa80000aaa8f3f30000b3b3aaab0000aaab
  | 1, 7 => 0xa2a20000a2a2f0f00000e0e00f0a00000f0a000000000f0cb0b00000b0b0aa220000aa22fafa0000f2f2f3f30000f2f2
  | 1, 8 => 0xf3f00000f3f0ffff000000330f0f00000c0cf3c00000f3c0aaff0000aafff3f30000a2a2ffff0000ccccc0f30000c0f3
  | 1, 9 => 0xffff00004444111100001111f5f50000f4f4ccc00000ccc0a0a00000b3b3f5f50000c4c4aaaa0000aaa8330000003300
  | 1, 10 => 0xffff0000bbbb333300002222ffff0000b3b3ffff0000aaa0ffff0000ff11ccff000088ffc0c000008080fbfb0000fbfb
  | 1, 11 => 0xa0a00000f5f5cccc0000ddccffcc0000eecc0f0f00000f0ac0c00000c4c4a0f50000a0f5f5f00000f5f0000000003333
  | 1, 12 => 0xffff00000077f5f50000f5f00c0c00000808ffff000033330000000000aaf0e00000f0e0003300000077003300005577
  | 1, 13 => 0xf1f30000f1f3eecc0000eecc000000000c0cffff00000303ffff00000f0affff0000000fffff00005550f0f00000f1f1
  | 1, 14 => 0x333300003300ffee0000ffeec0800000c080000000000077f0c00000a080222200002222555500005544f3a20000f3a2
  | 1, 15 => 0xf0c00000f080fff30000fff3f3000000f300ffff0000f1f18888000088fffe000000fe005554000055540e0e00000e0e
  | 2, 0 => 0xaaa20000aaa23330000033300c0800000c08000000000033f0f40000f0f4ffff0000aabb00ff000011ffffff0000f4f4
  | 2, 1 => 0xa0affff0000f0f3333300007777fffc0000aaa8f0f70000f0f7ffff0000ff33ffcc00005544f3b30000f3b3
  | 2, 2 => 0xc0c00000d0d0eeee0000eeccf4f00000f4f0000000005550f0f00000f0f3c0c40000c0c4fff00000aaa000000000555f
  | 2, 3 => 0xc0f00000c0fddcc0000ddcc444400004444ffff0000f0a0bbbb0000b0b0a0b00000a0b0000000000f0a000000000055
  | 2, 4 => 0xaaaa0000aabb1111000011ffb3a00000b3a0eeee0000eeaaf3f70000f3f7ffff00000a0ac0c00000d5d5aaaa0000aaaf
  | 2, 5 => 0xf0f00000f0cff010000ff0100fe000000fefefe0000fe00000000007777f3f20000f3f2ffff00000e0e0f0f00000e0e
  | 2, 6 => 0xc0c00000f3f3cccc0000ccff0000000000ccffff000000eef1f50000f1f5000000005544aaaa00008888c0c00000c0f0
  | 2, 7 => 0xaaaa0000a2a2ffff00004400ffff000000aaffff000000ccbbbb0000b3b3a0b30000a0b3f5c40000f5c4ffff00001111
  | 2, 8 => 0xffff0000b0b0fff00000fff0a0a00000a08000000000f5f5ff000000ff55ffff0000f3f0ee880000ee88ff880000f080
  | 2, 9 => 0xa0f00000a0f55550000557700aa000000aaf0f10000f0f1000f0000555fb1b10000b1b1ffaa0000ff88ff880000aa88
  | 2, 10 => 0xf0f00000f7f70f0e00000f0effff0000aaafffff0000f0f50000000033ffd1d10000d1d10000000011110e0a00000e0a
  | 2, 11 => 0xffff0000f2f2004400000044ffff00005544aaae0000aaaeff440000ff44eeee000000eea0e00000a0e0ffaa0000cc88
  | 2, 12 => 0xf0fc0000f0fcfafa0000fafaff000000fc00000000000505000000000e0effff00000f0ce0a00000e0a0cccc00000808
  | 2, 13 => 0xff000000ccffff0000fafafcfc0000fcfcff220000ff22115500001155ffff0000fff0ffff0000eeaaffff0000fefe
  | 2, 14 => 0xff000000ff33030300000303ffff0000eeccfffc0000fffcf0f00000f0fffffa0000fffa332200003322cccc0000ccc0
  | 2, 15 => 0xfcfc0000fc00fcfc0000f8f8cccf0000cccfffff0000fffcff030000ff03fff00000ccc000fc000000fc000f0000000f
  | 3, 0 => 0x303fefe0000fefe00000000000faaaa0000bbbb333f0000333fbb330000bb33ffff0000fcf0eee00000eee0
  | 3, 1 => 0x440000004400113300001133fcf00000fcf000ff000000aabbaa0000bbaaffff0000ffeecccc0000c8c8ffff0000fffa
  | 3, 2 => 0xfffe0000fffeeeea0000eeeaff000000fa00555500004444ffff0000faf0fca80000fca8010100000101ffff0000fcfc
  | 3, 3 => 0xccc80000ccc8ffff0000f8f8bb000000bb00fcfc0000a8a8030f0000030ffefa0000fefaaeae0000aeae000300000003
  | 3, 4 => 0xffff0000ccc0fff00000faf0000500000005ff0000003300cccc00008800abab0000ababfcf80000fcf8fcfc0000fcf0
  | 3, 5 => 0xccdd0000ccdd001100000011000c0000000caaaa00002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48840a0141002402134058043e0d4010700a1e40e870361a40602c021940602c021840b8242c134048142a144088402612408814200f4058041c0d40602c020a4048200e01403014020440180802004
  | 4, 0, 1 => 0x180bc021e4180bc022d4100043c134048205c01410004262d404044202b40602c021a4060b002134088ac262a41487050134058042c2740284c4c25408890200140888c202240e804340040e8840a014
  | 4, 0, 2 => 0x4804000440607402184018802a3a401804263941c0246e0141b004260d4060240218419004260d40602c1c2641a8c8021341a004260d4048041c0d4058044e00419804260d41904c4c004088ac62134
  | 4, 0, 3 => 0x591c0a0140891802454040c802004220c80a1440884086134088ac2642408814204140184456134048702c1340602c3e264200703c134058f402134018fc7c014198f402134180bc78014060ec020e4
  | 4, 0, 4 => 0x584c4c0d4060ec02134088408a26404820381b4060c826264030840a014060241c264048207c014060cc2626419014020441901c02134060b026264080ac2648406074021a4190146e01406024021a4
  | 4, 0, 5 => 0x18080a264018440a224268c826264088407c22401814024c408840560e40112c0a014220240a144030200a26401900021a40084c0025405814024a4058044e0d40884002494048f40213401880020e4
  | 4, 0, 6 => 0x2b0140204418154200141d81402044018bc024a40484c4c0d42a00c04014088404400401808021b402840444840414c2001408948561341914402134018c0025040481c0213408840024f40893856134
  | 4, 0, 7 => 0x1014022d40e804361a40196c021f408840025a4048204c00401844024541802c0a26405804b00d401880023a41f8142a1e40e8143426408840025940602c025840602c4e2642b8442001408840561a4
  | 4, 0, 8 => 0x8840026042f8200e0141002c0213419070361340897820014048144c044100cc0213403020381b4080048a484058144e264190142a1440b82c2c134101740213401014021e40897020224040c80e014
  | 4, 0, 9 => 0x1d8200a014040c80a26408814c4224018c05e264018802626408840566140604420224018c0022840302002004058043627401808381b4
  | 5, 0, 0 => 0x60442001362800180b0083900a6b0084c90a1102804d442508970200109a8202210009a541809028041ca1102804d004506044200133a844a4010983541851008c426a11230042600508840020e3328440a01071954220507098c8a11080a026635
  | 5, 0, 1 => 0x104438100da8440a780084d422100a86c34a0308814ee26508814ec1313282c220507099422053a8384ca113a0142626508814342621285c22103984d422103900426a11388403e265089c0021300284402133783542205009b81ca11080043e6d5
  | 5, 0, 2 => 0x887036310728fc0a01098b5416050084c1aa08088144c7d528844f80107284402160f8a94a2011884c1aa113d84c4c0051c0240a0109a95422100087d422052700434a053d00426485089ac0213002814200130921422050084cf2a110e040501a5
  | 5, 0, 3 => 0x48200a010da8ec220500839406201f00426a110821402135180442001142820220542099418110096054a0808814d6265060444e2a132844200109a0d4222f1b80454a110084d040d508815020109a8140280099214101108004fea0c089f802135
  | 5, 0, 4 => 0x29ac1c26242814200135121406110280516a112e0401c26508a2802130028440a0115225422051889808a1102805102a51c044201f132a1c220109801410110e14836a113d004260050884002610028440a86008114063f0285402a3f028043c135
  | 5, 0, 5 => 0x1844021b0d2830227000839422101f0052aa110084c54945028403426242a4c22050989942e110804d24a110284c4c915040440a7a1328440a104823d418113100426a11170402a3a50880500130028440a1347099422104684d18a100a8e800485
  | 5, 0, 6 => 0x89ac1c2600284420013500142221028404ca114d840021a508814209a00a8440a9913011440110804c4ca110e0407c3a5088b80213212800220508089022012c0a81aa1102a60021350b82c0a0109a8440a97098994101102a284ca11028052c135
  | 5, 0, 7 => 0x28045419242844201313281422101f0e84ca30088bc20265088403426002820227b1f0054229f0800426a9e08814d601506044d601072844381b09a75422050099008a110293802135048442626002820221000a514221c080a026a11178dd38015
  | 5, 0, 8 => 0x40444c420028202205540054101102a9c02a0c08a982626502840ee2624294422100a8e9416110287c4ca0c088414a26508804361a2128440a7c52005410a3028404ca111b8400273508870361a5128c02205150994000c058043e8080884002a15
  | 5, 0, 9 => 0x8aac021e09a808221000801418b40804c4ca115984002b2508815620109a8440a1000ac142205098995ea080881532015018440a01572830227c098994220500ab41caac08814021350427820010028455601098b5422aa0800434a112e2a402135
  | 5, 0, 10 => 0x8aac6e1000a84420011409d40abb0989890a11081dc4c00508815742a13284420010d0354223e5484c4ca1102ae426265040440ab800a8456e0109ad9412081781402a11178dc0231506044262632282022b5080054181100a001ca0808870f61b5
  | 5, 0, 11 => 0x8aec26260028440a016004d4262a1300090a08088403663504044a40100283022135f899422be1f00426a1103840020e503044381b09a830227000861480050084d3aa110d84c54635040440a015ea8440a0109af1406111f0041ca080881c022a5
  | 5, 0, 12 => 0x880426c500280c221c0d839422051b804dea0c04804260d508814a40e1328440ac409899418510084c84a03088054a005018140213252840021b0d12141011009bc00a1102854282a50880462134a2845561000b0d4101102b0802ac105814020e5
  | 5, 0, 13 => 0x88bc202713285c2216098a9422056500426a111e014020e519014021409a8442626000b5418110800592a1110840021b50280434a2242844381e098014229b0803990a1102b1c1c265040445c10132844381b0d0a9418c60800426a1108004ee0d5
  | 5, 0, 14 => 0x88148c010728440a1011339410cf0284002a38088dd14015088407c3a672944021321035422010d28800a1102b34020e508814f8013528440a6b6604d4221e0989800a110280426cb508814025815284420010d23142205138a84ca110284c4c685
  | 5, 0, 15 => 0x40440e0118a8440a262101140640028041ca0808841a4015018440a3a6728440a5d098994229b0287826a4408814f6145220440a1468a8440a620084d40a1000ab890a11028055a1f50b830120109a8440ad000afd4221c0d83884a510884c54265
  | 5, 1, 0 => 0x304402130028c42626001215aa110284c4ca11029f81c2656a0440a101328440e100087d40009040144c8055484c4c48508aac20010228440a6b008394226b1f04c4ca101f0041c4850886c621331a8b02205098995a6110800426a055684c4c485
  | 5, 1, 1 => 0x438440a01072844422f08005416050084db0a031f804260051004402131528440aa6098994181100ab426a11028414a26508ab426260028440a150a0c55820b028043ea0500868544850184402133fa844200e1303545e100086890ad70881420d65
  | 5, 1, 2 => 0x88407a0109a8440a013781142205008685aa17088586213508804342a0028440a0109b6942205310384ca09040142a0153e0042600242830aa100084d422052900408a1102b642626508aa426260028444205008a94221c0d8c434a1c0806c1c485
  | 5, 1, 3 => 0x881420de022830161c0084d406110084d28a116e814201450404420015028cc2205098994101102805b8a0006024020e40604420181328440a010f069422010d89c54a115f00426005040440a016da844200109999402133200090a110280426655
  | 5, 1, 4 => 0x892c0a13132814203a67121422100084dc2a11171d402135088404c0002283022520989941011172f802a1154804260d5088142001702845566b0084d4222f1b80484a08088157c2650881402136fa824220507099470111b8404ca51088c426265
  | 5, 1, 5 => 0x8840025871a800160109835022050f04d18a00088400245428844f80109a8240a010983541811099bc4ca080881402af5088402a3a4a28440ae209899422073d80426a0308804501f5060458e131328440e016884d4220540804d4a0c0580426265
  | 5, 1, 6 => 0x40440a0172a844b81009899418112300426a100084cfe48508870201b59281402310d121406115a80426a0972014021350284c4c7d242844203a67001476110280426a110084d284252884402133228c82205098994220527004c2a08088f952015
  | 5, 1, 7 => 0x1844361331a84402310d001406111787c4ca1109898fa005040440ae800a820222e008a9438520d84c90ae70884002135088840a0118a83022e600839422101e80474a1102948026150881402955fa88022011884d4180b0284c4ca053584c4c485
  | 5, 1, 8 => 0x8004269424284438050f0394220529004d4a11028041cc5501ba80a0109a83016050089d4221c081cc26a1103840021a506044d60109a814f413131214226b0989800a115584034265088b8200107284420151f05140a2a0709890ae90881420015
  | 5, 1, 9 => 0x6044200130a84420ee0b04d410110380484a930280426ed54384426260028440a520d0994227a0989800a08088153826508aa4021333284420611300142205070985aa1138004260d5088a81c2600280dd8050084d4223d5480426aeb0881402135
  | 5, 1, 10 => 0x6044200178a84c4c4200121422057800426a11080f92a26506044028009a844d60109835420011407c90a11028055a13503020380500a844387c0d839422050f0384ca1102bbc0213508804267d06a84436132118d418113d00426a0308870361a5
  | 5, 1, 11 => 0x40440a8600a830226b070994181108004d4a11029382626508804540e06a84438287a84d422100084de8a1108004e6275088840af300a8455610098994221000914a0a114d84034265018440a95792830220115029422050a85084a050800564485
  | 5, 1, 12 => 0x881426267c285c22160990940a0109af490a0c08840342650884002b200283016010d84d4228a0084c1aa114d84026f7508bd8201b0d28240a010a04d422105200434a110384002135088142018132a782205358994221c0804d24a110e06c34425
  | 5, 1, 13 => 0x40440ad900a82022a90080140a1f1509890a0c28840020e5028c41c2624284036133192145e100f89890a520084c0048508814a413132844200109bed422fa0804c4ca1102805be0450881420017ca8440a100a889422990084c00a08088b802315
  | 5, 1, 14 => 0x800440a010728c838050084d41811008a832a0c08804302a50880426bd002910220708051422055884c4ca510884c4c4250084cde0024282022077f805422fe7e80426a08088153226508814d6010d28440aad070995f8110280426a1102b1c26265
  | 5, 1, 15 => 0xc040500a044022a00011422058180426a320280426265088159a0109a8440e3708005412080084c00a0c08840ee265088c41c260028e02237008a9604110284002a056c8041c485040440ab81328241005008014229b0087c54a080884003015
  | 5, 2, 0 => 0x8814d61383284420150a00142205730041ca030880426a05018447c011d280c22010d00142205081b04ca11028042705501808380500a944200107035422052300426a1108058270450e040361a242844a4010d86940a010719090a1102840ce265
  | 5, 2, 1 => 0x18c00a13132844023107035440110084c84a1102c200213508814d60183a9442201099bd4220509899daa0508255e4485088041c64002814021a21121418115d84c4ca20088402a3a50887042100da8440a6b009dd4101102b084ca110800426395
  | 5, 2, 2 => 0x88412af2002844ea0107001422010d10800a11171ec021350884d3a2600284420010d861422053f04c4cb0a0884026f7508870201336a8461205080054225c080e99ca112e004262a50602c5e0109a844420500909422010f8a81aa0c08840028b5
  | 5, 2, 3 => 0x88155a1f1328445e10009154221c0b04c54a1102b417e265438440a0109a950221000861418110086944a11860142001508814200130a8447c13150994221c0d84d5ea118580426a051f844203e00a820225c0800540611009dc00a0b088041c005
  | 5, 2, 4 => 0x881420018828440aa90081153c050809808a110284c4d0f508814022a052820227b13001470090401402a38088dc02315870440a0109a8440a1000bc5410113580400a4408814210d50604402310c282022101f099422053104c4ca0808804fa005
  | 5, 2, 5 => 0x800426a02428407c011d121420010d00090a93088042600508870a41b0728440e1000811418118980426a1102806241350604420015728440a6b070994220508004d4a11028782663508c440a10132844023100011422051b9ec4ca0c0487002135
  | 5, 2, 6 => 0x8870501315280012010983510e11028384ca112e8f8021350888420010028440216138a9422108b05826a114c80400045060455a131328440b1500839422050800628a0808a2802005048140213022830120109899422100086cd8a0c67840020e5
  | 5, 2, 7 => 0x8840262633283022010d0a9410110e04050a11028062e04508814266513284420010725140a0109abc90a11080f42626508815000e132844b8011884d406110709800a320280436135040445c0121282022054c005418115484c4ca110e0143c1a5
  | 5, 2, 8 => 0x88702c3109a84420010d1414101102805f0a0c08b98021350881402138caa78221c0806d4000c0584c4c8111f0c42626508004ee002428f9520109921410114f84002a11080043f185060240a131328141c2621121410110293802a38088404e265
  | 5, 2, 9 => 0x602c2a0109a8445e010f8b5638110284c4ca080881562015040440ac700a8440b1b09899422050098634a11170400214508871382809a83066150084d4220e1310800a0808be82001508aacd6131328440a152e8e94220109abc00a11028420e265
  | 5, 2, 10 => 0xe8700a010d2825c80509899422053d89808a117b040501f5040440a106f28cc223e0084d4229b3584d90a11029ac02045018800a0109a8445e010f07d422050800516a11028423d1d508814027d022800180b0089d0223e0084cc8a05290041c485
  | 5, 2, 11 => 0x2a7026262428440aa4009f54220500c8426a1102a557e265018440a019028448c010f9414809e0284002a110806c1c6350881426268fa82c223e0084d422751f00426a11290041c005088041c4206a844387c0d84d488111704028a0c0884074ce5
  | 5, 2, 12 => 0x604402310d28440227150014220500c9426a0c0884c4c7d50880426680028440a8a0081142210920043ea1102c8c02135080384c00242c882205098994a8110800434a11710f80213506044e0131328e02221080054221c0d84cc8a110e0a062135
  | 5, 2, 13 => 0x8870961b09a84420011584d4222e0800474a47028400204506044200193a83022010c109422100084e4ca08088144c685000c0160500a02022053f005416110e06c26a110e1d43613506024021b09a8206405008514229c0989800a0c089ac26265
  | 5, 2, 14 => 0x604514131328440aad09899422012100008b29088140213506044f413132814fc010712141811150384ca110280427285040447c011528440a621d3394225d0084c00a38088dc0242508871c41b09a85c22100b039422058980426a110284002ae5
  | 5, 2, 15 => 0x2b640213242800120800801152010980090a114e004260d508938361331a83016010b04d4a211080384ca1102bc026265800440a0109a8445e373d80542205080519ca0808814c4015089ac262606a8440b2a0084d406112e00426a111b84002505
  | 5, 3, 0 => 0x89700213212844a41b0998d422070804c4ca11080054a0052002c0a0109a844200109cb5422053d80512a0808870362a50897020151d280c223e098994232c0800426a0302804272b5088b9520109a844fc01070015a8110800400a540884002135
  | 5, 3, 1 => 0x40440a7c1328440a6b0d099418091780426a110084c5466508cb8200109a8447c1313109406400e00426a111e804262a5498440a010728440a0107245422010999000a11178f0021f50280426bf242830221000ac95820b0284c4ca1102b9802135
  | 5, 3, 2 => 0x40442001332845361f150994221c2906c34a0c0880426bd5040440a263228447805098994a2115480426a33088042600510044200107291022055f0514221c0b04c84a0c08804272f5088b82001022800640509899022fe7e84c4ca17088402c185
  | 5, 3, 3 => 0x88f802137c2844960109801406110e0a026a0c0887c5426518014021e09a830223107099410111f00462a11170400331508806601306a8442001099a540a7c0709890a0808af8020050880426bf0028c00a01098b5412110083800a1117918021f5
  | 5, 3, 4 => 0x88426c139aa8440a70098994220500c8408a0c75040021350884002160c2844f80e130014101108005c2a11029acee2652e0400213242cd022100084d4101102afc4ca11710042600508816660109a820220500b7d422050800664a110291826265
  | 5, 3, 5 => 0x4044381b18a8407c13131214220535c1c4ca01099f40048501845f40109a84438100d861406400284c4ca11028041caf5088709c1b09a82022073d8054101103805a2a320880426005088bcd6010fa8440a019b84d422100f898a0a0c08b64020e5
  | 5, 3, 6 => 0x8aae160109a90022100086942210520044ea111b84003185088167201072845ec101f0e94221c1404c84a0c0580426005044e00a1000a9ac021300121556100086890a1102a10262654f01532010228440b0809899488110285054a0c088041c645
  | 5, 3, 7 => 0x438440a131328447a011884d42205081844ca01150380048508814033b09a844f801070354181108255e4a110e06c266f5089e0021300283022010d109422050084e74a0c678400213508814f6150a28440a1000c9d422050a851a2a000481402044
  | 5, 3, 8 => 0x64f4200109a83278100084d410114e00400a1100838002d50881420012629442201099f54221c008a832a08089ac4c005088840a5200a8440a800989948e110280454a1102a28262650887020a41d28440231099994061102804cea052900434485
  | 5, 3, 9 => 0x8814273f132cf80a1000839422055400426a1102af802045029380213242aac200109921422010f03800a1c080a02648508814206a13284438100d9b142201440a800a110806c3463528844d60109a844a4010d001410110e040e6a000602426264
  | 5, 3, 10 => 0x41540a1000ad0822050084d488110285062a1108504021a57d0400213242cf4200109835678100084c1aa1102974020e508870f61b09a844c43e0084d418090a80426a1102a640213508aae800109a81402137c12141011028055aa5108804540e5
  | 5, 3, 11 => 0x88140213a228a40a011404d40003100042680c0880426dc5010440a1013284420151d0354700c0580426a11a1840028950881c02131528440a2a0c89940ac70084c90a1102804272f50884002180028213c0508099422055c00426a112700426005
  | 5, 3, 12 => 0xa38440a13132845361315321422053105474a1102b080213508840023a4a280006301780502221029ec02a01188380048508d19fa1313282410050085141811008628aa09088f80213522024100500a84402137c00141011558404ca11080ac26635
  | 5, 3, 13 => 0x40440ab1132820220537899422100085834a1102841dc145060441c26212820229b083214101102b1c4ca08088f802425088b8201313281420013612141011029484ca0c0880426af508aae901000a814200133921410114c80400a300884002505
  | 5, 3, 14 => 0x288440231072844e2100087d41208028dc02a110806c34265088153801022814fc01099214065b0280426a11029ac4c04508840026c002845520109a5142205098998aa1108004ce00508842820109a846921009899412110e06c26a03088154a265
  | 5, 3, 15 => 0x89f802130028440e011884d422100a8f474a1125814020e51901402130028f8021315121422057707826a0c048042c1350881434a21328302252008394220500d2826a110084c00ed5088407c010a2820221c0d909406110084ccca08088148c015
  | 5, 4, 0 => 0x88f8021316a8440213211994220508255aca1102d3002135040440a6b00a844262a130354223d0084c84a0208840021b508870202b09a90012050084d422050800696a0008840561340298802132428440b2509899422100a8e8cca380884002185
  | 5, 4, 1 => 0x4f04420260028440a010d2bd422620084c00a5401044200150602c0a01072814d601071214223e0087826a11080044e5050897020010728440a10570994229b1884d90a1c0d84c54485088140261152820222e3d805422460083800a0c08a7026265
  | 5, 4, 2 => 0x88153201022820220500a01422050083a9ea1102c2c02135088407c0e1328440a7800839422059504c4ca110089c540d54f040020002284402130043d41811080069ca1108005114d5088154e01022830a2100989940c110284c4ca110280426915
  | 5, 4, 3 => 0x29f02626242950221009899416110280432a1102805b6135088142a3a16a8440a100a54542205008a8d4a1102804544a5088702016072844d60107001422210284002a031f8142626508c4420010028445e10009294221c0d84c5aa110280427505
  | 5, 4, 4 => 0x8004266624291022050a1094a210098981aa0509898c84850881420011128440a150f0e942205408041ca11028685426502805000e2428208e0508005418113f0041ca110280426dc5088bc201a1328440a15548514221c0f06c26a1102d4802135
  | 5, 4, 5 => 0x8388400242844262632001418b40800426a110280426af50284d7e26242844028007001422010d86944a113e04c4c005048200a010228f80231099214222e5f00426a0c08a98021350881c20150a2821460508005422056c804cea1102af826265
  | 5, 4, 6 => 0x8814021372a82c221313001422750989800a1c0d8c4264850884d7e260028440a4e00839480050087826a1102804626150884002a506a844381014039418110800640a1102ce40213520014021316a80c0a0109d4d42231098981aa0c0480426005
  | 5, 4, 7 => 0x884002c35028443c1300231422056200426b1c088042600508815d00109a84438a90d84d42201099901aacf0284002045088b8021315280c22ab09899422015d84c00a2008840023a5089f0021306ad5022050084d418110084d7ea111b84002285
  | 5, 4, 8 => 0x884002278c2944220107109418113e0384ca03088547c3a5088140213ab2d5422050800542205008c4d4a11179ac3e2651c0446e7b00a84438520b04d55811028041ca080881576265088705e1e09a8440ac700839422101f00408a09028042c135
  | 5, 4, 9 => 0x881c0213212a70021300121422100d984c6a08088a84c0052a00c7e0109a9ac262600121423480284002a0308a6c26c8508804361a152844203e00cc5440115480426a3808840021a508840267f1328440a310d0994227b0080008a440884028005
  | 5, 4, 10 => 0x8d6020010fa81402ad099214229b09b2084a380602402135040440a0190a8440b3b09899422071084002a11080384c00591044021300284438100d811422051b8a84ca1102d5c0213508814201586a85c22700b04d4222f1b8404ca1108004e61f5
  | 5, 4, 11 => 0x88142001ae28440aca00839422054300426a03088043e50508d6c20010ca844215a0084d4226b1f00426a11029ad2af25042780a9900a84438521404d4180b0084c1aa110804c4c94508804275900296c22100087d41011009a000a11028041ced5
  | 5, 4, 12 => 0x88154c0109a844b8620084d4224b0280434a110e1c036135088055a13002aac2013131214222e008c426a11080043f5e508840501f132830a201098a9418112900434a09040700a015ae8440a1000ab5422050084d4a2113584c4ca1102805b6045
  | 5, 4, 13 => 0x6045300109a80c40100084d42e0c0580426a1102806c013508814c4010728440eff0084d422054c84c4ca100a8f87448508870d61b09a8202205568996be110284c4ca110284164265048200a01132844381b099f542210920044ea080881403285
  | 5, 4, 14 => 0x881420019028202231130014a201098a81aa9b0804d90485060449c0109a8158e131312147c010990890a110086c621a5040440aa91328440ab8098994224e0989800a030881402615a10440a1313284420160998d40a520989890a11029ac2a3a5
  | 5, 4, 15 => 0x881454260228440ac209899422050084ec6a09040142626508aa820010c2844a4131300142213131081aa080881c202650604402137c2d8822050084d4221c0806cc2a1102d84262656082c0213002844381b1503942205098997aa05099bc4c485
  | 5, 5, 0 => 0x8815b20e132844203e00c7540611028684ca1108004300d504044026400280c40150084d4223c0084c00a1c0d84c84485029180213242800640109801022050098484a11099bc4c005018442a3a00284438100b0694061102804d4a08089f002005
  | 5, 5, 1 => 0x88407a01072840021f281214f8010700090a110e040366a5
  | 6, 0, 0 => 0x8870021b1884d822050833026266088149c010998d82205b31ac26266040444205080058101102a6402046018440b650084d82e0c089c002136088705e01098a9800050084cfa485088140228098a9870110284002276088142001099998700c08804262a601844021307001806110280427646
  | 6, 0, 1 => 0xb48202205080058220518a542626608814200107321888110284002146088142001071a9ad003088140213608a6c20130f899810110e014022a604044382f0800581011028400228608d9c2001098018000c0581402135088147c011884d8101108004008c600014d60109921400112e04002135
  | 6, 0, 2 => 0x4438100b04d400113580426005608440a780084d81011029ac200164f0440a100086d80005008a81c485088700a100083980a6b0084c4c48608bf80a6b098998181108004360e608814a4010998d80003088bc021f500044203e0989940011029e00213508814020e21001800110084cfa005
  | 6, 0, 3 => 0x88bc0a13150998220508004276b602acc2001099218000808814d6265b503022100989982205080041c266018443805098998221c17a70021360881538011404d81011028dc02426018440a13133218700808814f6016088715610008698101102804542660604420130f899822050085862136
  | 6, 0, 4 => 0x220440a100a04dadc030880426006088700a5200869ada100084c004860881420154a8998229b080042663608814363109899818114d84026266000440a01070b54220535804261f6088402a3e0084d81811008582642600044022a07001406110284c4cf2608db00a10098998226b0084c4c006
  | 6, 0, 5 => 0x88142626641098061102bb802136200440a0109909822f617840021f60404420010a0018181108006e01360884026260053582210098980063608815321000811823460284002ae6000440a010f0394880808840020060604420a40084d81011178142026608814f60109811822100084c016f6
  | 6, 0, 6 => 0x8bd80a1009899822053584c4c006088046213002318181102804267d6608440a131310980611028401c26602840020e001218221c0284c4c42608814f8010d84d822051b840021460000426420012150e11029ac2626608a6c0a6b0084d810110284c5426606044200109d35818110800426636
  | 6, 0, 7 => 0x6084556100084d8221c5584002136088bc0a9c098998001102938021359e844200109801a78110800426006040440a104800581811029ac0213608814021b099918221c178046213608004260e0012182205008a0621360004438101404d4234302840021361c03022011884d8221c0805436136
  | 6, 0, 8 => 0x1004420150084d822ab0800426266060445e10008398a211b684002136000440a0109be1418110e040021a6040440a01099a1810110e0140231606044201313035ad403088042600600030221000869582110284002186018468c05008398221c0284002186220440a10008e98221c0293802136
  | 6, 0, 9 => 0x2840262664121822100a8f8023a60014422010990940008088153201506046e6100084d81011028046226600014021f151214220508004331d6000140231071214221000a2026006000bc20010f92140611b90140213608814200109dc581611028043613608814ea010d84d8181102804540e6
  | 6, 0, 10 => 0x440231070016140c0884026266018440a3e0084d806110e00436136088bc0a310989982205080052a0e628844200109839818110800426f760e0142013131218220529004262660881402131d0b58881102aa40213608970200109b3981811ba04002136088142001071418221c02804266f6
  | 6, 0, 11 => 0xba8440a100084d8101108004740060b8440a700084d822050084cde2666b8202205080058061102854023a608814021e098e98701102804262a6040440a01210119c811029ac0213608aac0a100989980a1009899e4486000302210009dd4229b0800426c860b830221009899822056380426266
  | 6, 0, 12 => 0x40440a010d8a9822050800434636060440213210018221c0804c4c0060881420130c8998237308004260d600044201313001422070800428136088146e10008e98061102a54262660881c0a100084d82205080041cce6b70440a10098998001102840026750887136100084d810110284003766
  | 6, 0, 13 => 0x8870021b09909818110800426f26088400213005e582205080041d786088bc0a010999190ee408814021360884026267900182205080545013608840021346535822151f2a40213608ddc0a100084d81011028c42626602841dc0109921982110804c4c006088700a10009b182205080547c3a6
  | 6, 0, 14 => 0x8de80a100084da8c05080041c486018440a1b09899822054a84c4c426000440a7e0084d422050a84c542661c0440a9c0084d822100a804260061f8440a100a8058181108004271d60000c60050084d422050800428046018440b6d00839822051f00426426220440a1000811800110280426ed5
  | 6, 0, 15 => 0xb9014200109921800111f004262a508814d6fd0084d8181102804620e6040440a100a8998229b0284026266088140216099098221c08004260d6040440a1000b3182346029ac26266040440a0109991816111781402136b50440a1009899800110084d3a005220440a1000cc58221c029ec02136
  | 6, 1, 0 => 0x27822050809942205080042663608dd00a1000869822053e0041c0060003022100709940008088407c015000440a620084d406110084c008c6088400213130358220508006e01361c02022370800582346080041c00608814fc0109c75822053d8042626608872cc100d84dad4030881402a56
  | 6, 1, 1 => 0x8dec0a100084d870110280462136088146e100081180a101f00426486088155410098998009e02840020450e040021b0992182205080052a1f608dc820010980180008089ec0200572014200109b61822050d84c4c426040442001000118220508004268f601844382f0084d806110280450136
  | 6, 1, 2 => 0x20221c0806d422050804c4c0d6088142a5d0084d812110e014021360604420150083980a104a84c4c486040445e05008a9af80c088400213608d0c0a100081180011029ac020e5018440a6b0084d80011888142001508aac20010d84d80011028dcf601500044381b098a940a100a80474486
  | 6, 1, 3 => 0x88402a011d00182205358041c26608dd00a10009dd8220508004740462a04556100084d8101102df820016088705e010990982205008a02642608870200109a319821102840021a61c0302201099098221c02840021a608814217d0084d8220508004270d608804264200231810110280436316
  | 6, 1, 4 => 0x8816da6b0989980a155480426486018445e050989980011029f02626508816e6100084d822050800434266088412a1313001adc0308814020e60881420013084d80b6d080041c48606044200109941822f602804262a64380c22050084d812110280426266678440a10008398101108004014d6
  | 6, 1, 5 => 0x8814200109bdd818110084c540d6028403613131218220559840020e6000440a131319142205680400213608840021609801810117b0142001600044203d0084d40611028041c196088142a31098998001102805000e50000c22010700141811080052a13608814021b099bd810110e01402426
  | 6, 1, 6 => 0x447c011884d4221c028400277608db4200107001822100084c4e0d60881421800084d81011028044c4260b8440a1009899a1411028402626606044200109b398000c048140213500014020e211214101117815380160881420a4008e981811bf84002136000e022100089d400110800426665
  | 6, 1, 7 => 0x8bd80a9c0084d820010980118486088bc0a1313109822050804c4c8c60002c22050989940011029d426265040440a10009cd822053584c1c266000440a135f8994220508004266a608814200109929818110804c74266088555201098019821102840027760881420151d001800000602c02134
  | 6, 1, 8 => 0x198440a150084d8220535804263a6088705e101404d838050084c544860e0bc20010992180a10008a026486b500c220500839822050804c342660881420013b89998211029d42626600044020e21001422050800704136088142a0109991818110800427786c080c22050084d822050804c4d066
  | 6, 1, 9 => 0x1102205080514220508004278360404556050800582210008a02600608814f6010d84d8220500aec26266058440a150084d80a01098a84c486040445e05008c5810110284c4c426029ac200109921822057e840262662a03022100084d800110e06c621350b8302201098a98101102d9820266
  | 6, 1, 10 => 0x6044200109e15810110284002196088700a010f04d8221c028402813608814200109b59800053584c4c48508814f0100084d822100086c260d606144200109835822053100426ce66084402131500181811080042c0e6088142001c204d8221c02804262d6000440a7b008114221c0084c54006
  | 6, 1, 11 => 0x440a1007099401220881402135018468c05009dd85e050804c4c486220440a100989982205080384cc86200440a1000839806110280427766088140213130b582201098a84c0060184402131d001822f60280462136089ac200109801810110e04002006088170c1009899800080881454265
  | 6, 1, 12 => 0x30226b0084d4225c080540213608814200109e1d81811008c4260d600044d6131300158211028401c2660404420011300181011029ac20266060440a01071098221c028401c26608814021e098998000c08804267d502840020e0c921822050805026266220445c100084d800100083800485
  | 6, 1, 13 => 0x8814d6130f899810114d81420016088402a3e0989981211028043613608814262a13001af811028400213606044200109c618222f0804c4c00608814200e8e8998000808814026850b84420010d84d8101102854022a6c40202205080058229b02804262a6000453801098014220508004088f6
  | 6, 1, 14 => 0xb83022011884d8220555004262a660b900a100084d806110285426266018440a016604d80011028055a13508840021b0986983805008c426486040440a10130018700808815140161c0440a01099098000c08804540e5c503022100084d8181135804262661f844200109801810110284003896
  | 6, 1, 15 => 0x88140213150358221c008c4260060881402955d84d8220500ab4262660000c223e0084d4222f08004260d6088700aa90084d80a011884c4c4860881420014a84d822051b84026266040440a010d9098005108840020e5088149c100084d8229b029ac2626608814200109941810110804c4c006
  | 6, 2, 0 => 0x88142a13131098101102840038c608814218b098998236d080f8021360002022051889941011029ec0214608815520109899810110280428d16000440e100084d4220508004ef7862202022053d805822050800426ce66084402310980182205bf84002136060440a6b09899800115584026265
  | 6, 2, 1 => 0x881420013098d800110294826265a301420013b92182205080055c136088142013135c593c110284002006518440a100989981811080041c006720440a01098a980a100084eec486040440a990800580011080547c3a51c020221c0800582001098e80048608804621313001800c10581402135
  | 6, 2, 2 => 0x8adc0a0109991818110849002136000440a133789942e1117840021360000c22050a8e94221c02840020460002022053e00542205080f8020e60887020010d83982205c68402626600045361009b214001102b1c26265000447c010990940a010d84c544860000c221c0d84d4221c0294826266
  | 6, 2, 3 => 0x881420950709982205080041d8f608814d60109991818110804c4cf762a0440a100084d8221cb684036136088142a0109be181211178140213600020220500991422100084eec00601844021300535822f6080f802136040440a15008c58229b02804621360b8440a01098a98220508004278e6
  | 6, 2, 4 => 0x881420010b039806117b01402136000302201188394109e0284002046088140213152319ae08088142026608814021b098b5b20030880426006720440a6b098998229b0804c4cc8608be820150084d82205080044c0461c044200109801800053e0041c485088146213130018234608004ee006
  | 6, 2, 5 => 0x8814d60109afd818110804c4cc860284002cc0992187008088142026608814200109e458a21108004263a608814021e0d84d82205681ac0213604046220508005800110e06c26425000440a460084d41011028dcf6016220440abe0084d82205080384cce60003022010f8a94221c4d84026266
  | 6, 2, 6 => 0x881420011d339822f6028402a3a60004420010f94142205c90400213606044381009899800113e0041c00508870201b09839822f60e0403613608814f8010980180a100a84c4c486040445e05009098220555004621360887020a40084d82205b384002136040440a1000a31822050800427856
  | 6, 2, 7 => 0x884002cc098019d8110284002136608440a01099f5822053580426c86088140231098358221c02804267d6000407c01099215d4110284002136040468c0508099822050806c1c266060442013133c98000320014021350881402133200190ee40881426266088700a700084d810116e81420016
  | 6, 2, 8 => 0x58440a0109801800110804c4c0d5088140213131f5822053a8042600608814200109c61822053580426f260604420ee0084d8061102d982626606044200109b8d98211029ac02136000440a7b098994221c029ac02136088402a1313001822050804c4c046000440a6b0084d422f60280426426
  | 6, 2, 9 => 0x184556050084d8221c17840020e608815520109b398220508004500e608814d6fd09899b1411028400213608814d601098998700c08840020e6178140213151218881102804262a608814201398899818110084c840d608840020e00231822053104002136720440a011884db26030881402136
  | 6, 2, 10 => 0x604421360084d80005080547448508814200109dbd8221c29004361368e0445e050084d9821102804540e60881420a40989980a010d8c426486088700a10009858001c0806c264850021c22050084d4221c02804540e6088140214098a999e110284002136000440a10009854101102e1820016
  | 6, 2, 11 => 0x8814f401098998222f02804262d6088bc02131500182205008a81c266088402a010983581811029f0020e608840021306b8d806110e00426006080042600a69218220535840020e6088142013135358061102804261960881420131318d81811a3040020e6000440a014004d42e110280462136
  | 6, 2, 12 => 0x440a6b070994001102840026a50184402131300182e0c0880426426018440a6b098999ec050800426486088bc0a010f04d82205008c4268c606046e4100084db20110284026266088547c01098a9838050084c844860000018090084d02205082543e266438440a0109899822055480436136
  | 6, 2, 13 => 0x2804262621121822109b004260d6000440a100d0994221000858261f66a0468c050800581011080547c016178153801099218220531054021360b83022100b04d822f60284050136000242205098994101102804540069e0440a100084d8221c02840026a6040445e1000801800110805474005
  | 6, 2, 14 => 0x8bd8200109801806114d81402136088146e01098a9982110084c840060604420012c04d80611080041c00606044201313899822052300426506088700213210018222f028401c266040440a7b00811888080881420146088700a100d099810110084c54006040440b6d08099b10030881402136
  | 6, 2, 15 => 0x440a011506541811082542626608804262621001806110284c4c006048440a150084d8220508490021360881420014404d8222f4e004260060881420010d811822ab0800450136000202205131094181108054023a64380c220509899822ab0800426a0608814200109d91806110280712136
  | 6, 3, 0 => 0x220440a011884d8101102e5420016000440a103b899422050084cc8b6606044200109c11804110e01420016b40440a100084d82205080041d946088142013133dd8000808aac2001502d9820131312181011a1814200160000822050800541011028401c26608815a01009899823740284026266
  | 6, 3, 1 => 0x608440a010f8a9818110aaa402136608440a011883981811028402a3a6608445e100087d810110285402426088700a011883981811b6840020e60881402141884d95605080042648608a6c0a010990982205358052a136088705e520084d8700c08840021f60884002580983585e05008c426486
  | 6, 3, 2 => 0x440abb09899460110284026266088bc20010f899838100084c00486088402a010999980005098a84c485040443805290058221c02840262660881402131536180a100084c3248606044201b0989982205086082626608814262621001822100a8f4021360881421960084d823660804c4c006
  | 6, 3, 3 => 0xb5030221000a9582205080042779608814021b099f5822151f004621360000c220500a95422ab080042600608814d6131d0999821117040021360884002160983582210468042600608814021f150998222f008c426006040440b8d080058000c088041c42508814023107099822100086c26636
  | 6, 3, 4 => 0x40440231098018700808814022a6000440a13130b540011098a84c00508814201500851982110280426c56040440a01188018220535804361360004438050f04d422050804e3a2660800426260012198211a484002136029ac201313121800110280426c5508815540109909adc110800426006
  | 6, 3, 5 => 0x88146e011884d822050804d74266088142013133598221c02804269d6000440a1e098994221c08004361a608814021321035823970284002136060443801098a98236608004260d60004420010d869410110381420016b7020220508099818110800450136088142001075d980a150084c54486
  | 6, 3, 6 => 0x60440213150998222f1e0140213606044d6100084d8221c0280434a260b84420010b04d822050084cde006089ac201313001822050086c540e6c800c220500839936050800426486088bc0a1000811810110384002136060442001070298701102840020e600020221013001410110384002146
  | 6, 3, 7 => 0x881420150a04d800110084c540d5040440a100f89982205080052af26b50442001098018061102804268c60b84438100d84d9c8110280426426088142a01098b5822050084d3a2660885402131500182205080042798602840262600121822050084c540460887020010994182205084d802136
  | 6, 3, 8 => 0x440a1000ab942e11028402c136088142001660398220552004262a608870201b0986982e1102804264260404438053d8058222f0291802136018468c05098998229b0284c5426628844200109899810110805402006028043613211218229b080042600600030226b09899422050a8043c136
  | 6, 3, 9 => 0x40440a1052005822050084c848c60001462131312141011029ec0226608814023109b61822050084c5463608e18203e0084d8222f080043e5060027822100080141811080041c196088bc20010998d818110845802136060440a131509982205080541c26604045360508099818111784026266
  | 6, 3, 10 => 0x40440a1000a3d82205cd040021360000c7e050084d4061102e1802136088bc0a6b0084d81011028400263608814201313141982e4028402626600044203e0083940611080f80213622044203e0084d8001102ab4262650881403990999180c110e014021360881420012c04d822050804c4e266
  | 6, 3, 11 => 0x28540231099218221c17840021a6060440a01138a9822100084c018c6088152abb098998220508004279b61c0202205008c5822050800408896060445e100089d800111884c4c00500014f80109921422f602b88021360015022100084d422050825426266000440aa909899422053d80426006
  | 6, 3, 12 => 0x40440a1000c35822056384026266040440a7b09899822050086c620e608814200109d45800110e040360e50184438100d84d81011029ac0213600144200109835418110e0046213608814201313339800050084cc8485088700a010d0a9822050800427046b5030221000839806110e014020e6
  | 6, 3, 13 => 0x220440a0109909800110084cc8005018442a3e0084d822050804c4d7860885402310980182205008c42604606044023109899822050867426266018445e010980180611028041d1d6720440a1315099800113e00426005018440a01070999c8110800426006220440a100a8e982205ce04002136
  | 6, 3, 14 => 0xb50440a1000a9581011ba0142001608bd80a10008398229b028c426266608440a010710982e110800426006088700a010710982205080073e1360881402140990980a100084c344860004402310983540011028404c045018440b6d09899b3c0308814021361781402132112180a100084d18486
  | 6, 3, 15 => 0x88bc021321001822050800426a0608814203e008e982205008384c4260002c220109801400113a8042600508bf80a100084d8237459840021360881548011884d82221028400213606044200109dd9822053584c4c64608815320109811812110280426006088148c100084da8c050804c4c486
  | 6, 4, 0 => 0x8d180a100099d818110086c262a6088547c0109909822050805402046018440a130709982205008c426636060442001070358221c17840021360884002130d001800110284074ce50881420011404d982113a804260060881420014ab3981811028c4262660881402131532181811a304002776
  | 6, 4, 1 => 0x60440a7c0084d80b860800426486040440a01210018061102e540213604046cc1000801822053584d7e26608840021b0989dad2110284002136040440a1000b21823460804c4c00608814200107029818110284002a5608815a06b0989980640028400213608814021b09a758000308aac02135
  | 6, 4, 2 => 0x18440b8d0084d8101102840031d6000440a6b098994221c0806c263a6088700a011886983805080041c4861c044200109835822053584c4cc86088147ca90084d818110280426646088146e0109909822100084c00666000440a13131f547011029ec0213600030227c00839410110084c84006
  | 6, 4, 3 => 0x440a37008a94234608004260d6088700a9c0084d822053584c4cf260004438520d84d422fab684002136438440a100084d81811080542626608e18200109801800080880454005040440a7b0086d98211029ac262660b830221000839818110800598136088700a6b09899822055258402136
  | 6, 4, 4 => 0x80547c01099218221c080041c0060884002140980180011028a81c2650404438050805180a01098a80048600044200107001410110284002d661784002130012180a100083a3a4862204420010980181811d004002136088bc0a100989980a10008384c486088142001575e19c811028c426266
  | 6, 4, 5 => 0x8bd80a520084d81011028b82001622020222e0800582e3808840021360000c2213130014220508004272b60881554750084d888080881420266b700c22050989982205358540213608d6c0a1000839822054e0042626602db42013131218008708814262656084420010700180011029e826265
  | 6, 4, 6 => 0x8db4201313001b0211028400213608814023109b218181117804262a60001426262112141011170400213608814021321361822050084c002d608814200109e5182205082400213608815661009899823740284002b2608840020e8e80182210008384c00608814d61007099810110284028266
  | 6, 4, 7 => 0x44262621001422050084c545062004438100084d822710284002136018442a01098018229b02840020e60003022100a8e9400ab08004264850004420011407d406110284c3e26602840260e1312182346888142001606044021b1884d822050087826006b50440a10008398061102804360e6
  | 6, 4, 8 => 0x8816cc1000811822050086c1c4260604438100b04d818117b04002136040440a100094182210098384c00601845360509899818110e00426426088140295098a98001102a64021350b83022100086180a150084c84486088700a1000ac982205080384c006b500c220509899870080881402426
  | 6, 4, 9 => 0x8814021321011818110084c4c426000202201188014061102806e01360881554100083980b8d0800426486060445e9c0084d81011028400295608db4200109835822050084c54ce60b8440a750084d81011028dc20266018440aa40084d838052900426486040445e053d80582205d084002136
  | 6, 4, 10 => 0x440a31070994181108004260a600044201b0998d4181108004e6136088142001d104d80011178403e2650280462130012180011290042600500044021321035400080881c20015040440a1000b39818110805826266018440a010998d822150084c840066b8440a100084d800110280426bd5
  | 6, 4, 11 => 0x8840020e00141822100084c1c0d6200440a1009899800110084cde005000440a011501141011028407426608816cc10520058221c0806c2663608814201500c758229b0284c4c426000440a1f150994220535a542626608870a40109801822054e0042650608814200107035800090401402135
  | 6, 4, 12 => 0x88700a7c008398061117814020e60881402132118d806110e014021a6720440a1000839822050800598776000440a100a8514001102b64020e5060440a13131098000308814021a506046cc100989982205548042600600040262600121422100084c00d86040440a1000de1822055200426426
  | 6, 4, 13 => 0x805402130012180017088402c13508814f801070998220508054262661c02022100080182e1102840020e608816cc6b0084d81811028400218602840261f13121822053586c262660004438100d86940a100086c1c4860604556100084d80011028041c645608440a7c00839818111780462136
  | 6, 4, 14 => 0x881402314a84d8000b08814020e5088700a010d10980011028412af2506044200109a4988811029d4021360881740100084d8229b08004261f62202022055f005800110284d3a265088b820150084d82205008c4265060003022131509940611ba014021360604420010986182205083b826266
  | 6, 4, 15 => 0x8814023109b39822100084c000460014422100989958211080f80213606044d6100989992611028042664608bf80a6b0084d823740e04036136608440a7500839822f602840021a64d8142013131218220508004000460000c2205009dd42205080041c8c6040468c1000801870111b84002136
  | 6, 5, 0 => 0x88142001d184d8000c088044e2a5028400213a6921822101f004262660284002133192182205082544cf26060442a01098a9b100c088400213606044200109cd58000808814027d501846cc0109801806110280426c8608d180a10070999c8110284c4c42600044f6010980140a105200426486
  | 6, 5, 1 => 0x440a01188114225c028400213608814201500a558a2110805402136040440a1000c618003808840021f508817481009899818114d8400213608dc80a10098998221c080042c1360002022053d899422050824002046088400213988018229b0804c4c006040440a10130118000808814d6015
  | 6, 5, 2 => 0x1420010d121400930881402135088140213641098101102804282a6608440a100a8e9b140808814200160884002130018d81011029ac02266220202205008a98221c028402a3a60884002130f835818110804c4c0061c030228a0084d82205bf04002136018440a0109c75982110e04036136
  | 6, 5, 3 => 0x881420010a0398002008840021350881420151d099b20110800426006040440a7b0a80585e05080041c486b50442001098358881102840020e608814203e09899818110086c2642608870201b09899838050800434486438440a6b0084d822050084cfa0060b8440a1000861822100084c1b356
  | 6, 5, 4 => 0x44200109a8140011080f8023a5000c0222f0800541011b6840020060000c2205070994001108004340050b8440a520084d800090880426005088704205080058101102acc20016000444205080054221c028402c13608bd80a100084d822053580426006000440a99008114222f029ac26266
  | 6, 5, 5 => 0x2c22050087d4000c0884002a55088142001098298220508004e6136088402a3e0083981011029ac262660887020011404d80611028042787608814022a070018220508478020e6088bc2001070018003008814022a508814201609899ae8050800426486000302231098994221c0800434006
  | 6, 5, 6 => 0x18440a150083982374080042600608814021e09839800110280426af500030227c0084d41011028dc022a608814200109e95af8030881402136040445e3708005822050aaa426266000202201210015c8110804c4c0061c0440a1000811822050084c1c2d608816da10070998000508004ee485
  | 6, 5, 7 => 0x8d600a100084d822051b840020e6060440216098a9822053e004360e6000447ca90084d4000c088042664508d180a100081180011028384c42502804264200121818110a80462136b30400213001218221c0280426af60284002136412181011080041c006040440a1000d91822053a80426d86
  | 6, 5, 8 => 0x88402626002318801102804262a6088bc201313321822fe0284026266088407c0109b39ad0080881420016018440a0109941822100085826276088bc20011407d80a100084de4486088700a101404da140c08840021362d8440a100084d968110284026266040440a1000a258001108004ee005
  | 6, 5, 9 => 0x40440a010a0c580001098a800485060445e01099098220508004275e6088705e10098998181108004268c608814202809899823867d040021361c03022100989982e115504002136060440a100086988e1102840020e608814262a13321888080881402316018440a014a84d80a100084e3a486
  | 6, 5, 10 => 0xd38440a100084d8221c02948020e6060468c1009899ad411028400277608814d60109dd981011028404cc8608840021379001806110280426ce608814200109a4981011d30142001608d6c0a100084d982110284c54266060442001098698221c080041c196088700a131509982205008a1ea136
  | 6, 5, 11 => 0x40440a990084d82205080042735606044203d0084d800110084c002d5040440a10133c98222f0280426bd6088140213211418a211b304002136018440a131d09982205c6840020e60884002138e80180008088b820015088400213130018220508004281f60404438050809982e1108004260d6
  | 6, 5, 12 => 0x88140231070018001100878260059c0440a100084d82346029ac021361c03022100089d822050804f50266b70202210008018001102804266850881402950990980005080384c485088142001073618061102804277860881420151d339b1011028400213608814f00109b6198c110284002136
  | 6, 5, 13 => 0x40440a1013359806110804c4c0060881420150d8e982205b6840020461c0440a8a0084d8005108804262a50881402130f8b581811c304002136040440a107700590e110284026266000440a9c09899422050084d9c426088142001c484d8229b0284002136060440a10009dd822f602aa402136
  | 6, 5, 14 => 0x2840021328121806110280427856018468c010980182e1102840021a6000440a01210114101102804540460604402161884d93c110e0142001608814d61509899818110e040020e608814021e0987d80a100a8041c4861f8440a1009899822050803832266040440a37008c580011080384c005
  | 6, 5, 15 => 0x881402134e8018220500851a2136000440a7e0083940a1000a542648604046e40508005800d4088142001508814621313321818110084c5400600000120802805080110280462136088402a010700188811029ec021364f0440a100089981011028402a1460604420010747581811080041c266
  | 6, 6, 0 => 0x88147c01098a980a100084d9c486088142001099b58221c0086c262a608a6c0a1007099822054c84002136608440a3109899870110e0400213600044200107035422100084c4e006088700a310989981811b68402626608814200109ea58220508004278c600004621300121422053d80428136
  | 6, 6, 1 => 0x88700a7c0084d82205b69ac02136060440a1007099822054a84c54266040440a101f005810110e040021b602840263a131218221000a542600600030221313109422053f0041d1d6000455201098014220508004275360881420a400839822100a80426946089c40a1009899822100084c00506
  | 6, 6, 2 => 0x4044f601098018701117840021f600030221000861614110284002136608440a010999181011028412a266088700a010999181011029ec02006088140216098a9822100084d9c006060442013070998aa11028400213604044203e0084d80a100084ef0486608440a7c0084d82205080041c636
  | 6, 6, 3 => 0x8814d60109839822050084c4c64600024220500839423110284002136000e0223708005400510880462135088146e7b0084d818110a80426426018440ab30084d82374028419813608840263a13001822050800427aa66b8440a10098998101108004018c608814f80109899b201102840020e6
  | 6, 6, 4 => 0x40440a1554805818110e148021360404438100d84d800110800400045040440b9c0800580611b6804260060584438050084d822050800427066088143613150998221c029d402136c800c2205098998101102840035160881421ab0084d870110284026266b70440a10008118234602840ee266
  | 6, 6, 5 => 0x18440a0107001810110280428426088700a106604d80011029f01c265720440a100709981611028042626608814ea01098998880808814024260881402135f899a8c100084c00486040440a100d8998221c02b88021360887096050084d810110280462046060471a100084d8700808840021f6
  | 6, 6, 6 => 0x237402840020e608804262a0023181811008c4260060884002131d03582205080f4021360881420010f8118a83f0884002136
  | 7, 0, 0 => 0x440a100083a3ac00088142001070998061102840021313380000030881426265003042205080041cc00088700a1000839888c108814200109b800220508004281360184438050800426e00000440a10008394002f0284002132430008811028400213608816cc100084c00e00088170c100084d80000040440a011528468c050805402137
  | 7, 0, 1 => 0x60445e050800426e00088142a010990980000040440a0118a80000115584002135000440a10098384cc1102db420150084dc0000088142626212800101108004260060000c22050a80426d6e040440a100084dc00080881420010030002205b68402626608dca8c050800426e00088402a3e0084d8001102804262a003000222f0800426006
  | 7, 0, 2 => 0x440a100086c1cc030881420010d84dc000c08870200109b0000a100a80426486000e010110284002c00000442013130014001102804621300330422050800426d87000000a100989890a0008814200109b618220508004263a1338002205c6840021360004438052900426c117b01420150084dd82110284002131d3844380508004263a7
  | 7, 0, 3 => 0x12110280426b90608440a100084dc019008814200109b04438050800426637000440a100084cc6c00060440a10098998001102841480109b304220508004273170004536050804c4cc00000442001098354000308816cc0109b00022100a80426006000440a100084c08c00060442001098998001102840261f1330001011a301420016
  | 7, 0, 4 => 0x8dd038050800426e0002d9820010992180008088142001073000237402840021362202022050800426e00018440a010980180000040440a01212801c81102840262660003022100084c4ec00088bc0a10008398061117814200109b8440a100086c263a70004438050800434c00040440b6d08005800000881420010d283022050805402137
  | 7, 0, 5 => 0x608440a100084c4ce110e014200109899c00110284002138eb000220508004262660881420010989990e1102840021307001d82110e014200109b80060110284002136000000a01098a890a00088700a100084d8000c08840021b09b00022050084c8400600046cc100084c00c00000440a10009dd42205b6840021300382022050800428137
  | 7, 0, 6 => 0x88170c100a80426e1102db4200109dd9c00080881420010fb0302205b304002137000002205080384ca00018440a100989980005080042600243000000808840020050000022050087826a11a301420016604dc016e040440a1000b0440a100084c4cf27060440a100085826e00000440a01098b54000008804262a00282022051b84002137
  | 7, 0, 7 => 0x440a100084ef0c000881420131d0998000808814f60109b0440a1000a5426267040440a100084c08e0008814200109b39800000880462130028002205080052a136000440a100084ca0c00000140231099214000c088140213153000220508054020e6018440a100a80426e00060445e100084d88811028402a0109b8000611a301402136
  | 7, 0, 8 => 0x88705e050800426e38060440a100084dc001117814200109b5a8234602840021370003022100a80426c00000440a6b0084d400000881402133ea800000c0884026265000468c100084c00c00018440a01098398000c08814023109b0440a100086c26267005180a100084c90cc10881420010d84dc0000088142001022800061102db402136
  | 7, 0, 9 => 0x40440a100084c4ce00018440a010987d8000508004260e243000236d0800426006000000a010990890a08088700a100084dc00080881420010a30445e0508004262670000006110084c00a0c08d180a100084dc0044040440a1000b002dc03088140213600016da100084c90c00000440a01150395821117814200109b80022053580426266
  | 7, 0, 10 => 0x22050804c4ca00088142013133218222f028400213283800801102840021360002022050800474c00000440a010f8a94181102db4200109b800001102804620e500000222f080043ea000604420010b04d80008088146e1000b00022100084c1c006000440a100083800c0308814200109801c016a018440a0109b00000110084c84005
  | 7, 0, 11 => 0x881420150084c4ce00000440a0109a7558211028402a0109b800000c08804262a5088700a100a80426e000881420ee0084d80011028402a0109b0440a100084c740070001420010987c90c0c08814200109839c0011028402626793001821102840262660003022050084c84c00088700a10098998000c08d98200109b00000100084c00485
  | 7, 0, 12 => 0x440b6d080041cc1102e1ada100084dc001102840021609b000000c0880462135b503022050800426e000000c22050083940011028412a13133000220508054023a60004438100086c26c000604420010980180011b9014200109b000000808814f60150002022050800408c080881420010d84dc0011a3014200107300000510884002135
  | 7, 0, 13 => 0x30422050084c54c00088700a01098a9800110e0bc200109b00022050800450136000e018110800426c0c08814200109835c220508054021b09b80022100084c008c608816cc100084c4cec108816cc100084dc22050805402136738000011028041c425088700b660800426e0008814201b098998101117814200109b80022050aaa402136
  | 7, 0, 14 => 0xfc22050800426cc108814200109801c001102840020e0cb0000011080041c0050000c22100084c00c00088bc0a10098998220535840021313385c181102840021370000022053584c4ca00040440a10008998000002840020e24280022050084c542660000c22050084c74c0008814d6100084d80008088700a1000b0001811a304002136
  | 7, 0, 15 => 0x442001098e800c11ba5180a100084dc237217814200109b800181108004260e608816cc100086c26e00060440a10008398000508004263a243000000c0880426425000440a011884c4cc080881420150084dc00c108814023109b000221c028046213600030236d0800426c111781420150084dc00080881420131330440a100084c4c007
  | 7, 1, 0 => 0x8dd00b6d0800426e0000044203e0084d418110284002131d380022050805426266000440a1000b3026c11a3014200109899c000008814f801072b042346028400213708d1838050800426f9008816da100084dc00080881420010db00022050086c262a60064006110280426c001c0440a100084d80011a301420013bb00022050800427766
  | 7, 1, 1 => 0x4438050084c84c1102db4200109899c000808814021315300022100084c014d6608440b6d0800426e00040445e0508005800000881420151d280006110280426266088700b6d0800426e0008814021b1884d8000008870201b09a800222f02804262a6088bc0a10008a026e00b503022100084d80003088700a0109b000181108004261f6
  | 7, 1, 2 => 0x445e05008c426c000e0142001099218001102d9820131330468c050800427787040440a100084c00e1102840021307099c2205080547c0109b800181108004260d6000440a010989884cc108814200109839c001117815380109b044380508004260e708bd838050800426e0008bd80a100084d800c1088140213213000061102840020e6
  | 7, 1, 3 => 0x5a822050800426c00018440a010d84d80011028540213153304220508004261f70004420010989800c0008814d6100989980000040440a10132800101102804621360030422100084c00c00088702001098018000008814262a132800001108004260050001420010989890c00b70440a100084d8001155814200109b0002e0c0884002136
  | 7, 1, 4 => 0x60440a100084c4ce0808d180a100084dc220508004361307380022050086c2642608a6c0a100084c4ce00002782205080054700808814200109b830221c0284002137000001811080041ca11a30bc0a100084dc00110284026260030440b6d08004361370002022050805402c0008a6c0a100084d8220508004261f1338e0222f0284002137
  | 7, 1, 5 => 0x3022100084c74c17608440a100084dc2e110e014200109bb9022050800426267088bc0b6d0800426e000b8440a100084d8000508004361324300000110280426645000440a15008c426c00018445e050084d8000008814f80109a801c8110284002136000440a100084c1ac00000440a310989942205080540213003b0422055504002137
  | 7, 1, 6 => 0x2022050084c84c00040440b660800580011a30142013133045ec2f0284002137088700a100084c34e1102db566100084dc101102db4200109b830220508004262770030422053a80426c00088bc0a010990980011028400213463000000b0881402135
  | 8, 0, 0 => 0x202205080054001102804262a508816cc100084d822050805402136000440a1009899410110284002136088bc0a100084d82205080043613608814200109899982110284002136088700a100084d8001102840021350003022100084d4220508004263a6000440a1000839406110284002136
  | 8, 0, 1 => 0x181102840021360881420010987d800110800426005000142001099214220508004260e6000440a010990942205b6840021360000c22050084d423460284002136000440a011884d422050800426006
  | 9, 0, 0 => 0x110284002135
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf0ff098cffe2fe12f0ff08080000e261ffe2fe12ffff1d9e001ce3e50f00f7f7
  | 0, 1 => 0x1c01845542e6630000e3e5ffff1c1affe21c1255420402ff42f612ffff1d9e
  | 0, 2 => 0xffffffff001c0000aabdfbfd001c0184aabd199cffe3ffffff421412cce0fe00
  | 0, 3 => 0xa0bd08080000e200ffe21c12f0ffebed001c0000a0bd098c50420000aabd199c
  | 0, 4 => 0xaabd1818ffe31c1a00bdebedf5ffee6bf5ff0d8e555e0586f0ff098cffff1c1a
  | 0, 5 => 0xfaff199cf0ff0808001d01edffe31c1a0f1c141288a01800ff421412001c0184
  | 0, 6 => 0xf0ff0808ff42f612ff42f7f7ffe2fe12ffe2fe12ff4214120000e200ffff1c1a
  | 0, 7 => 0xff5e1596a0bd0808aabd1818fae21810ff42f673001c01840000e3e5ffff1d9e
  | 0, 8 => 0xff421412cde0fe63a5bdee6bffffffff001c0000331f01ffffe3fe7bff5e1412
  | 0, 9 => 0x184cfe0fe12ffff1c1a0000e261f0e2ea000000e3e5afbdfe7b00bdebed
  | 0, 10 => 0xfffffe7bff42f612ff42f673ffff1d9effe31c1ac0e0ea00ff42f7f70500e663
  | 0, 11 => 0xffe21c12f0ffea69aaa0fa10f5ff0c0aff5e1596a0bdea69aabdfa79aabdfbfd
  | 0, 12 => 0x5442e6000a00f3f5ffff1d9e001c01e50f001412dde2fe02afbd1d9ea0bdea69
  | 0, 13 => 0xe200ffe3fe7b5f42f673ffe3fe1a5042e2610f00f7f7331f019e
  | 0, 14 => 0xa8bd1808cce01c00cc40f600fce3fe08001c0184a0bd0808ffff1d9ecce0fe00
  | 0, 15 => 0xf1cf7f7cce0fe61221d019cdde2fe63cce01c00eee1fe1800a1ea08cce1fe08
  | 1, 0 => 0xffe3fe1acce0fe61aabd1818cce01c000000e3e588a0fa00dce2fe610000e261
  | 1, 1 => 0xe261a8a118080a1cf3f50000e3e55542e602cce01c0000000000aabdfbfd
  | 1, 2 => 0xc8e018000500e663ffff1d9e5f42f7f7ff5e15f7ffe3ffff331f019e001ce3e5
  | 1, 3 => 0xf0ff0808ff42f673aaa01810c8e01800ffff1c1aa0bd098ccce0fe61cce0fe61
  | 1, 4 => 0xcce0fe00ffe3fe1aaabd1818aabd199cffe31c1a80a00800f0e308080f00f673
  | 1, 5 => 0x301f01edabbd19ffffe31c1affe2fe12f0ff098cf05e000088a0fa00ffe3fe7b
  | 1, 6 => 0xf0ff09ed001c0000f0ff0808ffe31c1ac0fc0800a8bd198cffe31c1aabbd199e
  | 1, 7 => 0xaaa11818cce0fe00321f019c001d01edcce01c00aabd1818eee1fe18ffe3fe1a
  | 1, 8 => 0xfce3fe08ff421412331e01f7f0e3ea08afbdffffffe31c1aff5ef7f70f00f612
  | 1, 9 => 0xff42f67355420402dde2fe63001ce20088a11808dd42f663aabd199cf0e30808
  | 1, 10 => 0xffff1d9effe31c1affe31c1affff1c1affff1c1a0f1cf7f700000000ffffff9e
  | 1, 11 => 0x88a0fa61001ce3e5f0ffebed331f019e0000e2618da0fe63dce2fe0000a10808
  | 1, 12 => 0xff42f673dde2fe02001c0184ffe31c1a00000184c8e0fa000f00f6730f00f673
  | 1, 13 => 0xdfe2fe12a0bdebed001c01e5ff43141aff5f159eff4215f7ff42f612cce0fe00
  | 1, 14 => 0xffe31c1afafffbfd000000000000e261c0e00800aaa118185542e663fae31818
  | 1, 15 => 0xc0e00800fffffe1af0e30808ffe2fe12001ce3e5e0fd08085442e661221d01fd
  | 2, 0 => 0xaabd1818fce31c08001c018400000000cce0fe61ffff1d9e0f00f7f7ffe2fe73
  | 2, 1 => 0x1d018cffe2fe12ffe3fe7bfcff1d8ccfe0fe73ffff1c1af042e261ffe31c1a
  | 2, 2 => 0xe200aabdfbfdcce0fe000000e200cce0fe000000e261fcff1c080000e3e5
  | 2, 3 => 0x31c01f7505ee3e50000e261ffe21c12ffe21c128ca01c00001d018c0000e261
  | 2, 4 => 0xaabd199c5542e7e7f8e31808aabd199cffe3fe7bff5f159e0000e261aabd19fd
  | 2, 5 => 0x331f01fff1ff080a0e00f7f5eefd1c1800a1ea69fee3fe18ff5f15ff331f01ff
  | 2, 6 => 0xa1ea08001ce3e50000e3e5ff42f7f7dde2fe630000e261aa1c11940000e200
  | 2, 7 => 0xaaa11818ff421412ff421596ff42f7f7ffe31c1a8fa01c12d0e2ea61ff421412
  | 2, 8 => 0xffe21c12fcfffe0888a0180000a0ea61f0ffea69ffe3fe1aa0bd098cf0e20800
  | 2, 9 => 0x231d01ff5542e6630a001194cde0fe020300e3f7dde21c02faff199cf0ff098c
  | 2, 10 => 0xcce1fe69321f01fdffff1dffffe2fe7300a1ebed5542e60200000000221d019c
  | 2, 11 => 0xffe3fe1a0000e261ff42f673aabd19fdf0ffea69aa00f3f588a0fa00fa5e1194
  | 2, 12 => 0xcce0ffe5eefdff9cf0fe080000000061001d01edff5f15ff88a01800001c0184
  | 2, 13 => 0xf00f7f7ffffff9eccfcffe5faff18185542e663fffffe1affff1d9effffffff
  | 2, 14 => 0xf0ff08083303001afffffffffcffffedcce0ffe5feffff9cfae31818001ce200
  | 2, 15 => 0xccfc1c00ccfcff84031ce3f7fffffffff3ff081afc5ef6000c00f7e5030001f7
  | 3, 0 => 0x10008eefdfffd000001e5aabd199cffe31dffffff1c1afffefe12a8bdfa08
  | 3, 1 => 0x5f421412ccfcfe000f001596faff199cffffffff001ce384ffffff9e
  | 3, 2 => 0xfefffffdaabdfb9cf0ff08085542e663fffffe1ac8fc198411020002fffefff7
  | 3, 3 => 0x1ce384fffeff96f0ff0808ccfc1d84330301ffeefdff9caabd19fd03000012
  | 3, 4 => 0xff5ef612fcfffe0801000063f0e30808001c0000bbbf199eccfcff84ccfcfe00
  | 3, 5 => 0x51ce7e705000402000001e5aaa11818
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffe1e0fff8e1c0f0ff402000674623fff8ffc0ff98a1c0ff9ce1e00f00bfdf
  | 0, 1 => 0xfffba7c35567c66300003e9fffffc160ff98b9c05567c060ff98e1c0ff98b9dc
  | 0, 2 => 0xffffe1e0ff9cc160ff9cf9fcff98a1c0aa98399c00632080ff108140cce8fe80
  | 0, 3 => 0xa0980000ff98e1c0ff98a1c0ffffe1e0f09c4020aa98218050674020aa982180
  | 0, 4 => 0xaa98010000631e1f00675e3ff5988643faff67a3aafb2783ff98a1c0ff9cc160
  | 0, 5 => 0xfaff79bcf09c40200007003fff98b9dcf09c5e3f88883880ff98e1c0fa9c61a0
  | 0, 6 => 0xf0980000ff98ffc0ff98bfdfff98bfc0ff98f9c0ff98a1c0cc88e080ff988140
  | 0, 7 => 0xff98a1c0f09c4020ff9cc160faf87980ff9ce1e0aa98218000633e9ffffff9fc
  | 0, 8 => 0xff77c160cde8fec3a5988643ff9cf9fcff9cdf7f3317017f0004583cff9cc160
  | 0, 9 => 0x6778bccce8fe9fffffe1e000675e3ffff8e1c000677ebfaf98874300ef7ebf
  | 0, 10 => 0xff988743fff8e7c0ff108743ffffe1e0ff77c160cce8e080ff10bfdf05008643
  | 0, 11 => 0xfff8e1c0f0980603ff98f9c0f0ff4623ff9ce1e0a5988040aa980703aa983f9f
  | 0, 12 => 0x5467c6200f00b9dc22731f1f3314016000001e1fccebfe83aa983f9fa0980603
  | 0, 13 => 0x88882080dc8ce0a005639e5f5567de7fccebfe9f5567c0600f00b9dc3310015c
  | 0, 14 => 0xa8983880c8e87e80cc88e080fcfbfe80ff9ce1e0ff9cc160faff7fbfcce8e080
  | 0, 15 => 0xaf98bfdfddecfee02210011cddeffee3cc88b880cce8fe9c00eb7e9fccebfe9f
  | 1, 0 => 0xfffbffdfccecfea0fa9c4120cce8be800000389c88883e80ddeffee0dd8ce0e0
  | 1, 1 => 0x4402088883880ff9cf9fc0f00a1c05567c660cce8f88000674020af98b9dc
  | 1, 2 => 0x88e83880cd88e6c3aafb3f9f0f63bfdfff14816000633e9f2213011fffffe7e3
  | 1, 3 => 0xf0ff4623ff77c763aa983980c8e87880f0ff5e3fff98a1c0cceffea3cce8fe83
  | 1, 4 => 0xcceffea0ccebfe80aa983980fa9c79bcff738140888820800067402005009e5f
  | 1, 5 => 0x33170160ab9839df88eb3e9fffffffe0faff61a0f09c4020cc88f880cceffebf
  | 1, 6 => 0xf3ff416030140020f0fc4020ff10995cf0fc4020aa983980ccebbe9faa98399f
  | 1, 7 => 0x8888389ccc88f8803217013c0007002088e83e80a098181ceef8ff9ccce8fe9c
  | 1, 8 => 0xccebfe80ff109f5f33140160ccebe080af98bfdfcc88b89cff9ce1e0cc88fe9f
  | 1, 9 => 0xff14c16000630603ddecfee0fc9ce0a088eb3e9fdd8ce0e0aa98398000630000
  | 1, 10 => 0xfffbbfdf0000181cfffbbfdfff98b9c0ffffc763ff98bfdfcc88a080eefbff9f
  | 1, 11 => 0x88ef7ea3ffffe1e0ff9ce1e03317017ccc8ce0a08d88bec3dceffea000631e1f
  | 1, 12 => 0xff109f5fddeffee033100140ff739f5f0000389ccce8f88000001e1f00675e3f
  | 1, 13 => 0xccebfe9fff9ce1e000040020ff13815fff17817cff10815fff77c760ccebfe83
  | 1, 14 => 0x630000fffff9fcc888608000001e1fcc88a0800000181c5567c060c8eb789c
  | 1, 15 => 0xcce8e080fcfffebfc0eb4000fffbffc3aa983f9ff0fc40205567c6603314017c
  | 2, 0 => 0xa898389c00631e003214012000001e1fcde8fec0ff98bfdf0f63bfdffffcffe0
  | 2, 1 => 0x1cfff8ffdf00675e3fff98b9c0cde8fedfffffdf7fff77c160c8eb7e9f
  | 2, 2 => 0xcce8e680ff9ce1e0dcecfea000674620cce8fe9fcd88e0c0fc98b8800067463f
  | 2, 3 => 0x3314017fffffe1e05504c060fff8f9c0aaf83f8088883e800007003c00000603
  | 2, 4 => 0xaa983f9f00633e9f88eb3880ff9cf9fccdebfedfff10815cccefe6a3aa98399f
  | 2, 5 => 0x33170160f0ff40230f00bfdcfffcc16000675e3fccebfe9cff14817c3314017c
  | 2, 6 => 0xccebfe9fff9cffff00002080ff10b9dccdebfec300674020aa982180cc88fe80
  | 2, 7 => 0xaa98399cff14c160ff10b9dcff10a1c0aafb3f9f88883e9fddefe0e0ff738743
  | 2, 8 => 0xfff8bfc0fcfffea08888208000ef7ea3f0ff4623fffbffc0fa9c61a0faf86180
  | 2, 9 => 0x2310015f5567de7f0a00399ccce8fe830367477f88eb3e83faff61a0fa982180
  | 2, 10 => 0xcceffebf3317017cff98b9dffff8ffc300633e9fccebe683006306033214013c
  | 2, 11 => 0xfff8ffdc05008040ff77c160ab9839dcf5ffc060ff10b9dc8c88b880fa9c61a0
  | 2, 12 => 0xcfe8ffc0eef8ff9cf0fc4020000700230004003cff178160c8887880ff108140
  | 2, 13 => 0xf00a1c0fff8ffdcfffcffe0f0ff583c05638643ffffffe0ff9cf9fcfffcfffc
  | 2, 14 => 0xf0ff5e3f0003001fff9ce1e0ffffffe0cce8fe9ffeffffbc0063181cff9ce1e0
  | 2, 15 => 0xfffcc160fff8ffc0ff9ce1ffffffffe0f0ff403ffc9ce0a00f00bfc00300015f
  | 3, 0 => 0x3001ffffcfffc0000001faafb3f9f03631f5fa0fb1e1ffffcffe0fc9cf8a0
  | 3, 1 => 0x5004402000631e1ffcfcfea00f00b9dcaafb399cfffff9fcff98e1c0fffffffc
  | 3, 2 => 0xfffffffcfe9cf9bcf0f840005504c060fff8ffc0fafc79a000030003fffcffe0
  | 3, 3 => 0xfe9ce1a0fff8ffc0a0fb0000ff98b9c00303015ffefcffbcbb9c39fc0000001f
  | 3, 4 => 0xff9ce1e0fcf8fe8001000043f0730000ff988140aa9b399ffefcffa0fffcffe0
  | 3, 5 => 0xff9ce7e30000060303000140aa10191c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 428 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 428 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 428 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 428 then wireAt i else 0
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
  | 4 => 100
  | 5 => 1893
  | 6 => 3079
  | 7 => 549
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xad0952eda906c6eca5d0235da5b1895ea420c7d2a3b459dd99dcebd899db474299a74dbb97e558e88c80e39c896d68a28764b5fb84ba098e83ddcd0b825e076f8015cd0e7aa619c77579551f71c3587670afe7d96efe59596e57375e6d8f2edd6768a01b641561c461d64a765955bc9f571cc2685551c3ea549e5993535252745233fbca50bbc30c4fb1572f4e2812ed4dcbac5146995ffa43b15e3042f9161c3ed179c23e7591853d1001c538cd5dd038867c7e35c693bb34f225e62e5479782cce27872bf321e62b1dfc4a2560f736238e328b196e4440169d92011665e4151422e5c51183fc3f10200d990cb2d79f0a0e948108c4963e08a0ea2e06b24666
  | 4, 1 => 0xfe6b3182fd48e936fbfbb105fb83fe85faf6501cf743abf9ef1ff0e5ee9177c6ebf9fd0febd0fd1ade3ef8ddde0d212fddb3127ddc9ac336daf13c98da6d09bfd9306c2cd7981a4cd56ff3bbd4741f70d29dc29cd1b0ab8cc9627f23c91de78fc7b86df0c7134895c63426f1c139cf41bfd3c2abb9cfa6b9b977d6a3b8d446a6b4c44ad2b34decf0b1da1ebaaf671590
  | 5, 0 => 0x828de8407c991ac07b19ed40790d9fe07340f3f0725ee4606d7d66a06b0bcba06ada0b206a9677e064dd06906337d7e0631bf700631958a05e178a805c6edb105abfc3705a68f13058fe465058059820576dc4805498f1b052e6d76051f0b4c04fcadf404eafea80494f4390494df28046741f5044c81c00443f3b40443ab9704048be203ffe11903e4056103c0b365038daf1d037ee317036a9fd803368ce30333322c032a2ef7031a2e07031079e70309181a03062e7102cfb96d02bc09850243d8e002013a3501f162eb01e2644101b7d38901aa0a15019cc30500ff6f2600f178e100bad0d100a6b81b009f1d5800651ea30064001f00093666000774ea
  | 5, 1 => 0x1223993d120d7b0911ffb80411fed19811d7113011a440ce10eff33910c2471c10b3f4b010ae0334109186491047abfb103493d3100de9af0ff3f87b0ff29be10f9cc2a40f49110e0f2bb9e10ee058a50ec7d4830ec02b9a0e8063590e72451c0e6eb22c0e44e3c10e2a7d3c0e150ee20dc842020d7ddefc0d314b4c0d23b8f40d1520d30d08dbd20ce839d40c980d9b0c55500f0c3a91c10c259e520bdb4c4c0bb180bd0babd90f0b995d940b871e880b6901250b23758c0af3f4ed0ae59d170adbe0660ab94ae50a78a5e60a72d1b20a07724b09f96c2909f1e53108d7432d08c9dc4108bcc40808ba44bd088ef2ac08789b5a0844afe40837dadd082d04db
  | 5, 2 => 0x1a9b477e1a978b311a800ba91a72cf311a3777e819fcdcbd19f44c6f19f2e60719c8435e19bad62919abc0a019a8f8c5193d61f1191ee2aa1918259618ef80a218e679dd18ade38e18ab88ae18838b7518794e8d18693feb1837855918227aa9181e89cd1811940d17e430ae17289acd17155cf016e568cb16da7dbb16cbb75d16b4c83a167e22d3165fe773163b784b15f4019d15b7c81d15a79ef215269d611510fed214ad37d8146d0b751458c9041445b0d6141ca229140e0c8413cc57db139565d8131d37e913159bae130cebe812f6678712f3181e12f13c5012cc991c12cb233b12c9302712a72bfc129fc6c812989d3f12817302124f67ed124401e0
  | 5, 3 => 0x235fbb4323287d9c22c1230122c06a9222929657228580fd2244ca0f222a9a6f2204794121d41e4921d1b3e22175d42a216921fd214590ad21137ced20c261c120a42f03208632a1203a8cf11fa62c3b1f9d32b51f9c9feb1f90ead11f688c841f4779391f27a4f01f13ed391f0eae321f07c1041ee5d9171ed72a341ed054d51ec1562b1ea0b5301e8b31661e8492181e76a4101e446e751e3f81531e3bf7c11dc51b581dbbc0591d83ab171d4209d41cf404ac1cc4c2581c96b6551c74a9a81c50a1dd1c3786351c2ebfe61bee1da61bce423c1bc9bf551badf5361b9aa1651b97f8481b8298901b479b091b2c3e2f1b1ac3441b0572ad1ad1ebcd1aca8918
  | 5, 4 => 0x2aa6489c2a5b10b72a4617db2a3e3a4c2a20fa352a06a12b2a01014729f5c49b29ee46df29dd41e829ae385b29ad6990299b78b4294a550f28e6805928758dd82837be2a28291abb27ed2a2c27e965a227dd657d279a239c273aa8fd2721344e271d5a4326ef759426ebc28226c7871c26be6c2a26b8267c26916f6e268a89492687498c264ab71c26452ffb2639216025fe1b5f25ef70e425b5804e25a49cd6259d7a832599d9b225954b71259170d9256fd1d42566f7e7256305df254092b92531543125214b8224dc2b6824d33ac624bcc62024ba6b2e247656ba246b0ba3244582e72444d81523f65be523f52a0c23cbaa4d238936c5236b2dd3236ae2ff
  | 5, 5 => 0x331fc9e932e4fb0e32bb011b32a0483432900cd1328c3dbc327def1f326d73e032500b82324bcc6b32173fcf321724fa31fb910d31c825d1317acda0314e8a3731495134313b8e3e31060fb931039ff930e2511830ca4645308ecb703047ae013029c4c72feadc3f2fda976b2fbf41832f8ebae02f8706752f6984462f2ab0c82f22d3be2f09e51e2ed820f52ea0a1782e8052352e6325fa2e14fda32e0ffea62e0488612dfaa9b02df434de2dead1f82daa449f2d8e4cda2d1bc1c02d182fe32d0d630f2c9a5f9d2c8411622c77e3812c7011fb2c655ded2c424d2f2c1cc4732c0a140c2b76f8282b3d89a52b2669682b18045b2aee58a02ad26c772ab15468
  | 5, 6 => 0x3b576e793b3b0b373b31ef693b1618cd3ade54d03acf56263aae486a3aa150983a41d7f83a3b46bd3a2fbc353a0b35ab39d54d1939cdf32238f9be7238e0669238d2d59f38b0729d388893c038839399387b381438543e5c37d8e59137bfde2837bfcd0637b0ce5c37a19679377a402f377a39683773f94636fa154a36f8184e36b14d67365a5609362616d53605aee435e12a4935dfaed635d7e01a35c2ca9635b2d02d35a48387357e76353551abba352e029435117fd63504006b3503de6434cf212e34b81348348c4dd4346ecf4e3457c3fc344a4a50343fe85834298d9733f32efb33a00867338647df3375e95b335fa108335343963338c6cc33242b52
  | 5, 7 => 0x43e3236343e0e6d243cce8b743c3861443c2bb8043ba6165437b332a4360c3c2435fc39743416fd1432eb0054306094c4300afcc42d065e6429882df41f9aa4f41ed0ff641ea025e41664734415af61c4140cd974140be78412c05a240ff3cc940fbbb5840d152e040c31e4040ad272b40a7d96c408ea423405cbf734047e54f403e72533fe1a5c13fbd2ffd3f97a8c93f6e317d3f3c34dc3f38d5953f0bf0d43efcdb5b3ef96ea33eea7a0b3eded10e3ece6a8d3ec4a5e23eab37e83e9380f83e9166553dfe07303df1fa753de89d2d3daf4ee53d91fe003d3e1c663d2b8def3d190a823d10491b3cd0f7463c752ac63c464a483c2024113ba08e0a3ba04c27
  | 5, 8 => 0x4accbc254ac213184ac1763d4abaff224ab01e644aa7a7724a8ea1844a6181544a5b057e4a597b114a3ffc2e4a33078d4a2e20f34a0c9b2449bbcdbb497e782e497c0dc7497957b8497203bd49628ae1496047fd495f489d493dae5949213f1948dd25c2489a5fcc4850c0e548410dbe4837d5e947fcec5447bacf4747ad1d7f47a5ca5e47896da14743a25e4734cfeb47162d6846f355fb46ca9a4646c91ed346c5524346ba820a46b77d4d469a428a465417d64628e440461e04104617139e460f360f45f2b44045b6b4e34584e5c945722de14545fdd94540d57c4531643b451d23e14510386b450ee24a4496f5814447c02c4438c18243f7659d43f1ac50
  | 5, 9 => 0x55cbafb455bd0f4655b1e4bd55902b135564bcc95546c71e54e1d12954e0d59a54a88dc654a3d1625482b7a6547f775e545d2eea545a67825455a8f35453871453d907345357f09f534b352b52e7e38a52e16f5552d44e5352b8eaee52a1bc80527a04ff526e9da2524b56f35241589a51ec528e51cb541a51914969519002b551757f4a5175659750ec0dd250ba208e506e7f2e5069d8914fbd83324f8866bf4f096e2a4ee89e564ec7b4284e80b4664e7c438e4dff0f6d4df9b9184dea04bd4d60d0f94d36b3784d09940e4cf122b14ceebcb54cd49bbc4cb866b34c8293554c5a9e344c425abc4c2d7fb94c1e0f4f4bf0305e4b13b3664b108b224ae6c49b
  | 5, 10 => 0x5e007cba5dedd9b25dcd528a5dbe0bb95db36c4a5cfc059f5cf1a4bf5ccb71ec5cbeb56e5c1222845c0f6e165ba1f27d5ba13d565b9c13115b961f3e5b77ada45b44757b5b2e24535b23aadd5af93d455ae092cc5ae023be5abdfd0a5aafccd15a7e77f85a6ff0345a6beec95a3bc6835a22a0215a1ebf4259d8e24959b10dea595ca5645955bc9f593cb4305936d8eb5932b7e7591b5fa258ea064558bf3fc558ae908058ab615958a962715898c34658771c2f585a206b5852aa0a58412f2457fff1f257dcc5f857af72635778234b575acf5e574a8618571da45456f94ce356f652fd56d0d517568f45b0568680a656193cef5612d3bb560989e755e0f691
  | 5, 11 => 0x65ab80b0657951b6656bb352652f3f1464ccb220644cbcf364403349642a7b8a64282109641cde4964175001641719ef63e1515563d5e08a63906bd0633b8442630dec1a62e09eed62d73c9e62b9c43e62ac49896288791062856eda627e07b56270d656625ed59462447a60620ad0d561d6bbd261c39cc861bb5db46167ce9f61627fbd6128463e611226aa60e2670760d6578760a84167609723716090d0db603cb5f56027315f6021cfb4601bfb80601050da600da1ef600d12c4600a4c28600203b25f9de0cd5f95b6ca5f5e596d5f47dfae5ed89c395ed0f46c5ecffb755ebc04aa5eb5baec5eb553985e9d06005e918ebb5e7474855e4a40f65e438137
  | 5, 12 => 0x6d7b1e896d481e356d4444126d0530b16ce020e06cc87f656c93ca6d6c9143456c5b7c4e6c40357b6c21e01d6c0923906bd3e38f6b6f1a7c6b6a5fa76af6085a6af58ca86ae8a16e6ae2c0696ad909ea6ad7d1276acb8a7f6aadb7d96a9f3d646a9cd22d6a2f1d6d6a04cf9f6985b7716983c7246948908f6935d9086919169e69143b2b68f93cf568efc6ab68eb2e2768ad80c3687bf0f6685d06e26841c70d683a5af26813567f67f74f8a67d2cf566786995c6778b53b6766dc32673756e367302e6b67189ea766b2325766af026f66a12718669faba5669bdf156686072266811a27666e52ff6660ec13665727686626027e661ecf216616cfa265d80541
  | 5, 13 => 0x7657efb37607ef287605fc6775f52aac75df505a75ac592f759d8eab7545c9b97520501c74fc5a7e74daa42974da3c8874c503d474b9b0cf74b7626c748ffcfb748187bd7480c464746e2d1a743d1b9974154d9373d4c9b173c806da73c263c5736d25e872eb557a72bd239872a9afa17258a20a7223936871f0def171bfc78471a82e247176cb727167d63b7161e9aa714faac4713c73b1711e2ef77115faa97110f9b470cf79f670c17cdd70baca9a70b0f4007063a8ee7009620c6ff0b37f6fe7072f6fb2161c6faa02f76ef6044a6ef026236ee893806ed965846ea561076e98aa706e8b3e466e80d31d6e7b64176e3e9d9f6e1c52b66dd045ea6d9060e8
  | 5, 14 => 0x7fa35b327fa270447f68c0de7ede49c47ea1d2967e9f9c477e9958f27e566a9d7e20cdc87ddcd5d47db966927daa39967da15dbd7d9b50407d94988b7d271a497d08dd807d03da207d038ddb7cfc59ff7cf0b0fa7ce331f27cdb1c037c979fec7c61cc9e7c30735a7c1ba1ea7bde9db27bcd70c47ba696157b86ccb67b6474797b645ff47b593f177b3443be7b1bddaa7b1b024d7a5763947a4f21827a2dc62779eeb89479d3da2079cd144a79c5cfb879c25fcd79aaad77799e4e4d796fa75e7950728b793c179c7923caef78fd1a20785c7f0c77cbc2f377b352ca7799e3ea7798726c778f67c77789f5d9772ac20377085e56769dbd7b768ef8cd7678944c
  | 5, 15 => 0x87ce13e887a275b28776e6bf87678c1d874010af8735c667870843f586cfce2186ba74128686fea8865a8250864dc2de862d47bd8609879585bcd5b785ae73d1858bdcf78589f30085850d46856af7ba853a4c7684d3f9d184b89fa484793689844ab54d840b6103840b553d83fdc36683f1fd9b83f0763983c16cb583bec33483b5df3e83ad2b2a83949957835e0e428357951f82bd117982a8bfa0829c54dc826eabfd823562668230e94381fb2d7281ed7cf581dbe7e781d4f09581a9ee2781a43a97818751b1816b63cf8142a452812f08a581187c5981023da580fe78ee80da6ecf80862b31805e468080425d708032be23801db8b67fb8d0c37fa6dc4d
  | 5, 16 => 0x90cff4f590bf74309043ccbf8ffa53ce8f9b570a8f82c8ef8f6d9bf78f4ea1808f41ec218f2822fb8ea8f2348ea2d68f8e8f4f568e863ea68e5ab2b18e4625db8ded4a1d8dca1a018dbde2b18db68f908db253fc8d90c3478d8f306c8d7e8e118d7cb69e8d6613338d5bcaf58d436d758d3183298cfe04b38ce92e158cd019958ca6d9428c79d5e48c46761b8bfd3bdb8bda5dcf8b95aafb8b91b9828b2196e98af624048af0bd0d8ae7255a8ada35e58ac7ec5c8aaf3fb58aabc59c8aa990268a9453058a4f797d89f1ac0489db5c7189c87d16899c58c98976d00d8960789f88c83cf788b3e7bd88b3e26d88a6ed76888353e7886f468c88091e7f87d4457b
  | 5, 17 => 0x9ae359ca9ad64e539aa84f999a6a0d5f9a46a3ab9a19d85a99bf306299a8db69996f44c199681ea3995f1586995bc3f4993d2dea9920d2b69916dd7b98fa57c198d59dd998a9dbd098a4183498849e3598820847987f62d4984d4c2097d1955a97a0c7e7977988b5976eff3e976ae5dc974c1f95973e7a00973732db96ede65b96af72e0969a02f4965ead85961055fb9593bdf3958e356c956f545e9562a686954fc74a95405b669529073694c55d5d94a96b0c942a412f93b37d75939cbeb69397c86293850e89931a5940929b6a3e926b8b709266310092330727921878a291e1068191d6f82a91965456914975f59145070390f5ae6790e032ed90d5f05e
  | 5, 18 => 0xa3ae2370a38c9652a389c412a387c9e6a34511bea33fbf13a30fa849a30eb9d9a2ad6950a2a5f21ca297c090a295b8a0a28e0197a283e8d7a28048d7a26a8effa269b11ea243c744a222caeda2203348a1f65016a1acd843a1a8e42da1a677eca17ac769a134700fa128dd27a0cf6af9a0b02b82a0a7fee6a0946163a038117da01952369fd29dbe9fc39f149fbadeb69f9a06369f990e5c9f2c24d49f0ef6c79ee0a9f99eb2b83b9e87f9809e5266af9e453af29e105a449e01e5069db7c9a49d89aa3f9d6f29a89d3f24fe9d34ddfa9d181ac49ce75c089cc015c59c5f31f39c5c44889c2876279c00aea09bf1bbc39b7a87309b6ea1f59b3fa6d69aea5383
  | 5, 19 => 0xabe8ca73abc8e105abc18022ab879c4fab603923ab53c4b2ab52b9b8ab408335ab271addab08ea14aad2f941aa85cc87aa4533f1a9b13f7ba936bc1da934affca919d337a9100b4ea8f1641fa8ecd815a8d59960a8ca8970a8819b88a8669a56a865f91ca859e0b9a839c7cca835d8cba7ee0b6ba7b7800ba79d4384a790cadfa77a95bda77344efa766a6bea75e0bbca75aee39a73bea18a7155cb9a6bc967ba69dfedba67a8be9a65d8b7aa617fd35a5ffe93da5ed0177a5de7451a5d92692a5c2a7c7a58500a3a55895c5a541848ca536d877a5128d32a4f61575a4ae943da49e7f3aa4889bcda46c8e7aa45500dea4513661a43f33b0a3f70036a3c2b37b
  | 5, 20 => 0xb42ae0b1b40c576ab3fbb3ebb3ebd1edb3276af9b2f625e8b2f0e612b2806ea3b277080fb250faadb2367de3b211d1ffb1fdfaabb1ef0574b1ea96e6b1e904ddb1e2b225b1d0f4ceb1c6c7c2b111c465b0fa02f9b0d7a25ab0cc0ad5b0b00296b0ac7d30b0aa6afab089527eb0394555b01594d1afd6fc75afb9cd7baf9a3b7aaf63e29caf5955c1aef13af2aeedc374aeeb5503aedbe065aed31d03aed233bbaecc423faec2f681aea381efae796361ae528c3fae2894fbae034a39ae024dc2adc3d6efad8da1f0ad77a164ad725ae4ad64a1fbad3ee770acf62320acf58f5facf3afe6aca90f56ac7f1831ac71b145ac56c1b2ac36c7b0ac14c882abf649b5
  | 5, 21 => 0xbcfd1638bcf94d49bcf5693fbce8fbd7bcdeef80bcdbbf5fbca2d123bc89f4fdbc7cb0e6bc710c4cbc4b0027bb898f60bb63f907bb5225c2bb177f5dbafd2097baf0a4aeba9ef791ba8cb0deba65682fba6281beba0d2170ba077845b9f6d697b9e58ee3b9af7d0fb9aafa28b9a93256b99cb93cb9844959b94f6919b8e33a68b8db0dd8b8c53425b8bb2bd1b8904d17b87c8251b8762641b801a423b79561c3b78cfb73b724ecb4b721bee6b70dbfadb70a2e66b7009656b6fff77eb6fca140b6c14fdbb6a6cc70b6724c41b64ba650b60b6c3eb569fa58b5393358b508b6f6b506c97cb4e58fd4b4dbdd0eb4acf230b49c0378b4792543b45f5da6b4505e97
  | 5, 22 => 0xc6c2867ac64404f0c6336dc4c6288efdc60c3c7fc60295d3c5f226f3c5c5864ac5b46b83c59f0ba7c5923997c5877ef0c5798610c562bb54c54f354fc4efad0fc48017dfc444ff07c4299602c3bc9d37c3bc7c5ec39d6117c38cf472c38144eac34440b2c28db3afc2812c72c279c87fc23b95b5c1ec0d1dc1bf51f0c17f70ffc17d1e9ac1626cb3c12b801bc082c44ec080d7d3c0707a66c04eae55c022b84cc00e9e4fbffed663bfe9a7acbfe38c82bfd29603bfb6f597bf5f5862bf5b6488bf26cb80bee25b10bedd7a9bbe8709c5be3d9487be1bc7c4bdf9a2aabdf12f0bbdc73239bd9abb0bbd959dfcbd7dd406bd4ce980bd24458fbd1a7717bd056bd2
  | 5, 23 => 0xce21f670ce1c74a2ce199109ce0386ebce0065bbcdff21cdcda88669cda1f091cd7e1958cd76010ccd44a3a5ccfc26b6cceab046ccc40849ccb95bc8cc80fe59cc734fd4cc618d08cc4b94b8cc33711ecc333caecbee0c66cbd2b566cba8c622cba7ed43cba47c9ecb658819cb63ca3dcb17515ecadf2e07cab75ed4ca608c3aca348f0fca238802ca1bc0c3c9fdff46c9f92c02c9c08ad8c9c039d3c9b4a181c971806fc9646090c95f963ec90d48efc90ce97cc907a43bc8cf9373c8b984d2c8b3a74ac875ec95c8718c29c86456e6c842ad08c83f3940c8187651c8090a0ac7b9c636c77fc10dc770557cc7656af3c75b357ec71cca81c71302d7c6eb774d
  | 5, 24 => 0xd9d68b4cd9b8a917d9ad83e8d9a45385d98186fad925f5ebd8bf8fa3d8b2ed7cd8b090f9d876f632d876b4e0d850f5ffd848c9f9d7e7bd5cd7de8c34d7b687ecd784b315d75bce30d619e711d5f2ca03d590b406d5331d03d523e385d5206fb9d4db501dd4cf8c72d4c2279ad4a60d34d3d29fe6d3d04bafd3c9f796d3a40569d3a18879d38f7cd6d33dc259d3353849d334bfd6d32fbee1d317a120d2f9f347d2f2baa9d2cfb92dd2cdb24ed255a7b6d1f562f8d1c8c824d1a6cc5ad183dc11d12f3007d09f984ad08ac56cd0818307d075c1c1d06d788fd051e392d0205e94cfec21a3cf66e362cec17f1ece66dd8fce4803d2ce3d01cece38fc61ce23a923
  | 5, 25 => 0xe2393b59e2147f18e206c13fe1e0d441e1d8a070e1b00c60e19319c4e150da3be1375abbe10fead8e0fc7126e0ed3e26e0c336fde0c097c3e0b914cbe08567bde020a313e0205301dfdae522df8f2033df84863fdf645916df61e5a3df5f0ca2df4974bedf076eebdf030106dedb1212decb6636dec848d2de9bc40bde89143fde5f7109de4ac442de1816d6de0c968cddfd62dfddf58a74dde596b3dde3d15cddb00072dd8a4de7dd5308ebdd421fd1dd38b5f2dcfc7bdedcd521dfdcba47fbdcafa560dc992a3ddc9781c5dc74bbcbdc552404dc530333dc47991edc0f871cdbca6e32dbc306c3daf183eedaa9fad5da9369d1da655e16da06bdc4d9f57f6a
  | 5, 26 => 0xea9c44e0ea879e3aea50d5f9ea4aef67ea2a252fea22df57ea18b252e9d3e17ee9d0e50ce9bee8a2e99a8944e972bad5e9453254e9362310e9263a57e8a75b57e8a23987e8999355e88b0f6de889e2ece888e245e86e2312e8674ff2e8653708e84c48fee842d56ee82f83d3e7da0cc6e7cc90ede7493244e71d8e4de6ba8439e69f2c6ee67b9a9fe6649349e65f4cc9e649d700e5c8b3c5e5765a4ce55a902de54f05dce535c376e52fc0d9e52414c8e4d82973e4d5bc58e4b223cae4aa83f8e491d97fe48a8095e4636b81e43552a9e42d751ae3dd81ade3b7224be3a5312fe385b407e3531b91e3129f0ee3053e95e2e069f2e2dcaef4e26d4c0ee23a9fb0
  | 5, 27 => 0xf1d29988f1c7ffbdf1aee2b8f1a31c9cf19b1151f18c6124f15c66dcf137e00ff10baaf5f0e15a9af0b45f05f0a503d3f09596eef06d8e4af06cef2df0677215f0459c02f022936defe99325efa7a9f0ef9b7bcbef970cd9ef95d4f6ef93be55ef80c6a3ef7a9022ef72843cef5bf623ef2a9869eef53c0ceeec77adeedd7903eedca31ceecaef0aee7df8d3ee67a821ee5071dfee26a379ee042039edfed09deddbc23dedcb3497edbb1083ed91394fed5dc537ed3e9401ed346af1ed244f45ecd8fbf3ecba905decae3bf0ec9bf7bbec7384e8ec20b7a6ec133064ec0735e8ebdaf3ebebbc1788eb9bcc36eb831a28eb576528eaeb2594eae70224eaa21914
  | 5, 28 => 0xfa4332d8fa1fee04fa1a215ffa0b22b5fa06a9a4f9d936d3f9bb7a57f9840672f95b49aaf92de08af918f3d0f8f3bafff8d6e230f8ce0bdcf8b8c821f8726b74f7fb5c18f7ba1d1cf7acfa99f778c13ff72d5734f7221c5bf7084550f7015955f6f58ac5f6e67359f6e4228af6d2d589f6d195b5f6acffcdf69a1490f68fcb53f6739264f6113774f5f12991f5c74cbdf5b6bd54f58da7e0f57e7fabf568c76ef53f6482f52ba0f4f517967cf5075912f5029e3df4ebb413f4dd7db4f4afda0df47c9a06f46f2404f467bb79f45689cff41b73b0f4133df7f3d9eb82f3b8b91ff3524728f336fe24f3239960f3147394f2f263d4f2c2106df289f3c0f22d37a9
  | 5, 29 => 0xffe1ec2effc61319ff5b426cff51181efed98dd8fed5f957febd53e0feb4a494fe785e44fe51daebfe35fddbfe0a371cfe086c32fe030a87fddd64ecfdbc2385fd76f19dfd5c085dfd281facfd21d5fefcf395e3fcd2150dfc96f5bffc8a108efc3edaadfc2c7222fc2925c5fbf86762fbeeb34cfbeb9195fbe009cdfb86e3d0fb710e37fb2d49d9fb11544dfa8087a7fa56c594
  | 6, 0 => 0x60adbb705e9275005e5b50005e5259f05d621c205c51afb058fe46505616d1d053fdb7b053148430514ee4f0514dc93048909320487b31104561a7904559a0804496456043f57a20411360504102d54040c0b3304048be203f01e2703ebb550039f3806038afbb30384051e0352024a03460c970333322c032b668202fc80e602ea5bcc02e680f802d968d302ccca40028140a0027e054002755edb025a0a1d025428020213d613020a97b301f5752f01f2c0b801f0b77b01d2173401c9dccc01ba8b9a0171f03a01675cc8012b00940101d65e00f7322b00e448e400df756400c28fbc008d2738007e1eec0072984b005dd1ee00326c1b000787f3000774ea
  | 6, 1 => 0xbc014940b871e880b494a5b0b3d34c20b37c08f0b2c56a00b08caf90aef74a40aec0c210acd1ce40ab1d8100a95e4cb0a7363370a68c5030a5425c509f4f60a09d076e709c790d609bd602109b0c352098b4d3709785c1d0975abfc096655a809411d890931a3dd092d16930927d4630923517c091f91690914e82d08fca0ad08f748f508d0953808c4ff6108ba44bd08a9d249088e2722086c237f0868822c08647a800858a91d0815841d080c82ca07eae88b07e7bcc907c3219807baffa207b6a5d107b1a8f107a6a2430751df9b06eb613506e1bf7806d8292106b42c0706a9677e06a6168f06a21296069e79d906922bef06476f71064299de0628cfec
  | 6, 2 => 0x11c1c54911b6e682118233c8115fceec115886ef1153ddcf114741eb1120911c110ad0fb1100f77f10cfe01210ae03341047ecf11042f0a0101459470ffda3820fd87c110fcfe9da0fb99ff60f9401e00f7c6e260f73c17c0f6bdd990f59cb8f0f49110e0f2a314a0ef839870ef280890ee7ff790ecf7e430e99663f0e76891a0e7023560e4fc9810e2d9bc90e10540d0df09feb0de2e4dc0db2f2e70d955a9e0d8a78630d7a2d860d5f89580d38aea90d2f31270d15dc7d0d11beba0cef9b9c0c7fb5770c7531e80c7179230c678d7c0c52257e0c41349c0c2e373e0c2246650c0820c50bf526350bde243f0bde11390bdc0e820bd3a10f0bd36efb0bc8f2e8
  | 6, 3 => 0x173a7eb31735155d170419d616ff860916fee0ac16b4c83a16afde9316af4405169343671673e043165fe77315f4532615e5e4df15a7229c15a1118c1598b279154abe5c1547a7ec15401e461532d453151614f51509f55514fa2f4e14ef6d5d14de6d0414d98e2414bc681a14b7466914abc546146d751b145aa1f01458fb211435616114313dd8140214ae13fdc26513e581fa13da381c13ce79ba13cc57db13c77afa13bdfd781377275b1375679c136c6a5d135f0e46135387fe1351d7fb134d2fb3133d97ff130e81c812f3181e12e1a01512c405f212bc980612a2c9fe128f2ce11260b45112483c3f123608d912306fd0121a8d471210df1811d71130
  | 6, 4 => 0x1b130ee71b0ef0051b0ac53d1afb959e1ae6bdf21ae6a9b31ae088751ad010b41aa6f51a1a9ce5a61a8df55c1a83b5891a787dd21a74ad3d1a720e0c1a6549e31a62c4691a5963931a58787e1a5498b01a54603f1a4d739c1a4a050f1a3db2c81a31a9191a2ed7f71a05d4441a02c93319fcdcbd19fc303919cec62c19c46cb719c1bad819a50bc1199bdf56197e6ec9196b3a7519592c14194651f3192a54c918f440f118eeca4e18c8f9be18bb7a531882748e187ba87f186912ff184a1d881845b2d31836fab6182df93518223338181b8b1218090e111801c43817fa5bd417da745217d4e50e17cafa6417b9864b17aad280176b1a41176629e417504842
  | 6, 5 => 0x2098a0e720976a3f20756dee206c411a204f284e2038078e2037d4602027163c201cd25f1fb93f411facb8561f9e12291f98cae31f8672b61f82e7161f7033c91f6d56951f6bdf391f6023bc1f46d8371f17085a1f1642061ef8134b1ee5d9171edc98511ed72a341ec0b0751ebb578f1e9c62e41e78d96c1e516d001e4d82081e2cc11c1e1b95bf1e0a5f821de671751ddab7b31db5a3fa1db20a241da884421d7bf64c1d53cbb41d2777031cd0dba81cb262e51c8306d21c7437ad1c73c89f1c7291891c48d4981c4442b31c353e581c26a4bf1bf470101bd883b61bbd70901bb76bd81baa62831b9b480d1b8af34b1b81cd471b6d95b71b5235001b21537c
  | 6, 6 => 0x26e3a98c26e19bf926909299261d111e25d550ac25cff82f25cf3be72574f636255ddb6c251e7d0d24f2227d24f0d301249a151224508b7a24487e43244582e72445765f242c9ec5242b7996242262bb23e9c98723e4002023e2980523dadf8a23cd840723a34c512388386c237988c12371b0c92319dfcd2312c33d2301f35422f97e8222f1508022eaee0e22cc3c7722bc7a4a22a4b1e52283835d2278b91d2269fc68225ca8ae2250913b224bc536224a02d2223807c621f5701421de4b0821cebffc21ceb0d721cb8d4021c3601121bfcfc521ba231321b6216221b3e40021a79a222183a19c2167cf022154470c2139348f210d230520ec007520db5084
  | 6, 7 => 0x2b7765592b4897c62b3dd03c2b33750c2b1847f42b13ed9b2b01aa0b2ae5a0362adf57cb2ad312412ac37c4c2ac1145c2abda4d32a94b5b12a8f026c2a8ce1d62a3e7b422a357e642a1e13e32a17a0932a0b91be29e43aaa29d4651329ce8d8629bf5843299cab74299aee1129997b7e2976bc8a297526ef297347f92947dff9293ff78e291d9294290ec5db28fe883828f9de4e28eb74ff28cf4df028bd821a28b930c128a18c102894427d286379642859432828543e852846b1d62842b0512809ad9e2802d1d127f4c1bd27ba97d4278e3e2127860df8276b19102750e167274709eb27421708272ff804272344952705a30e26ff6a2326efd9e426ed09f4
  | 6, 8 => 0x303905e83029c4c73024ab7430117f4f2ffc32442ff352832fd6748d2fbf177c2fb357da2f64f1df2f64e3912f6239142f3058612f22d3be2ef7819e2eea24e32edde7ab2ecb2d4e2eca6a882eb8a6112e9f13f72e9663b42e8b00b22e7cf7932e7b30842e54279d2e4829542e420dfe2e3ee75e2e15c4542e0b0d582df9a3e42de162242ddc104b2db5359c2d9fd0cb2d8b6c982d5a742a2d532f8b2d4f9df42d240ac12d08502e2cdeb0ac2cdde00d2ccb24ed2cc0eefc2cbd14d92ca6e08d2ca0dbd52c991fc92c5399fb2c4438fb2c29638b2c2393a52be53ef42bd896c22bd1d9282bd02def2bbcac362bbb15d22bb810c52ba742a72b959c742b85c7ea
  | 6, 9 => 0x35ad773a35a2d5933593237a358321713527df7d351e80ce3509e33d350961253500c66734d0ccde34cc26f834c44f8734b01af634a85e03349d836b3499f581348c7616344401ed343e1fcd3434db8e33ec86d533d6bde433b73849338ab390337bce433374fd1a3374502b33536c653333649a331e190f331424d132f67c0032bedf5232b9b67232acd74432731c7c32510655321321f33205e4bd31f4d5ad319fb57a3169ae3c315eddeb315a125c31568d0c314fa0bd3145bafd31402d1a3138984b311dcebd3102058430fe814d30c7fb1230b5a7a730b0ec9130ad014d30a66ce43089ca7b307a356130748fec305d61bf3050d7273042cb2d303e70de
  | 6, 10 => 0x3b818a513b76e4a33b7216c23b71d4df3b6bce423b6818073b64af123b576e793b28c1d23b034c3f3afde1e33adc66a73ad2bed03ab80dc43aad94143aad14853a94ae713a6d64dc3a547f923a4cd64f3a390e303a1ad8d53a08e48439fa7f0039f835d839ddfb4839cc30af39b8682739b33f6439afcd92395f67d4395285c739496808393b917b392d05343910adde390e6166390cd05738df7f4e38ac329b388caab03848cab4381224103810b5ce3805591237bd412d37a579413799a148378c489d37409180372683663712b4b136c63be936c434d336b25e0b36b08dcd36a2c26c3658a8b536474b6936407bef3631a2ec361783c235fa236635d0c07a
  | 6, 11 => 0x404e1013401bafd94011d0ed4005a8fa4000f4103ff59fd63fd8531a3fc757a83f84ea353f6736483f585c543f4a0a253f444ae63f42ac8c3f244e043f155dd73ef7cd9c3ef4a0a73ee302ef3ea982e43e977f013e9166553e8e33e93e72efb63e6ec0e43e567cc03e4273543e3daa7e3e390df13e26948b3e084d953dfb09883de4bb3e3de21dbd3db97ba43da13f273d903ec43d8289b63d6e2c573d58e9073d36563b3d35cc833d0ebc513cf201d13cc1f6363ca7f3e73ca180c23c98e3eb3c971ff33c88efb73c81ae473c752ac63c6da0a33c61a04e3c5b1d4e3c2aa4b33c0f779b3c08d0233bfd31913be49ca03bd74db13bc65ab83bb9ee623ba6b5dd
  | 6, 12 => 0x45165f0745140b8a450e92ac44f15e3244c1de514498653e44903e10447b358d44774d604475b6a544653e404444e22f443e8d7144363c40442d60b7441f0b154415fd264404bd6143f2075043e6981043daf33c43c9d3cc4391b9cc438880b24386f196438160874336c66943324c7a432eb005432dc993430718c442fc5ada42f06c9f42ed666042d065e642be05b7429238bd428e172442892577428496d3427ef6314277320a424fa5db4249d1a742473f8b424539e54220badd41ee0ce141dc02fe41d9506a41b760cb41909a5e41792011416ec69c4148314d411e559a40faef4c40cf1e2140ad272b40a7d96c4082a1a3407d5839405b7b4440594fc7
  | 6, 13 => 0x4b145d0e4b0a01de4aeed4c64abc2d084aaf27e44a9c29114a8c00084a6f9d344a671a064a37336b4a27b75a4a2496634a0fe32149f357ec4997de564997ddee4995e5154970cc8e496219d2494432ff491e492548f998d648dd25c248b576214893b203488e1e0d4877a1f4486acf4f48410dbe482dd17c4829ebc54826f5cd481d03c8480ea6f14801b42c47fc24ae47890c8847669837474218b2473cbb66472788b147141a5546b4251b46a41d8946a26d30469dec6a466c677146671f6b4665b174464c7b3d4642c8ea4625a08e46157bbd460f7705460cdb6a45e89c5645dc8d8145d2da7a45cfb2b645c9a95745bf42a245bb828f45448baa4517ee70
  | 6, 14 => 0x50fcd15350fc70ea50d38178508f5ce1506e7f2e5050a645503fa7425035399a502276164f9553574f8f0bea4f89214f4f80eefe4f79afc24f45f8dd4f2be3514f13b5634ee66cbe4ebabce84e9eec544e753fb24e40d8a14e32eab74e1fc6384e11a79c4dff0f6d4df0b5984dc76b034da4384e4d868cf94d81105f4d6193c34cf587654cef03354ceab44a4cd49bbc4cb46cdf4cb3cb8b4c9b2ce64c98f6d54c7d6d5f4c7768a74c6a6d394c5d40734c5188044c4079e34c2186e84c0f02fd4bfc730e4be560744bd7f7e54bd2f1294bb3b7914ba6bac14ba275fa4b9c3b594b8a6aaa4b832f6a4b56d4d94b544c1d4b50a0ad4b4df22b4b38b29b4b2ed99b
  | 6, 15 => 0x55e9414355e45c7355bb59ff55b7f95955a7d9e655818e655580c955556ff8b755659c3d5560bd5d555e0d525532f47f5526bfc95507063354eae4f154e1a9a154dfc56454db774d54b8435e549adc59549663d0547061935460e8b7545ee69b545da6735453a178543e2e245407ed0954070b6753f5799353f359d453e31fd353835dd453767504535a8c1f534b352b533ff65953351e9f53320c155329f937531e9afe52dc314052bfb3af52bc4f2c52b15e9c529ced27529ada14528b80115202ca4351effa2a51b26e1b51adec5a519e1344519149695184b15851829c7751757f4a517269a55171ec975142afcd51356abd511d11b75113558c510f251d
  | 6, 16 => 0x5b3c804a5b38b71b5b2a4b3a5b02e9a25aff5cf45afcd2005ae23bcb5adbc0d95ada76565ab09a955a8c2bac5a69964c5a6795f75a22a02159cec2aa597a62735968dc34595df4e5592e90a158f816ee58e0ef6a58def97b58be8c375896a4c25880dbd158727c85584d15a158181b4f5814ab3b58118ce657fd8a5257f2f2e757efe34557e5053057dd828757d54cb357d1977557c1858257b66df357b3b61357a8c74d57a8497457a800f857a065a5578c603c578aea255780ce7257739fe057733f935763d45f573913f7571d3a6956f64b6756f48d2756ea267d56d3635a56a295df566d06875662315b565a8670561dd83b5614a6075612d3bb56101bf2
  | 6, 17 => 0x6089d93360852ee76070ebc760693db0605ee91c605650ce6052a205604338f96026d5da600da1ef5ffd08785fdc301a5fb5d0f35f9de47a5f9594355f8491825f82c0565f7a2cb35f622bb15f4b6e855f3b19fb5f2f65605f2738e95f11df235f10b2e15f0506235ed4b1415ecbf8cd5ea60ef35e5e49815e597ac05e3ebe675e39395d5e15aea55e0f9ac35df55e6a5ddc3dc15dc9fd315dbe0bb95dacfec15d747a785d6620b95d498c765d37a0605d13240b5d0246d65cdb55185caf4e7f5cae4a125c9c64c35c84a5755c780d945c5f3d1c5c4e53fc5c48e3ed5c4410045c32f7ab5bf3f2be5bef080e5be879b25bd314e65bc69b995bb7e7ce5b5b18b5
  | 6, 18 => 0x66ca7d5866c42665664ca8b266415376661722af65fe5af165fc78d76580f8fb657fd3cd657ecc5b652c7bf364c87b3564bbeeda649e955a649e80a164828e59648261d8648030256467c4b16456e81a643bcb12643589ab642b657163f7f19063d312a9639ebe94638ef685638bcb0a638a0c1f634917dd633e846c633b8442633ac85a632357546304566563009aad62fe4fc862d138f562b26b82629aac9e62915d78628879106270339762657a4162630fda625fb249623d509b622ca7a36213571e61ff62d061f5c09961eb1db961d226a7619de88a6173da806123d41960f408db60e5074d60df8e6f60d17c1e60bb07c360b0f23060a17b5f609c853e
  | 6, 19 => 0x6c0db7136bfd04ac6bf371d96bf35fce6bf289fb6bef3c146bcd89a76bca2ef06baceb596b7d410a6b7cec296b6f1a7c6b62c7516b5a1d126b4bdbc06b4aab856b2d61ab6afe24f46af01f846aefc5f56ad909ea6acb8a7f6ab6f9576a95293a6a7128a16a7117196a6591e86a463b756a3c92a26a362d846a11d4646a0c89e869eb6c7269d0590d69cf3d8269be78d3699866c66970a4c86951cd9569361a1c68c8af7f68bd3f066886623a68759f9c68329e9f682cfb886827b21e6813567f67f52c0667ecf0ab67e0919967dec9e367d2b180678c05dc67542b2d672d01cc672bd94367243b1367219c706718a5846716144b6702b63966f6b30566ec15b6
  | 6, 20 => 0x710d5ba870fba5f170ee8ce470c5a01770be075c709d920b709a48e470865e2870565af17050732170491f2f703e0be8703596b6702733177026a4b670233bc17021fbd96fd5d1c06fc495596f93bac36f577bd06f559dba6f3327296f130c416f1137f36f0270236eff1ea26eef96c16ecf588d6eb614f86e8d63d46e889acc6e1c52b66dfce96c6df6530a6deb91e36ddefcc36dcb5d066dc4c5156db822146d9cfc3a6d8445f46d828dc86d7b1e896d6d03556d61a6996d36cfc46d13ab906cf46ebe6cee0d7a6ceb9a2d6ce311c76cbc84e36ca157cb6c92e4886c84a0df6c73ff6c6c67d6ae6c420b136c2814d66c21e01d6c2022896c1bc1516c13bb37
  | 6, 21 => 0x75dcd57775d546d075cd8f6675b1eb32758f58cc75583a767557fc177540f246753efa3075374a2f75347fec752f0a5f752a9aed74ff789474eeb32974da3c8874d18e8574bd32f274b8d28b74b2041f74a728e6748187bd74749242745e25707446ee657436c2fc742611977425c2f7740aacf07402fd7c7400abab73d77f5273ca22c473a8733e73a54848739c31ca7393cc0273774c1c73765706735ee8ef735d5bff7356f2477343265d7334067d7303bbe772df9ce372cddf6d72bbc5897266b21e7206e5e271fd9fc371f6c46271e6719671e117b571ccea3671cbdb0471ba3d06719b3353716e3ff17168181e7167d63b714717507135deb771218694
  | 6, 22 => 0x7adafec67ad601e67ab07c7e7aabc8917aa4d2617a68e2b57a4faff77a4ed0b27a4229387a29abbc7a0fba2a7a0f48517a0806a079dd126c79ae7bca79aaad7779a3825f7997e80c796f9388796a4a1e795ad85b795943e0794484f4793361d479284dd67923caef791a5d49790741327904eb2b78fd1a2078d660a878cea3c078c839e0785ab0c47855a138784909577839b6c677fae6e477f5531877db6c1e77d9f84377d4172477cafdef77c0b9cb77c0a98777b46d71777a736e77710aa777563bd377398d44770e328a7705cc3a76e5e8d476ccd83976c17a0076ac8b3b769a8fad76947d0e7671d8477654268e76244b0c7620d9db7615272a75e12d5a
  | 6, 23 => 0x802b35b67ff4e9427fe6bc2b7fa40e6c7f81e0dc7f720ac97f2e29e37f2ae5ef7f11b3e47ee4b9897ec7944e7eae1bf87e949ecd7e92fcda7e40aadd7e227b7f7e21f3c27df748e37df55b907ddcd5d47ddb7ec47dd631057dc640e87dba646d7d95eb8a7d94988b7d7c54857d630f2e7d62a7a17d567d567d5146ab7d3521fb7d31d4147d02ef0b7cf5af417cf4cfdc7ce331f27ce24c877c9cfee07c8c03867c61cc9e7c5490267c5439b27c521ee57c38ad257c382e607c1ba1ea7be615607bde9db27bd98f817ba3e8ac7ba0c6517ba069547b8a7b787b7f4d847b5e3e907b506fd77b34c34d7b186fc67b0c15be7b049eaf7aed0da57adf78847adb959e
  | 6, 24 => 0x856921868566f0d78556609f852d914d850f819484ec6d7984de057c84c5bcaa84c0ef4f84bae5a284b89fa484a4066984a180ef8488c19584864e07845c1ecf84319e2983ff3c1183f8ade183d75e8a83d343a3837afb38835da4d383471b6d834534f082fcd50682ed9a3b82e3574a82cc691e82bd117982bcccc082981ebc828b06478284d03b824d9c2b8249247e823cea45823124e482168d298204658181e25f9e81e1be4d81d8046e81d71fea81bcd756819f81f9818aa466818a2f98816a000e816493d98151f4be8143d521812df4048109d0dc810252a181003caf80e8b8fe80e13fa580db3d7a809d8221808289368072afbf805c80b18040fea7
  | 6, 25 => 0x8a2872cb8a0aa9428a05310a8a01a16c89fc35e589f7fbc789d7018889c0735d89bd03a789b67c0989aa93438997b6c88996a72c898c1286897c4ec68976d00d893dff188932a25c8926020a8916b7d08907668288e17f9c88c56a8188bd4e9f88a2fdef889245b988807502886df9358848643a8846df23883fabd0883566a1882c781188036d4d87fb2daf87dd27ad87a2f95b879ddb538795fb388761b03a8752edfc874ebf8b870f982e870c859686e76e8886e3004086b8da3f86b14e0f869b3f7086876f3186366ef0862573568619c52a860859438602c54d85ec493485e9184c85e8e89185a0bd70858d634885850d468579c6aa856f6557856af7ba
  | 6, 26 => 0x8ff261828fe649568fe50d338fdcf8848fcd28168f977ff88f940a9c8f8672588f850bf28f27155b8f21860d8effdaac8edc2cbf8ed5ab748ec841908ebfa1028eb098a68ea3d6e38e9915568e97a4ff8e7b60388e52a7078dd75d228dce9b868dcbe0b08db253fc8da1f6a78d9cd6c78d9b51e78d73380f8d6df2d98d6b8ae98d4e3f568d4d80988d40dfab8d3080278d2cfeff8d2024298d08c88f8cca56bc8c9311b58c77e49d8c6a2e838c3ae6ca8c322c8f8c2210848bead2528be4cc038bdc301b8bda5dcf8bd521648b8e425e8b84ab8c8b6f303a8b20be0a8af868e88aceb8458ab28af38aa9a98e8a9f60008a5cc5678a4701728a4366728a343b47
  | 6, 27 => 0x951f73b694e39bf694dd9d5394d87b9f94d83cf5949c774b946eb346946a4f0c94649014945a8b29945420e494455f0394308b6a942e04ef94246b8d9420c01b941b7209940a8d0d940488e993c8b2be939187459381bd9a934b6f3193412b549332b8b9932a2d0b9320cab1931cd630930476f792fb797c92fb398792d43b5492a65e7392847cb1926b8b70925650e192513f15923d985b92330727921b828691f0955a91d228fb91cbeb60918396a79178e50e916dcdb6914fc9709145f0ae9135630090d232c390ca746c90a9c5df909cc53a909c2ce99097ab0090806266907824a99050c644904fc08c902438f59001bed4900027518ffda6188ff4c972
  | 6, 28 => 0x9a661f6e99d9284c99cb42a799b11403999a9cbd99454893993f93ea993dc5af992db4d9991dd3fb9901af0398ff27d998fa57c198c223ce98ad1b6998aced7a98a08e68989ec6b29857edc79852912b98506819984f1d969838606a98367241981a15039812195e9807e41597d9b54d97c271aa97ba486297ad8bf2979f7eae9799b0bb9774e46f975251b39750f7ba97348d9e972f58b3972bb04c96e161c296bc75a696a6fb6a96a69ae99669057396644a7196610f809653a0bb965060d4963d6fc296185dde95f5831195dc025b95d1c9f995adef0295a07ec5958f6af295887804957ac23e95723192956fbe04955229c7953b45e19533d9e3952673b0
  | 6, 29 => 0x9f43a5539f399f979f1413379f0c3b679eb346b09ea3d7ca9e91d8b29e76ab9a9e72df0a9e5ddad39e5762d69e54fae69e25bdfa9e0de6089e01e5069de6a8149dc57b0a9db90ea69db35b619da222089d86dd349d52e1579d35794b9d27d37d9d0d29209d0893a99cf257509ce4288c9ccc3c139cb6d6749cb35b119c90a4c49c8bb0799c8416309c79f4809c6b4ba29c5c5c439c3392339c2876279c1eb17c9c1aa1189c06557a9bed8c929be1daf39bc529e79bb01c539b93198b9b8a61f49b85fe729b7f4a399b76f6269b56a9289b4bca619b22b9449b1999889afbaa239aec63529abbed729aae3c939a9695b79a8494db9a8126c59a7582839a6a54b5
  | 6, 30 => 0xa4c4559aa4c2fa4ba4b97d01a4ae90ada498836ea4977c21a473f9b2a44d6ddca4470ef7a4332996a426be25a41c28b6a4161404a3fc78caa3ee8a18a3dc10a3a3d62116a3bdab51a3ae2370a3332d5aa31b0680a2f61766a2e3e7eca2b313d5a29f797da28b6fd5a2869209a262550ba230961aa22f60c2a2209275a220363ba1f50e6fa1ed2319a1d697bda19ae9d0a19aaeeda1920888a1876c51a16c3686a1517137a145a79aa13a1d49a11f9084a11365d4a0f7fdf7a0ebc566a0eb3b88a0eb3b20a0e8ff4da0e71615a0ddbbb9a0b02b82a0977373a088bb9fa07541eda02712c2a018a2e49faf69ae9fa14ee39f74bc289f53b5e99f5092c09f48979b
  | 6, 31 => 0xa9878b53a96fda97a9415dc4a91e7c5ba91d25eca90e732da90c4062a8c52d0da8b42ac1a8b1332ea89312e3a892be35a882ff55a8549e0aa846e56ba83bc1b0a82bfa95a82ba097a8202c1ea81638a2a80a1133a8076183a805e379a801b30ca7ff8f19a7fe29d8a7f8382aa7eccc30a7e86e84a7be4e76a7ba3eb9a76c880aa750faada750fa6da7402bfda72e2f5fa6f535a7a6e903fea6ded06ca6d883c8a6c57291a6bc0dc9a6b44ec7a6b296d1a6a73267a6696139a654e57da6257e60a617fd35a5f46b66a5d072b3a5c2a7c7a5bf7563a5be277ea5a745dfa589ca69a5687c44a543fb26a541ae18a541848ca4fcdd8ea4edf8e6a4e60e66a4d65e63
  | 6, 32 => 0xaedb63fdaeb9f213aeb77e85aeb5846bae962dd4ae873f70ae704d31ae34e137ae09cb05add6f87aad9ccb0ead9adac9ad9546d3ad7ecabaad7e9473ad73114aad54fc4fad137b6bacf24c17acd4eb97aca56b71ac8e6261ac8bf524ac85df33ac7eca75ac56c1b2ac515e29ac4bdad4ac401925ac2eb177ac22d016ac1e24faac1b431bac14c882ac122feeabfa26f0abf98d2dabbf3d5babb64e6eaba8b76eab96fe9aab8006afab64cf30ab53c4b2ab4b6ddaab40c42bab19e97cab0ddaa7aaf71750aab27730aa8db12faa848fd7aa6e983faa5474a7aa542d11aa51a413aa464eddaa2d4474aa1d87cdaa110ec4aa0e7879a9fa882ca9e897d6a9968b66
  | 6, 33 => 0xb4774603b46a9230b45afe82b4505e97b43423d3b422b0f6b4218f70b407183cb40686c5b3efc1f5b3e08c40b3dad92ab3d2fd2bb3c8e746b37fd439b37bc1bdb363b8e9b32fd1f0b318d0bfb2d69316b2cb17efb2ca0451b2bbf311b2a3a9bab2a397e8b27d4669b278f906b2516f57b23ae134b2213450b1f06f6ab1e609fbb1baf451b1afdf56b1a8b5cdb17ce0a2b1717a88b169a0c1b164e5ecb1541a90b14f3b3db1232200b11c7d80b104dc88b10212e1b0b497b9b081edd3b06fc466b05ee0eeb04d57d4b0306cc9b02b86ecb001872daffd8334afb8c4d0afb8186eaf9cb6adaf9b6434af8a52bfaf8058f0af7a2840aeff1c2daeeb5503aede5934
  | 6, 34 => 0xb932b118b9151094b9146cf9b912fa03b8f02ad8b8dcd071b8b4edc8b87913a6b876860bb859688eb843a17cb83c4765b82b3fe2b81012cab7fea5c9b7f046b8b7e63746b7dd3665b7db40bab7d273fbb7c2b786b7a9e9b2b79f8e82b79f2357b79cbb67b792fcc1b792a8d7b784616ab751b9acb74a6235b73e557ab734660eb732ede3b6d03a33b6c9c7b9b6b996e1b6aa3491b6a80914b69c810cb674d20ab6522288b651ec41b626eda6b625d094b61dc206b6089c1ab5ff1cd7b5fb4cdfb5f7cdbdb59fcc54b581f36bb56b9880b569fa58b548be64b5464ad6b53f10cab52c96beb5234b8ab5005bf3b4faf66db4de78dcb4dada0cb4d30745b4bdf235
  | 6, 35 => 0xbecbe1cebea909b0be8bbba7be7e781cbe78a512be6381e4be5d603ebe5b31f0be56136bbe2defa8be2b87b8be12e7e0bdf12f0bbde62241bdc60a32bd7f3676bd7bdb4ebd733fecbd63e937bd4c104fbd42e0e6bd04b318bcefc264bce4ab4dbcde0249bcd9969abcc168acbcbc36e3bcaa8a54bca4ed06bc83d33abc26c126bc24632fbc190d2bbc0fc686bbf1f28cbbd0492fbbbadc57bb9344f7bb69a65dbb0b2d6dbafa7ec1baf63e73bae253b7baceb032bace8f4ebac2f024bab2167bbaa0503aba811947ba57b397ba4c0f55ba2ed696ba2ab198ba05fa9ab9f6c2c1b9dfe51ab9daee76b9d5aae3b9c6c625b9902437b98a0a69b982e7bfb97c82e0
  | 6, 36 => 0xc44398a1c42381c1c414161ec40dafefc3f2b588c3e012bcc3da31d1c3d08adcc3943823c38f7ddac38d19b7c38d12cec3611445c345e72dc3305857c320f7ddc31f4212c313b43dc2eecc21c2de4be7c2d9df67c2bf8b37c2994f53c2894c86c238e1ddc21eaac7c2163a1bc2125477c20c91fdc1faf547c1e6f73dc1dc6d72c1b25c66c18fefd4c1838231c18152fbc13068fdc114f6e9c0ebc3f8c0c82de0c0bda2e7c0b3f5c6c085ecb8c0734fb0c06d1445c05b8c46c02b3da5c0294b54c01c0cb1c004a3c2bffa1685bfe661cdbfe2e99fbfd67135bfd4606dbfbf85dbbf98d492bf8058babf56658dbf452da0bf1e5134bef7a065bee70427becef096
  | 6, 37 => 0xc94543b5c93f3e2bc917ea96c914afdfc90d9a38c8f982c7c8f69c32c8e4772ec8bc95dac8b797bec8a74d9ec8a5e75ac895956dc85013f4c84d3bc3c849636fc842ad08c841ea16c8331584c824bfbec8124e82c807c373c7fe6240c7eccc91c7bf64b5c7a180bdc791691ac78bd524c775590bc7689abcc763b952c762af4ec7464abac733d069c6a527a6c69df9a2c69b7882c6644f4ec62d303cc611d16cc5ea0871c5e6a6bcc5e40ca4c5d05ce5c5cba86ec5c83f0ac5a3ae04c5a10eb9c59744e6c5626eb0c53eef15c53d8c08c53ba72cc51a87f8c4efad0fc4d7508bc4c485b8c4c25fe2c4a4b80ec49cbcfbc49b647ac49a228cc4695477c45c15c8
  | 6, 38 => 0xcec1e1d5ceb30203cea68137cea30211ce74a57dce676742ce5cafe9ce59296cce51b5a5ce4d370dce49f4c9ce489ea8ce46da03ce3e9c92ce240600ce14d634cdf52212cdc2df21cdbdb488cdb94333cda75362cd8a7836cd7d40f2cd6970b2cd6708c2cd65d1e1cd5ae4c2cd4112c9cd3fb7aaccfebbf7ccdc9b1bcc80fe59cc52e996cc33711ecc1faa9ecc1e5397cc16a5f7cc10de62cbb182a2cb9b172ccb7df5d8cb716e96cb5f2527cb56f506cb2a5184cb17515ecac45e73cabf1ae0cab24621caafa204caac5fc0caa52767ca60772fca49d362ca0c403bc9cc12fdc9cab4bac9c317a0c9bf24a8c9b9d195c981a1adc97a2e23c96d1838c965f56f
  | 6, 39 => 0xd37ae575d2ef5d91d2eb1e10d2e46544d2cfec73d2c61a31d2b8348cd2ad1fe8d2930a06d266d411d25cd115d24de838d24569e3d232d5b6d21f5aa0d2116e06d20ac5e0d1eadacfd1e22b2cd1c838b4d1c19b09d19a0d4ed192e7add1893728d18640c2d17462e7d13f8310d11a347cd0ff53e2d0fd9281d0d89fb3d0d157b6d0c2a4cdd0bf5ec2d0b02532d0a75ff9d0a61bdcd0941477d07bf8abd06a5315d00a5710cff45cc6cfe35524cfe0bd01cfd41006cfd1388fcfce53a7cfc0bdb8cfbe221dcfa1353dcf99e309cf99acc2cf996857cf7af00acf73437fcf6cc942cf4cbd80cf46d03bcf43218acf20ab4ecf0cd2a7cf057e36cf054fc3cec9b3ec
  | 6, 40 => 0xd9b22eaed975dc3dd975ad84d96bb6ced9530fb2d94d0915d92f80cdd8eb9d66d8e6953cd8cb5068d8bda17ad85f4aa4d8537c37d82c47b8d7dcb092d7d13fa4d7c2ee4fd7a900cdd7a6bacdd798ac4ed7945bd9d78bd81ad77f9044d77e92e8d770e831d76ddc88d733c09ad714e24cd712da76d707a15fd70574bbd6fb4169d6eb8a2cd6db399ed6c891d9d6b34f7ad6b1af07d68abdacd6618b76d64c7399d62ed7edd628af5ad6287913d621c2a9d600b056d5c7386bd5710815d558803dd547ff67d5199fced507c10ad50592d0d4af6e71d4a9da88d478edd7d4423f42d420e3e7d412120ed3df60b8d3bc4d02d3ae3228d3a11fead3922140d38d051e
  | 6, 41 => 0xde2f4ae6de1cd909ddfd62dfddccbb59ddb8521addb68c4bdd8f6551dd86ee5edd60eb97dd5822a9dd53887add15581edd12c392dd091a9bdcfdfee0dcfc7bdedcf4c96cdcea9e1edcdb3feadcd55dcfdcc7ae90dcc7a2cddcba30b7dcabc094dc8d77f3dc70fa62dc4d143edc219fe8dc0f871cdc07ea83dbed0874dbe10fd4dbdb78dedbb410f6dba790addb97fcc7db79ec3edb763adbdb702769db657eb1db522701db51547ddb4c0b13db414ac4db3994f7db13722cdb0017c5dafb6957daf3dce2dad10b93dace586adab582fadaad04adda87dbb5da7a1ebeda6eeecbda5f1659da4abc94da270f2ed9f8bd70d9e55a38d9df6eb4d9d977f0d9d82d6d
  | 6, 42 => 0xe24e84f9e2393b59e2354b11e2286f82e2261d02e1fe51c4e1f8f26de1e31ecfe1e2cd2fe1dfbda2e1ccd6d3e1b02299e196c3a4e190cff6e18a0881e16b8699e15947abe14cef10e14a81d3e12a5ebae12328bbe1221578e10fead8e0eea4f1e0ed3e26e0ec02eae0eb83bbe0dc44c2e0cc0659e0bec6dee0b819dce0a7921ae09fd21de06e05bbe053340ae03d62e4e030e0aee020d30ae00c4bece0074f0cdf9c1541df789432df50591cdf4e8ae1df2b0703df139509df0fed0bdf0f9110defe4631def9a2b6def4de06dee5f34bdee43b32dee15d4bdede920fdebb51e1deaec489de9dbac0de89143fde64a094de5a4849de49259cde3a8a9ade348b6f
  | 6, 43 => 0xe7ee5e9fe7edacb3e7ea8010e7cb4b19e7b08ef1e7a4706ae785b604e7827e65e767d2b7e7623669e73055b6e70b32a6e6e8e713e6c2765ee6b5e2ece68341e4e67b5c91e6630795e6506356e610f9a2e608eb82e6058bd5e6052e4ae5efe1c4e5a9c9c7e5955035e584d742e54e83b7e54bdee2e532ced6e52e5115e51d6d9de4ea139be4de95fbe4cfdb9ce49a1c49e49214fee449f886e448df6ee435b728e432f9a3e42db610e41a4f2ae406db61e3fc6b4be3bda8dce3b9a5f1e3a8c459e3a302b8e39ec96ce363a689e36264dde34654cee32707bae3077e2be2fe00a9e2f0ff60e2e3fe9ae2b06c39e29c75abe2837d4be26fdc25e25ccc7ce25c7060
  | 6, 44 => 0xee57a0ebee333cbbee0eef0aee075b1fee03d179edccf864edcc9347edc0ae58edbecdcceda3a0b4ed8222bded737a77ecf4f036ece948faecbd7b82ec9100aaec8bda41ec677a34ec578d68ec224d2aec19ac9cec16c0f4ec12837aec0abb47ec06e3c7ebfce229ebee974eebe987c2eb9a460ceb9708d0eb8fab93eb793cd3eb5e0fbbeb405759ead51acceab65a6cea9aeb45ea95a7b2ea57d429ea4a45c2ea40d8a4ea2a252fea18b252ea1013e5ea0c8c9dea05e76fe9d3e17ee9bee8a2e9bb5d02e9b4c065e9b4b06ee96edfb8e9475e4de943f28ce93ed79de8eb3cb1e8d00f99e8b56b6be8821c4be8819c0ce87f6763e8457dafe8125897e80aa401
  | 6, 45 => 0xf4051e9bf3fd437bf3f81f52f3f0ee28f3e770a6f3b8b91ff37132a9f365579cf354282df33ed84bf337f4f6f336f3b3f322a839f3229b36f30886dcf2fc0b25f2e8ba7ff2ce23edf2cc3d2cf2baf216f25ca006f241f685f237a8edf2015edef1fec061f1eff7b3f1ebed43f1b97ca0f1b5ad54f189421af17ac392f13bc6f2f1201ff4f11e9fd9f11a11e5f1116b80f10ee3d9f0c055baf0b9db06f0b5dab6f09d89fff09bb9d0f0762106f03bc6c5f0204a37f01f3dabeff96f88eff95d08efaa40b3ef72843cef6d0483ef59bff1ef53a478ef4a8f38ef1d5d0deedb09dbeeb30e14eea96a11eea3818fee9ffc48ee9fcee0ee8cbe39ee82b5e5ee63ef82
  | 6, 46 => 0xf9840672f95a9edff94bdf2ef9289e59f90b860df906e46df905b447f8dac983f8c3769ef885d502f87fd4adf87cbc57f8766b57f86f2601f86aae08f84cda6ef84ba666f835c41df83118ebf82b7830f826bdbbf8265290f812dd0cf802624df7fd9f15f7e59e44f7d8e8e5f782b382f7665bf7f753d51ff721e280f71d06d6f6f995def6f30a2ff6e17f55f6d951c1f6d1ce3bf69f542df6891439f6883bd9f67e0070f6723346f670e915f65e1d08f650db1cf5f2c7b9f5a971cff57e7fabf570c51ff5467891f5336883f52ba0f4f51a4ecaf4fbf238f4f98a48f4f10f1ff4e5db48f4a915dcf49e7ab3f47d9263f452d333f44f7aa9f447f1f5f416fc4a
  | 6, 47 => 0xfee05112fed83ef1fed4d303febb98c6feb51ee1fe80af31fe705b92fe5e6f02fe52269afe3d76a9fe34d881fe2be0fafe2abab7fe0f6afbfe0a371cfda1a749fd9febcffd50ea31fd31b98dfcfb5a7dfcdfa76dfcda8cebfccec7c2fcaa9e5afca63195fc8a108efc3ac6fdfc2a3ab4fbe88a88fbe009cdfbddde87fbcfd930fbcb3dccfb6b3818fb69e634fb4fd5fcfb305389fb1f86a4faf983e2fae3cc77faabf00cfa9e206bfa8ee994fa8c0fccfa8a66e5fa76e6cafa629f43fa5a9e1afa5035fbfa4df55efa33c36bfa2bc86ffa1f5afcfa1a215ffa1933f9fa098a1bf9f87a7af9ef529bf9d66c4ff9c9b485f9bc177af9ae49f9f99d597df995dd3a
  | 6, 48 => 0xffe67015ffc0b616ffafebdfff919c87ff243cabff206946fee57fb1
  | 7, 0 => 0x1bd883b61bb76bd819ba1ec419898e1c19756bba18e4d82f18ab88ae17e3da931720d1bf16cbddfb16b4c83a166f1c2e160fcc4615aafbc614f99a1c14de6d0414b23fdf14abc546140214ae137fdc2e12c405f212a80b8812a2c9fe1255020712388476117b9b0a11722359112d08c51095e27e0ffda3820fdb77810f4215a10f37dd2f0f1082c50dff79080d8a78630d066b980cda648a0ca19b180c13fdad0bf0396e0bca58cb0ba2fd160acd1ce409e86dfb09dfeacd097385df084d2848080c82ca06fa6a96069e79f606779f470639a97605eddccc058847cc0585ac31057ad9f905616d1d05427a1e0534535603eda5ec030151790144182d008b727d
  | 7, 1 => 0x384fac783815205b380f406737ba67653752c90a37397a4e3645a90036255c0235fb084335d42d9434a7db26342dd780337bce433321440532dabc3132b0e355321432e1316976a1315275c3312d15c830e710b83059e93d30521c54303e70de2fb6dcaf2f9f757d2f60ded22f3d66202ece6e812eaeba5f2e016b932db05b7e2d7d106b2d6462aa2d2846762d183feb2ca0dbd52c66de412c267a9e2ba0e59d2ac37c4c2ac1145c29116a51287d5e912835f8ce282fd1562823b51a27ff330126e19bf92616333a246b0ba3242e517f2318160b21de4b0821bbc37821b62162212ac2e4209ca4e01f8672b61f5500e11f337dd01db20a241cb071271c8c6d13
  | 7, 2 => 0x5752861455d9e04755c9319b55ae3e4a5580c95554ce01505494817d53e95e6253e31fd35224739151eabfb351dc9fc3514af9c250cb257850ae33c7506e7f2e502e92735014fdb04ff9332d4f66dc0f4f45f8dd4e9c2b0e4e78ab734d81105f4cc7101d4caa10e14c7768a74b82ce114ae581bd4a08bc2349b9123c49ad0c0e4970cc8e4942554648f8b064489a59ed47fb747d47971c9c470ecbff460f770545812a0a456c5a9345512d7b44ecac6d44dfc19e44653e40443e8d7143aa6ef042be05b740c3c81340a89afb406189c53fe1c5723f144ed93eeadb903ea6faaa3d6e2c573c6da0a33c62f9e53b576e793aad9414399bc38338ac329b38551ee1
  | 7, 3 => 0x7855a13877af344e77a410a97788e391762305587620d9db759fbe6d74126c6673d43186726164867234d19e71ef27c971d89de471bd70cc7121869470aa25dc6e5434c46d6cc8776d13ab906cee0d7a6ce534486ce0611a6ccdcd166bf371d96bca2ef06b6a5fa76b4aab856b2fc32c6ab994f26a92ba436a6fe81768f4ceb268cf3d36680be3aa67cd6ed166e558d166c97f406651548f643bcb12638866ec637a6c0263675adf626ee82d62674b94624070e56199633c60e5074d60d0de4360568c80603106125ec168625e850c2e5cd99eb85c83587a5b9782435af420615ad8f3495a6022245929e4ca58bf552d58808c99583c4bcf58310c38578aea25
  | 7, 4 => 0x94d83cf594891ce4946612fe93e75aab92f78934928010ea9263eed7920c23b391982b67907824a990253ae58f6d2d8d8ebfa1028eb098a68db76d598d9cd6c78d4355498a37eba78a2872cb8a25308789f567b68945e2098932a25c89202c73888d80a68872538e87659d58870a39e186db63a786b488f8855cdd6b84db3f7784b7bfdc84546d548387b1bc837dbab68355181c832394b582a57ae6820e1937819395d9816ad54981607a198112a543804e88cc7ffebd7f7fec20777fe9b84c7fa40e6c7f3856a27df175d97dd631057d912c127c62342f7c3a39737c1933297b86ccb67b0c15be7a58c20d7a2ae742794e7baa78f553a77868fb9f7857196b
  | 7, 5 => 0xafab1719aeeb5503aee8949faecc753fae962dd4ae223ad8adb9fa1cad01e400acaba055ac6dc0fdac662464ac6219c1ac3f49b5ab087c5aab028499aa738359aa585641aa0e7879a86fb020a8640d78a848e060a82e3c32a7be4e76a6c6be5fa6c673b7a617fd35a568b28ba53a3b43a4f920a9a4ddf391a3f167cea3a686d7a38c974ea37fac28a30461a0a2db35a4a1d54127a19eedc9a16a22aba088bb9f9fa9b1759e01e5069db35b619da81bad9d84e4199befbffb9bc5e5059b6bd24e9b0231099adb565a9a099c7099f2ef8598cdbe3e98cbe07998c5d9dc983672419774e46f9727f45997097d9296ac9161964cb5f7963188df9587ce599560f3aa
  | 7, 6 => 0xd3975d0cd3887c6dd37ae575d34df61bd344bad9d0d157b6d048b0d9cfc0bdb8cf924670cf0cd2a7cef53eedcec1e1d5cea5639bcb56f506caa52767ca55b684c96dc6d1c94947aec8a932b8c8a5e75ac8331584c6cab062c660f9f5c6174aa0c5a0ab27c532dce7c400a038c3f1ca22c2e989f0c1e0c77ebfeb6912bfbf85dbbf5f40dcbf0eb150bdcaf761bda4b1c1bd1a7810bcaa8a54bc6664cebbd776b4bbbc499cbbacd8dab9e02942b9c6c625b942854cb8b5244fb88456d4b83c4765b7f960b1b7a9e9b2b79f8e82b751b9acb6cca5e6b6522288b623ab40b56b9880b51efb52b4b73b2ab4931f91b37837a0b3515cf1b2ce1606b0b497b9b0165ac6
  | 7, 7 => 0xed5a32ebed2fdec6eccb0e46ec8120f5ec4c3155ec224d2aec19ac9ceba23452eb9f369feb5e0fbbea5d9077e9b74c09e990715ae9475e4de8d5bbe9e7827e65e772f5bbe69c076fe57737f9e469a3c8e412e5d9e366e958e36264dde35cd0e7e3477942e34654cee2e6acbbe2354b11e1e2cd2fe14790c3dfe511e1df3c9290df321008df1b7ab2df16e2f0df0f4657df0398c0dee86ba8dee4b000de5a4849de30f886dc9e6a1edc466ec9dc175a6adbed0874dbe19e49db51547ddb303c9fda8bdfaeda56ce15d975ad84d8de0600d7c2ee4fd7662388d6b34f7ad6825908d628af5ad61b42b8d5fa3812d4fed372d491179fd4683e24d42c471fd3ae3228
  | 7, 8 => 0xffba396cff8aa1b4ff78601fff45136cfe6d716efe68c6bdfe0a371cfdcf4d87fd811e5cfcfb5a7dfc9b85adfb6b3818fb1f86a4fae0e8cefa30de8bfa0b22b5f9289e59f8a5d5fbf7ccf55ef763b84bf75d2e2ff6af1dfef69f542df670dce5f5aa73b3f3adac55f34f8eabf2cc3d2cf2ac3561f2328739f1ebed43f07ad64bf01f3dabf004eaafefae6121ee8098a7ee03d179
  | 8, 0 => 0xec19ac9cdb303c9fd37ae575a2db35a47f3856a22c66de4114f99a1c0bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x424c120200010842040031084204002000e204002400420400400c9202002344020000414c920200000801030030480204000000000200000000030000002103000000610000404c920200048c92020000006103003148020200400c9201000000000000000021000031402202000000a103000008510000300802040031484204000000a10000304c0204d524040301000000000100344802010010484204
  | 1 => 0x2440620400314c42040030484204001400a204000180e202003040a202000080a202000004010100000061010020006202002404120200000c9101000180e2040003006204002440220400344402040000000004001040a204000308020400400c5204001048020100020062040034041204001200e20400400c920400324802020030480201000300820400048c1202002000620400434402040000040100
  | 2 => 0x2000a202001000a2020043005204003040a2040021480202001040e20400040c920400000c110100204c120200200022010000080101000080620400424062040020002204000100e2040021006204001344c20400210022040020006201002000e20100104c1202000000e1010040085202000180a202000280e204003140a202000180a2040000806202000400a20400000c0104001200620400420c1202
  | 3 => 0x1040220400000851030024040201003440a2020001802204003040620200020022040001404204002040620400214c1202001040a202003140e2040000084101002148420200028022040010440204000440a202002040a202000080e2020000002104004008d2040000002101002140e204000080a204002040e202002000e202000080e20400214022040032406202002100e204003040e2040034002204
  | 4 => 0x610400420c520400000c410400000c11020034404204003400620400104802040032480201004004d2040010404204000380a204000000a101000280e2020004406202003240e204000308420400000061020000008101003100220400000841040000004101002140a20200044062040032406204000380220400420c1204002140e202000340c2040034480202003240220200420c12010004006204
  | 5 => 0x21406204000400e2040021080202002404120400410c120200314802040030408204000000e1040020402204003248520200214062020024006202000008010400240022020032402204000004810100314802010032481202000200e204002040e20400040c52040020406202003140620400000c5102002140220200104082040010006202000300a2040002004204003040620400344062020030402204
  | 6 => 0x14002202000000c1040000080102000000a10200000c1104000100a204003100a204003040c2040000040104003048520200120022040003806204003140220400304812020002806204000108020400310802040002006201003000620400104062020034406204000200220100000c91020010406204003140a204004304120400010062040031006204002000a2010031406202003240a2020000008103
  | 7 => 0x410c92020030480202003244020200414c12020030402202001400a202001040e2020000048104000004d10400000091040000008104002048020200104402020000081102000004c10400304842020000085102000008d104000000a1040000004104000400a2020000002102000000e10200000851040000005104000008110400000c910400000c51040000084102000004110400000411020024440202
  | 8 => 0x401020004006202001000e2040014002204001000e2020030441202002100620200304402020020402202001400e20400344022020010006204003248420200244062020021002202003244120200000491040010402202000000d104002100e202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x283c100c0580416050a04c24110803c1c0d00830180b050201208038180a04018080200
  | 4, 1 => 0x984824010e02c1616048242a1b0182016140d02416190c05c0e100182c2e150b8582a0b
  | 4, 2 => 0x40082e230b85c440c1080416130c80c180f0b84810200602024130a07c3c1d078142408
  | 4, 3 => 0x4030240c
  | 5, 0 => 0x10a4602f170b4582b11830342a040202820090a43828048144e0d1302c0a250a0482624
  | 5, 1 => 0x1f0308441200fc7c3d06030183c090ec740c0a0e872381b8d82435040bc6833190c45e0b
  | 5, 2 => 0x229385e4d10130284b1b03094490a9001844119208e0c1f8301044221188a44218306a01
  | 5, 3 => 0x2c020ae241802c105618808660c0a02ca82f2a8ec58540914c4623028eca45128030944f
  | 5, 4 => 0xa978040c2e8141630060b010082e08c120c0816ca808090307e48061681005228801e59
  | 5, 5 => 0x1d080ce66080cc183606188ca2f061901847319882a610415818600a030044029058be3a
  | 5, 6 => 0x208548e33368c088061e030880c061b0166b19854166a348e488220602cd0150608ca823
  | 5, 7 => 0xa98820631018c10760a0cc5e50061d418740a1cc2472189c4e0450d1bc9c0c370301822
  | 5, 8 => 0x2e014aa143e040f67a06010f23c3c09c380c039dcc6080604018150a82c100c188148820
  | 5, 9 => 0x603ca8432c05106064102102800604c342219804fe222f154b67e1f02c7e083e8707e2d
  | 5, 10 => 0xaa210e86091bc80084282c7e4320098280b4202ca02f0410c743a0a8d4664606194247b
  | 5, 11 => 0x10051163a1e229022020110a4300a83016652022402520a0c42a861601ccc23060c05e0b
  | 5, 12 => 0x2030108f090811c613d18c7e29061951a3705848c60b32830165811a0c180d418f1180c
  | 5, 13 => 0xaa480c7a0e0a02e2218830180b488d0180c280bccc7306068166606030c45031a40c47b
  | 5, 14 => 0x18830700c178bc2e3406020d03c498cce4934785018201f830e0171897c60150a24c2639
  | 5, 15 => 0x2a01410220d1e80e64028810e97271882a3a270c046554b08c181c060152a8f4982d280f
  | 5, 16 => 0x2880000b040302420061f4100c32a793a544e0fd362d4d26418121798c6c980e0a03814
  | 5, 17 => 0x2a854184e041887e080e258284c0a895383317854cc550a898342a4fa5416153e1f01053
  | 5, 18 => 0x47a0c10200a8b0ca15060c07c7041830be2f0e0fd260c05948e4312298c244e50a8094a0
  | 5, 19 => 0x10030186a188541662179e946080d9c0c60b2807c7633061c014a240814aa93060d12631
  | 5, 20 => 0x605418a652948180c1d02c8a0b1ba510e0433030164706290469b092386a12100301814
  | 5, 21 => 0x148300e4e558a4f84d5502c0a0b0425866253102c58485485058140603150244329d2615
  | 5, 22 => 0x110d0d4b0112bc24ae161795a0c040cc083e350b1580b0598c0c0841ab0180c1d898c41a
  | 5, 23 => 0x611410ad3d0182a331f0387e0b188f0247a25198d0270d0544e152920c6250591a018b1
  | 5, 24 => 0xd2cc580c0603c042a36a3c2a27282cc7e07060fc2a55090801861061b4da54368402a43
  | 5, 25 => 0x102cc6084983004b4040f0183e060bc5e39060e44095378bc72051f9309c8802198b030
  | 5, 26 => 0x6051262c020545eb52a0542a1c05a4c623f310bca0ab2e954248c568c4443f14958be0c
  | 5, 27 => 0x798862342c2e018793c030166c0b2dc8e0b0603012145b01c4e20058204040411c00e50
  | 5, 28 => 0x60301637238e01805219b4f8053f27ccc2f31008da04008f0182239830cc6a060555655
  | 5, 29 => 0x1d0e40a0c3d0544c0c23aec38310910ce2053dae8ca0b328090c0c0aae526484189c2a0b
  | 5, 30 => 0x198f8c43a2807086380620c200c2a81460b231254da0c24030da3e5eaf072812e9f81014
  | 5, 31 => 0x188d40835560f1021418830181c05a105e3d060e57c0c5e158922211030682c06049362f
  | 5, 32 => 0x5824180f060b40a0c0625418070a81488140e05410714e08d76be05908b00c282784687
  | 5, 33 => 0x6900aa15600997e05269a8fc621e02c1065031c87e085c0ece449058301614179884e87
  | 5, 34 => 0xa02c2470039e81850350b0103b010fc7c14138302043341981848010148a121182c68b2
  | 5, 35 => 0x14830280c0483018310a03c8008020510e6d1b820184011820a43a18939282742030c47d
  | 5, 36 => 0x3908882292183ca4c1058302a080582c2ab31a048aa3a1a88c387e1a8ec2614458f0180c
  | 5, 37 => 0x328547e7a129c8160c409990409041c90e3f100d4940806258800c238b07e2f240311e05
  | 5, 38 => 0x60880e102988052c361054181502030f43a0a970180c0a2947c3f1f898168b06080087a
  | 5, 39 => 0x21830182219af5889c2727002050401c9c0b340104c521889ca40c111145e651f830660c
  | 5, 40 => 0xa098604e0a8082431250309a47151cc40376385c7e0c0b9618c231202d048201208acc5
  | 5, 41 => 0x6504c4c58058302015160f11809079200a6564b24b0400602c1a08593204089270e07837
  | 5, 42 => 0x4d81562933d0800e332a23ca84706048aa29189e8240c4fa4c8a0b558085e7a188214a0c
  | 5, 43 => 0x160540aaa028d8660c4e14126383908080232cacc2e142609c18cb03afc88051b8dca02c
  | 5, 44 => 0x9335043c0a0bce43c02830705806030e43c66030dc9c4102c0831138986270090f9660c
  | 5, 45 => 0x60fc0e341980816043e23c080c0402c5e290a82cc41206008081c110a45214670f8e440
  | 5, 46 => 0x9e8107a098703499061f4406810308a843059945e54220a418124e15468bc07831043a
  | 5, 47 => 0x1e1e1a03c04250101517b3cf4050e0a0f60c0602c1e702c890240b19a44080c1f01486ad
  | 5, 48 => 0x31830f238451940c272a0e1321113988181204070187a40ad4de2938849043e029a87e20
  | 5, 49 => 0xa870281322114444a20898120832821068806020580c59009020c28010ca12168a55aa2
  | 5, 50 => 0xe8542e0c241380a0113938240c039b418141d994083b11281a20c0a88c6c620a0306a14
  | 5, 51 => 0x319601881110fda418241ec90a71f0e8289b0a848f4583c8216078060bc3c0c1d840183b
  | 5, 52 => 0x551147e050582cc40f030fc526a1e10c3839698306e54219b4001c0b12016550d05424a5
  | 5, 53 => 0x6148180f328317814059947e0c0a8805e63080dc1882280302039101b4384301069922f
  | 5, 54 => 0x29164186f06054623f32870180b06140188b2626c2c4d3808018541b1390cd41f09c2462
  | 5, 55 => 0x1026c684e059a4184e188805e122c099640c470ec528c0904cd03b4e048765534030180c
  | 5, 56 => 0x70f890164f0502ad70a08dac2914a44180c090f416d524020403119ac404750a1406e13
  | 5, 57 => 0x60202a1516094520c27360c4171c0f02404040ec740c3802062144105d260b06120427a
  | 5, 58 => 0x4000c40b06b642aa5152180a77080fc2a0c189dc2a730605c1e3403a78124e1a8dc8e34
  | 5, 59 => 0xc27324deda
  | 6, 0 => 0x6db8138026f830840559809bc8f0437462dd47829b8b8178bcd8c924814d00b2936cc60c
  | 6, 1 => 0x72841c8c90138cd8156d831c4120ab753a02598e91e0c398091e0c7119592e164a7018b8
  | 6, 2 => 0x5c0a5189f063a4e6e873b74042f1f8d0d80b73274187a6b8480414061b0188f17868d8d7
  | 6, 3 => 0x4a030280c010cc189c74bb5b80234b70188f4f808180c23bb1d60c7303088e87527c460c
  | 6, 4 => 0x5c35dc4b8199b166ed0603074b821371b6b8363703e0c0827c5e3f178311e0c01051da0c
  | 6, 5 => 0x38d1d00b058109c0477a0cc60222008e04277324ca484fb70281d47a3c7c2f6e0500494
  | 6, 6 => 0x513bd3e9c752a1920c1d01404ef17a65e08c6f230180c0605418e918ae084ea648bc2a0c
  | 6, 7 => 0x1b8d4680c08054888f06014040c17814d89d010bc288c04030aa9f6ba3dc2e8013241802
  | 6, 8 => 0xa3a5386a47808624a4eb99702f72955c20b4a031aeed4f83028e301160280c0423ddec9
  | 6, 9 => 0x4fae1c802063a966ed061b11ee60abb5b8ed710bccc9c59ba838e3360482ae34f955cc0c
  | 6, 10 => 0x6e29dd29c1ba7004b8010d1e4b806161521446030aaf10624d1edd47831b80c64a71b80c
  | 6, 11 => 0x21025668f59809c89d061505e0b178bc18e24fa3dd04264830740c0103018db463cd9215
  | 6, 12 => 0x250e0280c1b824469a111b0189c090dc2ab84f8804e6a7a8542a34062313a0c24881e8b3
  | 6, 13 => 0x3635c0af6061b05e313e055da9f05830001501050180c0123d28e3552e05e024fb24040c
  | 6, 14 => 0x2c370102f7508dba6c010bc100c0a83094941b80828f52a8302a050a389ee2f5c2301802
  | 6, 15 => 0x47a711862092e13873061a85e020636cd8b331881f09f5c0bde49f7a3bc18f264a719202
  | 6, 16 => 0x47b25ca6c02855501c0aa3c2a936083192dd4783024140583016127d831f4f964808843e
  | 6, 17 => 0x460301812590bd7015719b0180f6c855c615060bc840c4e128169c0a23d1e9c72b90d8b3
  | 6, 18 => 0xa02c2a3740008c86c59a75180c0127c5eef461a016db64aa138b3319b018b86e3bcea15
  | 6, 19 => 0x779b00a547135db8ed0a05428e347ba828b817b24748f4f82ce08f752e0185047809da4a
  | 6, 20 => 0x62753eb80a3d45e2f410556c0c0627010317a8bc88b30abf0182f06058f8ec47855ae14
  | 6, 21 => 0x6480828dc49a3c5e156e0bc2adc060dc040c0103004294e049fa0c042e018150627c7865
  | 6, 22 => 0x6d9c87e0c1782c182f59bf93e2f1f9b192dc4e830d81517ba02a430639018586dba53a0b
  | 6, 23 => 0x6e0311e0c06021ae0c06271c8f20627c68377291004025d23de4ed4323c180c31398eeb3
  | 6, 24 => 0x648e118024f9a9180c0602d700c360bc189c363b42a7073031ba2f092e11edc3d390d865
  | 6, 25 => 0x4e1b028d71a23c04b847bc9d4b801050682e4e385668c76384d40b36b85382f5c3a8180c
  | 6, 26 => 0x718e5e48c64b787ad7062cc24026e02018056da4c04b86ea3c448f5c030849f7527cd40c
  | 6, 27 => 0x7691c2494060bc0a9f0584cfcea72a7d3a0c7a1b0460c4e1f13e494fa71a4080a82c26ff
  | 6, 28 => 0x635dd20c499613ec96ea3c043847c005e021788c18e306030180206324180f6da3cd4e2
  | 6, 29 => 0x64b8c180c0aa71500c0104d70ec0327d700c350bcaac973851c68c0583018e674030840f
  | 6, 30 => 0x1f830b48f2103004453627c1e9102832029c4fb5d386c36370280c47b70186c7698c5eed
  | 6, 31 => 0x72831ca30063a93e4a05a3dd23747854ccb817a3138e32a9b4d46c41031d21447830aa15
  | 6, 32 => 0x7524d3902060dc04f20936c90dc17a75706c0103024b82835c2ae97480970053e0c418c9
  | 6, 33 => 0x18ba5b8140138c249c4e9a804204f85010e136379b6390a271c29f06325d00c160491802
  | 6, 34 => 0x1b8308eb8253a8186c0640cd48f148f0aa0c013a804c959b91c80c06031c0dc5983010dc
  | 6, 35 => 0x17831702635009f0150127c408f64831182f4fb6cb0b3010517014352751e0c708bc18d7
  | 6, 36 => 0x1f031d49c369605ee509054043317bb51e0c73050280c062cc2a9f061b02a125c030180c
  | 6, 37 => 0xa1b42a0206235c2e2398545e354e030284204831d070753a5d415363ec680c06031ea9c
  | 6, 38 => 0x64ae1b80c730e8160217b70662f06055c88f74acdd4b376ba42aa8728bdb65c17b9016b3
  | 6, 39 => 0x36031c62f062e0042f1f031c82f4e3b0729f06100e4085c0bd669c6db7018e24fb702af4
  | 6, 40 => 0x2ab71da9f36bd4e66c0101d5002040213a6c3623c180446021660206031b88f06371c8dc
  | 6, 41 => 0x2c270188f4e830180201030849f582711e2f0ab959a0c63a7c280206030186c47831388f
  | 6, 42 => 0x4623c6e020a84828e217831188f46008180c1c809706a64b25130472ae016146e3a1da9c
  | 6, 43 => 0x77821ec356e855426c0123c043717acc040c2504028ed010301834368bd669c1602c04b3
  | 6, 44 => 0x4641404c906009380c47bb53a15610313a142a82d706c70914d822361f01861062e1d405
  | 6, 45 => 0x73274aa9c71848aab177831d80206160049f0aa2c76e418009ba9f17ba9c802750091839
  | 6, 46 => 0x5c3a5e69f0141950b80ab753e3a063bd70144f9c810274632c5e150a8dc40025c1fc182f
  | 6, 47 => 0x60bdb86c0623d3edc4fbbd70b3119d07e3464920161447b71e40c4f8311812060301805
  | 6, 48 => 0x6e274d89f0c0142a0c36270cac909009b86a0619dc402061e950023d0305eef46048aa9f
  | 6, 49 => 0x7202d280c4602c5e0b4603018ed7107138064f8e5c88f59ba86eb31bb95d4584facdd414
  | 6, 50 => 0x61b0186c79274a0db7500970344e3a8248c5c394040c178cdb86e6ba30949c5c2702a0c
  | 6, 51 => 0x6e0545e02061501805790547082540300a9c060302a1506030d8f54fba02a2f36030e60c
  | 6, 52 => 0x7b5db82f06008180c76821ba0b36014d802188311ee317845700c72bd438e917851cc8f
  | 6, 53 => 0x6054180c1b830180b063705e9f0103004dc0123c0a150103018b87180878154a2e0440c
  | 6, 54 => 0xa3a0d8b883acc18db711e9d29f59814047347a71d2120423dde9f01015d40c0ab71502f
  | 6, 55 => 0x60bcca12012745eb50a821182f46031b6dd118fc18e9751b13a0c4e030702f76324180c
  | 6, 56 => 0x6030aa146d8bdae427082118e179a95b80b06030240c2aa3d70ea1a850c49c6e391d058
  | 6, 57 => 0x61617108360e5f0053627c18e97502018ed753b5de9c6e1296615360dc2a8f0638c5812
  | 6, 58 => 0x36a71d208061b1d29f06371d22f6e1c8c41a7335ddab35c0f00a2684830d80c0620818dd
  | 6, 59 => 0x13bb0189f778bc5220063a0a00c738542aa00936cd8146e3b4160c7200804c9798099238
  | 6, 60 => 0x64a3c184206388685459a3dc8051c830d49d04031509f6e0305edc56030281285271b88f
  | 6, 61 => 0x3602c7c0c4e3b53ee27636caa9c060553e0206030d8e20602c040c060301e8c6e030f4c9
  | 6, 62 => 0x790302a14060306e9f0127c2a0c7310d66d30abb418157685424442a8211e0c71831da2f
  | 6, 63 => 0x6031deec75379d8ef478511e6a062fdda7379071929459b70608c040147e155c2e00445
  | 6, 64 => 0x2915484c94e325e405809b1c6dd059e93eb847ae068020600918e564855d40c748c1d20c
  | 6, 65 => 0x31ae1ca9d6e031b80c060bd92547542d1c0947b9004826dae01812138093ee246031c6db
  | 6, 66 => 0x35380f40c5c389c49c012cd280c060bdb66c4e27c240c54031380c77ba41809748302a9c
  | 6, 67 => 0x5c056120c3605170ed742082ae55c1b0d808012cc188f5c12818b301051920246030aa15
  | 6, 68 => 0x7483028ea4f8ccaa0c751cc16dc710546a025c051386c6e11d38934ea70d8b81a0bc289f
  | 6, 69 => 0x17989acdd4f82c1802748085e0c1102d3ee5010bde40c0a8bd702f06055d412012791838
  | 6, 70 => 0x350bc5e08253246e47860305e0274b5e129f01375040c742482a3b7a37076dc0ab6dba8f
  | 6, 71 => 0x17830844807b88902f7211418b8063a82a077aba5d07e799385eea024046c0c0a9b13872
  | 6, 72 => 0x3627c68e171831cc9f543241e8f4e2a0160c17831ca55751b1d29f0618db80206031b60c
  | 6, 73 => 0x605192b84e0bc040c06149182f36021cc2f01324b06c39a75c002768302815463709214
  | 6, 74 => 0x4603176b30a10928b30a3841e9c5e04018021c0dd3ebe5a020040c06374280c6e384d4dc
  | 6, 75 => 0x21009de506482dbae40583010ea4eba858e6750202a9f4a3a9709f6e9613ec9570087e0c
  | 6, 76 => 0x6d831d29f76954043f4e3a004156e809b83b710dcc6b81a03086f20a3a9d20b0105418b8
  | 6, 77 => 0xa855d0154e161d26c790082add6e23d98b3110bdd2141b831ea3301030628c060bc180c
  | 6, 78 => 0xa0b192dc062713e0c5c02c4ef80602084ea29271d434751b1de6c06120283c6e0300ae6
  | 6, 79 => 0x178311edc0a129708f061b170436e020f4ed4f831e4140a8142ac917ae1d20c1ba74186c
  | 6, 80 => 0x77324180208030106c593a9281206371d29c733902a13710209c423600970b3178301812
  | 6, 81 => 0xa0505edd478ec1847768711ec94fb6d92b80603012dd4f854040806324a8ed098e02a8c
  | 6, 82 => 0x179b0180c01031386c5c055c86084accaa0c4603104f2649091e02060bdc8dc06119929d
  | 6, 83 => 0x47809700c75155920c4f8bc0402463a5aeea74ba4d0b30a0c4189d3604d88b8063805e0c
  | 6, 84 => 0x58545e584f809ec9d0604df0081fae192024603018e8353b4a0d7013751e0c012cca80c
  | 6, 85 => 0x632484144fb25c8ed748091e2f7337138fe1cae018080101d3e8c06124184a06055384e
  | 6, 86 => 0x6325702f1a03018146e0ec5e9f70831920c39425da9f0ab9074050aba9288202b800a9f
  | 6, 87 => 0x59b70d4e95c394aadc1a2cc1012753a5e6e24e02d7044060bcaa447083084c93527cd89c
  | 6, 88 => 0x61b0d8b86e0edd814599b028b32c1c0286c0618966db17b88044505921ba0c1f8dd92dd
  | 6, 89 => 0x63a4102f0623cd86c46031f00c05a7dca0c063c8289d0a994180c54231d4730a3a53e30
  | 6, 90 => 0x7aae0186c0aa30040c44274d80c0832570c96da3c125847830901476c3418734f8505e0c
  | 6, 91 => 0xab6e1e3a02830849f6e32418150a9545ef54e439d2dc71030ca850a39170081a02c18c8
  | 6, 92 => 0x9324044476ba91410648a4d8147402cb01574aa0189c059501815708bc18f2179a1bae9
  | 6, 93 => 0x60d4182f479b0180205a7cbc9d201cd1edd463b13e2319a7d1e0c060146e550a8d9cee4
  | 6, 94 => 0x36031d0c159ba9181421a3138f2063a804490112019100605404586e1b1b88f728301814
  | 6, 95 => 0x35009daef22bbd9e144fae1929f2127c2a8f013c91e0c748505e15060547f12040505f11
  | 6, 96 => 0x18c04025c27150a8
  | 7, 0 => 0x743c8040c54051de2f0a8553814178311ee317bc9502f77c4c2ab3010545e2f1783018e5
  | 7, 1 => 0x47a3c5e157127c2af20a8302a8c17b905e0c360093e150a831da2f0a0bc182f648091eb8
  | 7, 2 => 0x540bc5eef47854d8151783004020a831c62f061082ae56eae1c615708bc5e15010082a9c
  | 7, 3 => 0x543242af20a855dab34e0bc040206055d0d770b95e49d063991e1517856262f17a7c2a0c
  | 7, 4 => 0x360bc2ae30a371188f5c0bc180206030182f0136c189c5c0302a2f060bd3815010305e6c
  | 7, 5 => 0xa85418024fb95de020a831c20c4e0bc2a15060545e14010085e0c0a0551ee1060508415
  | 7, 6 => 0xa8545eed010bc1802740bc18150a854d80c178302a2f4e0545ee2063985ed76e009e402
  | 7, 7 => 0x1031660c17ae0180c0638418dc7303138ea64854d88f178bc2a02178bd3e154e0bc2a6c
  | 7, 8 => 0x17831b80c0127c18dd750bd7002178502ae4060bc28dc0135c2a150a808842f748545edc
  | 7, 9 => 0x100970ea6e8082a9c4e00804026e0082a150aba404150605418c9460305e2f0a8540402
  | 7, 10 => 0x720bc182f178bdd42f17854d815178545e9d7503192156e055d21506008042f728302a15
  | 7, 11 => 0x1785428156e0542ad701031ba2f060bdb66c063a404ed0637004144f855d415740305ee9
  | 7, 12 => 0x64a745e2f0a8542a420600992dc0a8542a0c4e8bd70026eba82a0c0644c18c917b745e2f
  | 7, 13 => 0x708085e2f6e83192ea0ab705e156d85570e30a8bc18ea17a70181589b88180217ba8189f
  | 7, 14 => 0x3623c1913178302a020639150e617bbc2a1517b245e020627c040c751082a0c178bdc82f
  | 7, 15 => 0xaaa1de15060082a0c5c0305ec9178bdc40201032262f060313e15010540402598bc2a8f
  | 7, 16 => 0x10542a2f06030180c0a8082a2f17ba1c614713a82a150a83118150600818c947a75ae0c
  | 7, 17 => 0xe60ab6db615
  | 8, 0 => 0x150a8bc5e2f0a8bc2a15
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 155 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 155 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144))))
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
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1300 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 1296 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1300 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split z5_608 (range_split z5_624 z5_640)))))) (range_split (range_split (range_split (range_split (range_split z5_656 z5_672) (range_split z5_688 (range_split z5_704 z5_720))) (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800)))) (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 (range_split z5_864 z5_880))) (range_split (range_split z5_896 z5_912) (range_split z5_928 (range_split z5_944 z5_960))))) (range_split (range_split (range_split (range_split z5_976 z5_992) (range_split z5_1008 (range_split z5_1024 z5_1040))) (range_split (range_split z5_1056 z5_1072) (range_split z5_1088 (range_split z5_1104 z5_1120)))) (range_split (range_split (range_split z5_1136 z5_1152) (range_split z5_1168 (range_split z5_1184 z5_1200))) (range_split (range_split z5_1216 (range_split z5_1232 z5_1248)) (range_split z5_1264 (range_split z5_1280 z5_1296)))))))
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
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1639 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1632 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1639 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)))))) (range_split (range_split (range_split (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008)))) (range_split (range_split (range_split z6_1024 (range_split z6_1040 z6_1056)) (range_split z6_1072 (range_split z6_1088 z6_1104))) (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 z6_1216))))) (range_split (range_split (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312))) (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424)))) (range_split (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split z6_1488 (range_split z6_1504 z6_1520))) (range_split (range_split z6_1536 (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632)))))))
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 364 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 364 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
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

def isoMv_61 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_61 : Lower dom_61 roots_61 goal_61 10 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (18446687779399194035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 13]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130659__k11_aux

theorem PEqualNP.Outside.V_meta_130659__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779399194035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779399194035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130659__k11_aux.upper, PEqualNP.Outside.V_meta_130659__k11_aux.lower⟩
