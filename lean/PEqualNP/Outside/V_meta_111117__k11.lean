import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111117__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfff0fff0f000f0000000000000000000fff0fff0f000f0000000000000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ff000000ffff000000000000ffffff00ff000000ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffff8888cccc0000ffff000000000000ffff8888cccc0000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0cccc0000ffff000000000000fffff0f0cccc0000ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00ffcc0000ffff000000000000ffffff00ffcc0000ffff000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ff00f000ffff000000000000fffffff0ff00f000ffff000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff8fff8f000f0000000000000000000fff8fff8f000f0000000000000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff8f8cccc0000ffff000000000000fffff8f8cccc0000ffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff88ffcc0000ffff000000000000ffffff88ffcc0000ffff000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffccf000ffff000000000000fffffff0ffccf000ffff000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff8ffccf000ffff000000000000fffffff8ffccf000ffff000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(12, 76), (36, 100), (40, 104), (44, 108), (68, 76), (68, 100), (72, 76), (72, 104), (96, 100), (96, 104)]
def r1sG : List Nat := [12, 36, 40, 44, 68, 68, 72, 72, 96, 96]
def r2sG : List Nat := [76, 100, 104, 108, 76, 100, 76, 104, 100, 104]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [79458512430156]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 48), (24, 56), (24, 88), (32, 48), (40, 56), (40, 104), (72, 88), (72, 104), (80, 88), (80, 112), (96, 104), (96, 112)]
def r1sG : List Nat := [16, 24, 24, 32, 40, 40, 72, 72, 80, 80, 96, 96]
def r2sG : List Nat := [48, 56, 88, 48, 56, 104, 88, 104, 88, 112, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [44084759124016]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb5c0c152
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10001000100010001000100010001008080808080808080000000000000004040404000000000404040400000002020000020200000202000002020001000100010001000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf6fc0c383070c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f6fe4ebbb5f5e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (32, 48), (33, 49), (34, 50), (35, 51), (35, 99), (66, 82), (67, 83), (67, 99), (80, 82), (80, 112), (81, 83), (81, 113), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114)]
def r1sG : List Nat := [16, 17, 18, 18, 19, 19, 32, 33, 34, 35, 35, 66, 67, 67, 80, 80, 81, 81, 96, 97, 97, 98, 98]
def r2sG : List Nat := [48, 49, 50, 82, 51, 83, 48, 49, 50, 51, 99, 82, 83, 99, 82, 112, 83, 113, 112, 99, 113, 99, 114]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38565641933360, 73749477142610]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb810534c
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000cf000f000f000f0000000000000000f000f00000000000f000f00000000f0000000f0000000f0000000f0000a000a000a000a000a000a000a000ac000c000c000c0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x301f9e7ff800f80f800f00fcd9b59603800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34bf9e7ffc28fd4faf5f6ffdd9b59697c28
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(16, 48), (18, 50), (18, 82), (20, 52), (22, 54), (22, 86), (32, 48), (34, 50), (36, 52), (36, 100), (38, 54), (38, 102), (66, 82), (68, 100), (70, 86), (70, 102), (80, 82), (80, 112), (84, 86), (84, 116), (96, 100), (96, 112), (98, 102), (98, 114)]
def r1sG : List Nat := [16, 18, 18, 20, 22, 22, 32, 34, 36, 36, 38, 38, 66, 68, 70, 70, 80, 80, 84, 84, 96, 96, 98, 98]
def r2sG : List Nat := [48, 50, 82, 52, 54, 86, 48, 50, 52, 100, 54, 102, 82, 100, 86, 102, 82, 112, 86, 116, 100, 112, 102, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [41877112115760, 77129397186660, 77060947325010]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00f003f0cef38c0dcb6fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaafdbaf55ff5cef38c5dcb6fffa24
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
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

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(16, 48), (18, 50), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (32, 48), (34, 50), (40, 56), (40, 104), (42, 58), (42, 106), (66, 82), (72, 88), (72, 104), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [16, 18, 18, 24, 24, 26, 26, 32, 34, 40, 40, 42, 42, 66, 72, 72, 74, 74, 80, 80, 80, 96, 96, 98, 98]
def r2sG : List Nat := [48, 50, 82, 56, 88, 58, 90, 48, 50, 56, 104, 58, 106, 82, 88, 104, 90, 106, 82, 88, 112, 104, 112, 106, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [46292405867056, 108071315058792, 107864520142930, 88280408805976, 81544690675816, 44084792807984]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x683be5b2
  | 5, 0 => 0xfa1e16aea7ce9e4495745bd494313c4089219d1864925a5d24ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a080a080a080a080a080a080a090101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400028002800280028002800280028002805040504050405040000000000000000
  | 0, 1 => 0x5000500050005000000000000000000a0a0a0a080808080a0a0a0a0808080800000001414141400000000141414140000000000000002828282828282828000505000005050000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3264c5b32145216a45932165316845327145326545
  | 6, 0, 0 => 0x321645
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc1ffbf60ce59bf8430fffe000f00fc007001fc07bcf183e000
  | 0, 1 => 0x3c000f19ff307f81fc003fffe3ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7ffbf61ce59aa8430ffff454f94fd5d75affd57bcf1aff454
  | 0, 1 => 0xabd450fbdff78358150001756a29400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbb9f7d0
  | 5, 0 => 0xc2a576ec53eefe433175902120cea5fc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (16, 48), (20, 52), (24, 56), (24, 88), (28, 60), (28, 92), (32, 48), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (68, 76), (68, 100), (72, 76), (72, 88), (72, 104), (80, 88), (80, 112), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [12, 16, 20, 24, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 68, 68, 72, 72, 72, 80, 80, 84, 84, 96, 96, 96]
def r2sG : List Nat := [76, 48, 52, 56, 88, 60, 92, 48, 52, 100, 56, 104, 60, 108, 76, 100, 76, 88, 104, 88, 112, 92, 116, 100, 104, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [79527231906892, 48499985504304, 92548430049380]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a883076ed6946ba641eb89528
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888c40044004400440044004400440044000220022002200220022002200220023111111100000000111111110000000088880000888800008888000088880004040404040404040404040404040404222222222222222200000000000000011001100110011000000000000000000
  | 0, 1 => 0x111111110000000011111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x362815743625432515432105
  | 6, 0, 0 => 0x436215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc073c79fe30e1b803f801e001f860f365fff0000070000
  | 0, 1 => 0x7fc07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x56b92f7c79b420e1bd4bfae9e857f8e1f365fffa9452f6851
  | 0, 1 => 0x2b4051
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 1
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x32711044
  | 5, 0 => 0xe4e4511db2968124b01a8540965ff8fb0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc100
  | 5, 0 => 0x100010000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 98, 99), (0xcccc0000cccc0000cccc0000cccc, 97, 99)] (by decide +kernel) (by decide +kernel) low_108

namespace S_119
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (32, 48), (33, 49), (34, 50), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (66, 82), (67, 83), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 117), (96, 100), (96, 112), (97, 99), (97, 101), (97, 113), (98, 99), (98, 102), (98, 114)]
def r1sG : List Nat := [16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 32, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 66, 67, 67, 68, 69, 70, 70, 71, 71, 80, 80, 81, 81, 84, 84, 85, 85, 96, 96, 97, 97, 97, 98, 98, 98]
def r2sG : List Nat := [48, 49, 50, 82, 51, 83, 52, 53, 54, 86, 55, 87, 48, 49, 50, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 82, 83, 99, 100, 101, 86, 102, 87, 103, 82, 112, 83, 113, 86, 116, 87, 117, 100, 112, 99, 101, 113, 99, 102, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [42980935488048, 93765064929362, 106959003210339, 107851584647250, 41877128827696, 38565708194864, 78233220558948]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdc6dbde7
  | 6, 0 => 0xeda32f29d3ddc970b6e2ddb3a42f7bfe64980b295b711ee34c026c32
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc008800cc008800cc008800cc0088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffcc00cc00cc00cc0000000000000000ff00f000ff00f000ff00f000ff00f00000ff000000ff000000ff000000ffff00aa00ff00aa00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x3276d06c43276643260b64a37606427690648327064326506
  | 7, 0, 0 => 0x4327606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000f3f873cf073332d99acb21fff0c078c30ffc0001fff00000ff000003ffc03c3f1fe0fc00000c36063cf3fffffe000000
  | 0, 1 => 0xffff8003ffc000001ffffffe000f3800000003fff1fe0fffff00fffffc00073ff2d99afff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe455f3f873cf0f3332d99acb21baa0c078c30ffeaab9fff5d792ff51aabfffd27c3f1fe0fc0a455d3e873cf3ffffff550a28
  | 0, 1 => 0x555180028a0000000aaf5d7e455f3d0428a36ffff7feffff6d00ae5540002fbff6fbbffff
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
  | 5, 0 => 0x6a38076b
  | 6, 0 => 0xfee325e5f4c54830e1bfe3c08a70078a66c2c4d15baae8d31c990bba1b195de414650098
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x50100
  | 6, 0 => 0x40000000010000000004000080001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 98, 99)] (by decide +kernel) (by decide +kernel) low_122

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (16, 48), (18, 50), (18, 82), (20, 52), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 50), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (66, 82), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [12, 14, 16, 18, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 66, 68, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74, 80, 80, 80, 84, 84, 84, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [76, 78, 48, 50, 82, 52, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 50, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 82, 76, 100, 78, 86, 102, 76, 88, 104, 78, 90, 106, 82, 88, 112, 86, 92, 116, 100, 104, 112, 102, 106, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [81666159174732, 77095441281106, 50707632248880, 39944376963632, 77163891142756]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 41
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xad3cd7938bd2d4272cbbb106
  | 6, 0 => 0xfac886a2f77c9c79f6298d17ede55015e30af11ce28b4b38e20582fbdcf93408d53f521ed26592aecfcc128cbf1ea4f5abe7c392a90c8a9da79d81689c47d3459406effe9354fe3a8e2ce43a88224fa48625ac9772eecb346d8128256be17097653b719e5de930955a0c8e935204903b442820143fbeb21a37c11af034882fc72f2285752d59dd0c24ddc689233de51b16aba0df139df4ce10cc2e1b0474f4880114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad8994c4b9451aafb03a38ade52d549f0900429ea5623e8afe4f4e77c76deb63fab46e635d6ed14900c2cb3960d27e34e3af231007ca6d
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955554141555541400000000000000002a802a802a802a80000000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555554455440000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaa00015554000155540001555400015556aaaaaaaa22222222aaaaaaaa222222200000000555555550000000055555555aaaaaaaaaaaaaaaa000000000000000155555555555555555555555400000002aaaaaaa80000000000000000000000055555555444444440000000000000000
  | 0, 2 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaa004400440044004400440044004400462222222222222222aaaaaaaaaaaaaaad555505055555050555550505555505000aa00aa00aa00aa00aa00aa00aa00aa00000000444444440000000044444446aaaaaaa800000002aaa80000000000050505050505050505555555555555555
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000155555555551155115555555555115512aaaaaaaa222222222222222222222220000050500000505000005050000050500aa00aa00aa00aa000000000000000155555401555554015555540155555402aa22aa22aa22aa2000000000000000055445544554455445544554455445544
  | 0, 4 => 0x155555555555400015555555555540002aaaaaaaaaaaaaaaaa802a802a802a8055555555550055005555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c120551031c615440c20405
  | 6, 0, 0 => 0xc11d330b65c40c11cb60811ce30b63c4503087610308158b65440c204b61140c72c563c40c11d3610308148b60d10811cb63c40811ce640f10308761011ce2c5634308130b61030812c862830811c96
  | 6, 0, 1 => 0x3440c12c561030472db63c40d808163c30811cc634450308b611a0d804b60c11cc2c563440c14cb61030812d965cf103047634408138b61140d808b650308730b63c40c11c5654f103081611808138b6
  | 6, 0, 2 => 0x7840c204b610308174b61140c74cb60d808130b61030872c664040c21cb63cd103081610308770b61011d338b6
  | 7, 0, 0 => 0x40811ce2da21030811cb71030811cc2dcf1030811cb71030811cb25c03440c204b61038420472de01030811cb70040d80812d800c204730b611f0c20472dc46830811cb700f1030811d801030472c562840c20472dc01140c21cb6
  | 7, 0, 1 => 0x1030474cb6
  | 8, 0, 0 => 0x1030811cb6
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
  | 0, 0 => 0xe00e39cccb33680fc0f80000000000fc000000003f00003fff000003f0000003fff0003f03fc0ff0303803ef0f3c38ff03fe40000000
  | 0, 1 => 0xfffffffff03ffffff0003fc0e39ffff33680ffffc000ffffffffff00000003fffffffff0000fc000000000003f038e40000000
  | 0, 2 => 0xfc0fffffffc7fc01800d0024e00e39fffffffc0fc0fbc3cfffffff03f00fc03f00fc7180003325fc0000000000000e00fbfffffff
  | 0, 3 => 0xffffff0003fff3f03fe7fffffdbfc0e39cccb336bf03f043c30000fff03f000000000fff03fc0ffffe00ff900000003803fe7ff2ffdb
  | 0, 4 => 0x3ffc003ffffffcffffffff03fc0ff03f03fffff03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe09e39cccb336adfdbfe828aa93492fcaaa02a80ff92493fff556c93f491555ffff124bf2bfc0ff0327827ef0f3c38ffffffeaa8aa93
  | 0, 1 => 0x555d55b1b02dbaaa80003fedf3dffff77f806db6c000aa93ffffffaaa2aa4fffffffffffffffe4924aaa00003fb7cf6aa88892
  | 0, 2 => 0x492fcaff5ffdbc59001000d0024e09e39dddf77fadfdbffd7fffffb6d03500fc03f00483080002201fe4924fffd55b09e09fbd7ff5ef
  | 0, 3 => 0xffffffffffffffffffffffffffffedf3deeeb33692024002800000b6d03500a002436fff6ffd7ffffe9bffbaa82aa4fa6ffefff2ffdb
  | 0, 4 => 0x3fff6d7ffffffcffffffffa3fe4ffdbfbbfffff6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 5 => 5
  | 6 => 62
  | 7 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdf77782bbbe4bf234a8771cf4625387742da0c3c
  | 6, 0 => 0xfdfd1678f8bc6304f7f4fd23f14685faf0d81135f0a615cdee5d262bea44ecbde399ed5fe0d02338df64ab5bd6936ff5d3864eabce9bf512c6f37fa8bde94532b9965a73b6213bcdb2630033affe837baf7eb4a8ae5a0ed7adb1ba19aab263cfa65c3156a419e3219d9a779796a15373941b81308eac80a88d5c9d228894dcf87cb03c9e7bebb8af78a8109f721a0e6b712011f870e476ec6c4bc8626806fd8b6554d61062e1810155b4e5c347d0e34d3ffaa2fb3da75be6365b989035b0a3a6321fc6b12ded25b22cc3c1982c5bddb228dd5a3c2208855820b6c2f51c041e2e17564313154a00fa14e06d240bd32a630794ed70055a1b15
  | 7, 0 => 0xffa47019d37497c9ce630649ce5d6c26c9dcc0d1be7047f6a95904f9a6db6515a2731a4e9eb586be9629d1cc91edaff88ed503768a8e20287d931250743552236b3ea21160b05f565f44859747cb630845cf79b544996c48407e18383b20f4e1313480692faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000000350104808000000000000001
  | 6, 0 => 0x400018400000508000012102000000000000000c000000180000003000a0204000000080009080000c1102000a02000000000c0020881000811000001c200000000040000001800061020001c2040020440000000000000a102000000020000000000030800000e100000000000000000400090800000e100
  | 6, 1 => 0x908100000001000a02000000000c000308000000001000a0204000000040000001000c11020000000400048400000000000081100000a0200001044080003080000000010000000000018408000000180000003000142000003840800050810000a102001022000000000c000708000000000
  | 7, 0 => 0x8000000000000002000000000000000c000000180000000000000020000000800000008000000000000004000000080000001000000030000000000000000000000100000002000000000000000400000000000000000000000000000000000001800000020000000000000008000000000000000
  | 7, 1 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 50), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (66, 82), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [12, 13, 14, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 97, 97, 97, 97, 98, 98, 98, 98]
def r2sG : List Nat := [76, 77, 78, 79, 48, 49, 50, 82, 51, 83, 52, 53, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 50, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 82, 83, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 100, 104, 112, 99, 101, 105, 113, 99, 102, 106, 114]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [106958835698788, 78199263080530, 108118845632594, 41048200139312, 80631055279180, 50707648697136, 93660876910692, 106975948131432, 82665760632936, 51811387335732, 81666142463308, 82597309591634, 93781807483992, 106976181891171, 93765064929362, 50707581588272, 93782261912152, 78199264653394, 47396229239344, 78267714121827, 82769965769804]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 151
  | 7 => 950
  | 8 => 494
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef3067f08ee48cdb079d6a45
  | 6, 0 => 0x6941764b674df7806021796a601dfd165f3d528a5de668db5c34ead85b5bddee594311d455f35ad754a6831d52da1f8e51c871dc50bd70df4f4ce0e04cf296e64cc416bc480f9dc2459642d44067eae4402dbfbd3ecdc31e3d0870a43b1286133a3792363a1ec8db391f5e663701c37136f6b4e235b7360134b645c4324a02a83142d32430da24182fdecf212eed10042e861d9b29a47855293d0a2a2839668026d288af24d2b3922450544220c2d5691ff19ae71f8dc9211e344ad11d18334b1a7c44e218792c7c1596114a1493832a147a20ee1273cb660f7935cb0c7965ed087cf91f08492927077eb0bd06fc516d03d43d740239c64c01dc8ce201c6b552
  | 6, 1 => 0xcf7ddf04cbf3b145c76b4d5ac39f0062c3018d04c11ed75ac0c2da10bfe084e4bfdddb97bfccd9f4be689016bab34785b9745e23b92477e7b8278669b7043d4eb6ca3547b65b22dab50012d4b4f82930b39f8bcbb1500398ad84065aac887f43ac3c8ddbab90a10ea5af0ee7a4edac6ba394177ca2501d48a08973f09f328e169ab1c279997632729938394d9804ee8193bb141d8cdb9e198bf23e12890e09fe883a0b0b87a5bc798771bc53873799a98453e34381d81ff9815170807f4aa0bc7f237dee7c1d01a47a0fe6e7799545177795239b7626d4a97447429571fa85f26f9118e16f1c74b16d97f5616d0915d56cd957186ba3eadd6b391228695de2d4
  | 6, 2 => 0xffd73b1dff292314feda1a1ffe08d6c7fabc4b85f9c7d885f9c69354f80d8dd6f7470781f490ecd5ead6ecdde8cdeabbe867a518e2a4813adfadfa17df4548b4dd90ea33dd19e40ddbe3ace8dbd353ead9649b7cd6a71806d57b893e
  | 7, 0 => 0x115b715011333a97112d69cb10c2f50510b361a11092fa6510820ec2106f59aa103c5b7b10048b0e0f4dab8f0ef3b7fd0e9ae28d0e150fb00df16a640d9376f60d3bfd930c902a490c8712ea0c7fb08e0c5d80320bff21ce0bee8e0d0ba052fb0ba018d70b37ca880ae258c30ab2fe060ab1d04f0a35e04f0a16031a0a03363809e815d90994441309928d3a098f4acd089e00ac089a90f1087b95a007f0224907b3f6a506e6a5af06da9beb06d9efb306840e8105856809054191a1053ecb6c04f7dfb1046c56c7044817e303e2399003a601e3037b8987029d95b7023022c201db182601d9bbc60187ef9601065a0200faa88400bd337000b9ea4b003959e7
  | 7, 1 => 0x23abc9a62346bf042246f0472220601b21b89a8621aef5ac2179fbd521517fac214ee9ae214037f920ae5540209172372042ab812039438d200418631ffdbfd21fb8a6361e6bce7c1e5688dc1e374ddd1e2d3a7e1df8bd821dd69aee1d8ba0af1d79596f1d37cee91c8bd1f21c71e4881bfc3ee21bbb81c11b2719851b072cbb1a8af6b419e1b13d196137c718f85fc118cccf8b179f56e0175f864b171e1a7d1641208d163d2d17162a77ff15e1007b15c9631715c6f8a815b587c914eff6b114e9bf22149703f3147ae8ee14415da4143cdd4213cca60e13a619721385109f131f2cae1311b1361300b68012a578e8124a94ac11fcca3611e7b8d411a7f589
  | 7, 2 => 0x327dfa05327a35873212c75c31ebeeef318250eb311d507830fd7c3030fc9c95300cc547300855542fa77c282f3496002ee83a8a2ec3067e2ea2529b2e5488252e0e63d32dfeff862de920fd2de73c532de1a7bd2ce16d0d2cc663a72c8e4ecd2bf013192bef5f272bba257a2bb31bf82b895bc02b6ded562b067f2b2adb17f52ab129b729f8957f29e3487529e0b7ed29ce02d5296451fd294bd3cc28e7344628b48a2f289c02ca289969d0287b3a162856dfbd2845980a28115a82280700db28064ce9279dba682773b8db270a080326653d7e263cde682634f4c42604191425fe02b425e3775c25b64e9e25592b36251ff9a024fefc26246cacb823daaaca
  | 7, 3 => 0x439c06ff434e2aa44311732d428bfec142870bdb4266915441f812fb41f734be41eaaf0b41c1df4a417fc0944141bd054131399b40f8443e406732c94002d3a33fe461e13fb2f4c13f939def3f3cd1b03e7ea2cb3e18055d3df1af803d96ae563d8a41553d6d39193d58aac73d41a8e33d3953f53ccb2da33bfa6a933bbfd1513baa8bb13b8db45c3b869eb03b1ec6503b03a9783af7f12a3aad92d93a12801f39c4b5a939ab11f4395d477e395041b738d819b038128bbe37fb6b5037c37a0f37b0ce0737a9b3b8377e35a0377e23823730aaf536c2c610367fbac535ea7b1d357a787a352a871634dbcbf6347ab70e33c70d4133a14aa833153461328181fc
  | 7, 4 => 0x5746a60f56cf2e8f5676f0ec566ff81e5584b28754d16d1a5455a1155429d84b53da855c53b74a9a532bc6d552e18ab552ab43455172d6705161dccf515c6a365156c23f513cafa5509bc7874fce385c4f9b58fd4f8217a04ef1aff64e08ec434dd0041a4daf738d4d745a754d3e1ed84ce7ac624c83a5fa4c6ecdb04bea8d404b9ba3ea4b5bdbda4aa167104a77870c4a0ef67449fd1e3349c38200498c6bec493c11254935f307491384b748a55667484b38dc48471d164842a79c47e3e39a472ee2034729ca9d46eb99b446cafe8146b854d2466efa64466959c946250cd245e24c5145c65904458999a045553f8845244d8e450a304244f1bd3d445e0ad8
  | 7, 5 => 0x6bf5dc346b34f9f16b1685c86b12ba756b04a4196b03f0276ae643c26abfb9166a7d65576a4092026a24b61069dc7ee5694a596a6900398868f7369c6884795d6875f8cb67dfa9406789532e66fc8cd366f00f7066e94840666162a16613982b65f834e665b6965d65148ae7643aed9763f73ea163f6989a634df92a630a18df61e7721761dfe81361cd841f6134f11b612b78a9612176f460c145555ff310fc5fc99ec35f8e52905ec918095ea340ce5e0842b65d3864b65d358d865cbea6015c6564045c13b8715c09febe5beaa7ec5bb8ca865b71ce475b2f385c5a1bbdbb59e6eac659b96e77593190ac592d24765922ea86587f1ea1580195ae57bccfd8
  | 7, 6 => 0x7e0e72a97ddf644f7dd76e347d475ee27d2177ed7d0df1417cea88a37cc8de507c4de4f57ba719f27b7453dc7b66a0957b594f7c7b205a2c7ada7bf97ad043247a939a467a68497c79f31e1879bc33b479945916798cf91f79368b157918179b78c5d11c786ac26e7782cff6776d562d76fbec0476f25705760bd12475d3217675606a52755ba714746eb0957468dbe873c3aba0737288607319587672b1571272312b04721be5d9720bcf6a72045d5270bf0e7c708f8134708c04e0707fc9aa7041b6be703d20ac700816366f6568216ed9ebf36ec573236e93a4626e7215fd6df680d76d5cf94d6d0287296cf638bd6cf2899a6ce793366ca2f2a26c5f0b09
  | 7, 7 => 0x8ec6f8408e0bc07a8de760898dc931fe8d32f1478d29a0758d1a424e8cd53edd8c993b918c1c911a8c0003358a344baf89d827e989b5f81089b4ce248951777288a91eb688856b3a8876fd14886bb654886b0262881f9cfd880cee8687ef607b875bae1686db185886d2dcde8654e1e88647bd1d8645f255861d584486117be1860575f985c8c27185a1636784b54a5f84b001f284a63bd984a2c00d848f9194848b0e3d847892e48462995283695b46833473b682b097ff82a48f0e82688dbc8266625e82649a20821ac34681b213738096d1e3809451948090e31c806297bd80564e057fee75a57ebd748f7ea82eef7e8830077e69d7817e5ac8fb7e1cc0b3
  | 7, 8 => 0x9e9fc99c9e5a14da9e4b06549e1e2fe69e0e98239dfb63cf9cea299f9cda10aa9cc802e89cb6e0b29c8c7f2d9c2486ca9b86401d9b56ddee9b3fa7739b3ec5bc9aff38ec9afabf3e9ae143e99a79d5be9a61f4169a552cae9a3e72399964da9a995eda82994f053598a11a6e9886f9ef981f8bc4981c1dba97b148d0979a698b975d65059757d6ef9743c199973c4c07973910e49725890996ec295d96cdc56796bb7341966c1a70962e60869531e0ab94c1eb0d94742097946ee2fd944352c79392007b9360934e92d2610392cbdb9a91d10b019162d22f9162ab09913fc5b290911c0a90660a749037466e8fd5a1b68f8345458f7116658f7062738f5a87fa
  | 7, 9 => 0xaefef9a4aee33249ae66b588adf88a58adeaa89dad8ac0eaad5428b2ace08facacbd1471ac9b84a2ac65e7a8ac5bd2c7ac482b2eac3e8436ac2a84c5ac1c9af8ac1afb15abc3169aabb3c2f2ab739c09ab40f1f2ab1fca43ab1e6490aae34780aad1ffcdaa8dbee1aa8b77f5aa8645b2aa660666aa5056b2a9e43a3ca940e727a92d13a9a84b7043a736751fa71d0a4ba6b7216ca6addebba5f31158a5f12649a55672b6a543498aa500c3e0a4cb275da4c2c051a4291be7a3f671d0a398c75ea3877faba359989fa314a13ba2d7f20ba299a634a2349ef6a1d49452a1bba7cca1a3e4ada0ba5741a07a6f98a03607f49f7086619f07a1fc9ee5e36d9ec6624b
  | 7, 10 => 0xc11d4bd2c0ec9831c0c99b53bfd37632bfd1185dbf9ff279bf127549bedce13abe86d256be3316a8bdcde662bd870399bcd10156bcb84041bc7cbc86bbc864ccbbc3745abba7e2a8bb3dd324bb30c93fbae4bf4cba5aac42ba0ae387b9f0fb6ab94cd0e8b8d0c4b4b8cf2e03b8364a28b7c8b347b7b5fe2fb73c5234b6d0dfbbb6a0808bb6648947b60561f4b55bb435b4b86120b4a14b19b47a15a8b4387313b430c5d5b40ce2ddb4098ec8b37d6ce8b35a91ceb30c7f63b2eb96a9b2e6f780b17d4069b16a8b51b12eba5eb112c5bab0c05a58b08b6749b032edd5b03068afb0300a03b02f8b89b0040d53afcb7faaafa095e0af6debc9af24759caf104157
  | 7, 11 => 0xcf03fb04cf007eb0cefcf6b9ce0f07facdc1954ecd886acdcd846b84cd7b9949cd71b66ccd2dcdf1ccb0237dcc9c318dcc8bc1fbcc669e25cc057ca9cb214f4fcb176c72cb0a567acadd409ecad384d9c9e265edc9949b77c992870bc95abd92c945605bc93799a9c8c84686c8b64216c8a2afbdc8958e33c873b82fc8673e74c8299403c7383d11c730266bc6ea729bc694e9fcc61b2b47c5e34eb1c5d810bac5687563c56630fac537b917c53386e3c5186684c4e97dd7c4d5dc71c4ce538dc4c494bec4a27a40c4556c58c42598aac3d27677c38904b7c3246cf4c2b3cc2dc292d9e1c25696b2c24a1b55c1fa3c73c1a9f9e5c1894602c17e92afc14a74a5
  | 7, 12 => 0xde770fafde514670de50faa1de1622acddbba01fdd7740f2dd5f9754dd455094dd3d3700dcfe4868dc81d057dc75ddbcdc198727dbbbd8b2db60e298db2e107dda8dfd71da1b93c2d98e2eb4d969bdaed92a8695d8796747d8708d07d7e9df34d72c8f8dd71006a7d6711ffdd654ba97d6159a45d5fe0f03d5d00441d5669d3bd528d267d5221d85d4918872d460756dd43ee6d4d42dbc0fd428b06cd40d082cd3fd2036d3abeb5ed3a10dfcd3437d4fd27a56d6d275bea4d2606753d240b5b8d16d7dc2d15e44fed15ac8aad0f9b3c2d0a87634d0563805d04e8caed045cd86d020475cd0140df8d000c238cfe00e55cfcce651cf8e34becf741425cf64d7cc
  | 7, 13 => 0xeffb71ffef5f6388ef4b4c25ef189e53ee48f986ee0c8738edbf1e98edb54efbedb1d2a7ed853575ed5dcd7aec96d591ec1a5c24ec1a55b1ec0c5124eb49fdd7eb477ce2eb27efb9eaf44f31eac536a7eab89a10ea5ac554e9f35729e9d2a346e9cd6afbe9c8c069e984d8d0e87fa702e82947f4e80c1189e7151fd0e6c7555ae6afeeeae6aebda8e5e99108e5d3c32de5abbc3ae59bc692e592816be5840e29e57d96d8e4d0d922e3b08f7ce3873068e3375186e329c42fe31ab5a9e2a785dae2a40986e28e07fae26e299fe23a58aee2225662e1e899f6e13de105e106b178e0dd078ce0a04c60e02fe6a6e0268d43dfebe39fdf7cd538df48d121debaf748
  | 7, 14 => 0xffefecafff8e5b83ff0e5f39fed7e13afe8323fafcead502fc792c06fc5978d2fbccd2cafbccd141fbc2f2d8fb44f4a7fb3400ebfaebec65fac6a98ffa98b1cffa6d2ca9fa3c768df9d702d7f9ca17a8f9573119f8d54773f8cce7b9f888fb72f7c4f1aef7ae3510f7481018f6d0cfe9f6cd4f05f6c177d0f6be407ff665e77af66241cdf5f5c0d7f5ef30d3f590aed7f54e4889f4f981c9f4809262f47872b6f430bb52f3d24e53f3ca1819f3c522d2f373ac82f337167cf33664ddf27cd53cf234ecb7f1c787a8f197618bf0d8de5af0b3f493f0934123
  | 8, 0 => 0x2a134ad9286ba29d26e916e92603f20d25ece7b725eb3ab625050bbd24582c84242898c820d7c66920d53b2f20d44a152073dbac1fdcceb81ee09f861eb998df1cf51ab41ceb37d71ca7503e1b2e88f71a69146e190c087619056fde18be3e00179e925316a9a7d6168f19c1166078f415c9f8f4155cd01c14e4c63814d8760713e03d401363b45d13525e1412621fea12034bf41173bdde1134d98b10cf47f7105fae6e100673930ff72b020f5b4b4d0f4b63b70edacd9f0e5087eb0d8df5e50c5d09e50c3965cf0b179fc80b0c56a20b060931090539cd07e8d250072f7f9a0681adb4040b5797039fa6b5030285c302073845015fae6701203cb500e40cbc
  | 8, 1 => 0x4747e7a84729fcca46a7880d45c7f056454ab35b451c491b450a304244542e9c443d19be4340ea8c431145a44210a9cf41cdcf1041bf3ebf416b83fa41533fe14129e34b411db98440cb005240bb7374400668273fb6052e3ea9d6383e70b6583db6d5af3d09ae7a3c44578e3b20111c3accaced3ac0c3fa39fd135939d3396239a40a08394fb8b438fa1ff638bf936638b59803379bce513758d8c13670394335fd664934ee810e3415ef493380ffa732b0d2f132a3cb59326090e231fa58a8316461b030f8a7682ecb0af82eb4e17b2e33970b2de250752d9c2f0a2d5eedfb2d3767d92c6d94d32c54b4db2bef5f272b61d0852b1fd4852ae1f8ba2a23fcd8
  | 8, 2 => 0x632f3cb56256236e61f8a7b861c4ca0961aab76f619d587e6176ff9361437d3a612176f460de9ed75ffebdc45fe8db155fcb7c025f09e6af5ed814615e76f40d5e46c38d5e2929975e10b92b5dd3a1255d5a6afc5d220a4f5cf92bd15cd9d4965c86c96b5c09abb45bd7019d5bbbe13e5b79572b5b680f785b5f44915b104e755b0a368f5aec5f875a5db14f5a3189ca5a2c7f7159e3bf5458afec95582b812f56dea97556bc14ea561caa3e5471611c53e616ec535bbafb5320374052f4ce4052c7434052993f32528778155214412e4fd860234ef8d9b44bc1e32f4b8cf7014b7de22048c49ed048812873485d335648262bfc479eb2bf4763d5124750e849
  | 8, 3 => 0x802e66108028538a800a23d07f4e6f717f4caa8d7e64327c7e439ce07dc3de7e7dbe67387caee35a7bf5a68f7b6994847b4f81ea7adff66a7a915ed17a4a86af7a2aab2279dacc407947844078ddd36878bbf1df78668a14781bbe8877d5462577a9b5ef778082467761408c7719b25a7656ba3b75f5044775ae762f751a8a69741abbac73ff13d173d65445739aba4d73254b1171d18b37705be07b700d6a296fed42076f1ce2016ddf9bf86dd00a476d7021b16ccba2d86c53776b6ba5f3e66b6945db6b35032c6acc2b266aad1ab56aa09af06990f250694327da6810f87c67fe436466c3c21666a00faf6633c4bb65a3f96a65386bc5641f140363457f72
  | 8, 4 => 0xa3a5a005a32a8da4a2dc573ea2856c09a23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9d74f3089d5b548d9d4346a79cf57c319c702a6a9c35912b9a1ae87b99f3538199563c299953801d9856c76d975d6505973ed5bb971d1063971b78fa9631d63d95d9731595aafc0f946db52f943c37c093ef512a9315886a924c0e4490f3b9b09016997d90063eec8fd5b8278f2c762c8f0d1f5a8e51afca8e158a828d0962348ca08ee28c9532ee8b46ae338b240d1c8a31c0758a2c30a988d05816873abcfc873a7812869920c38679d8ee863e8dca85d3cf8784554d61843c1303841082cd8379858d8335bccb82912c538108163e8096d1e380761e00
  | 8, 5 => 0xcdfdc547cc498e70cb9ed109cb510693caa8a944ca6f605dca5fb61ac954b4f9c93813c2c8056c20c74fc98cc5535e2bc50d2899c4c3a943c4852277c4068671c2938dd3c292d9e1c2797b39c24a4dcbc2054b3fc1c7c6d9c01f313fbf45b7d7be9151c1bdbf2075bcfa3e40bceb6dddbcd86f7ebca76cc7bb6cf243bb004d94bac266c8ba7e2584b9b6b765b8c3dad5b8a6039ab7f3667ab78bf1b0b6e81122b41962a2b3a73663b38388a0b3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1aaa775b1835a13af890e33acfa78fdac857047ac590283aba938e9aba72f48aaf8f363aaab0016a89c5e09a86d7689a7451c10a6132c8fa53e5d47a4a1cf37
  | 8, 6 => 0xe6b6c017e60659a2e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e15a8946e144e1cadffc3c88dfdbee33dfb16006dfae7212df80c0bcdf7e4a35df333469deea97d0ded08536dd2676c2dbfc84aadba8f6f6dba22175db9cc1d4db6181a4db194a79da67937eda3f81b9d9b0c9aad980a4dad92f797bd909a4cbd8bf007fd863f1f0d8233b4ed7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d63718a9d60cd6cfd553ab03d4f48d21d49761c3d4289873d3dcceafd3c2bc15d303e22ad2353266d22a196ad2093797d1c2410ad157a9bfd134612bd08ef8b3d051f780cf7e006acf56029bcee4c0d7ce21b05ace092ae1ce077de0
  | 8, 7 => 0xff8781e4fe1aa226fe120a71fd04dd5bfcfd74c7fcb712e5fc5a1117fc1715cdfbd7cab9fbb805a1fbb7c077fa3b72c5f9eda84ff891dd94f88aecd1f8213c27f7c4f1aef7705476f6968bb6f5d284e5f5b7f4c5f56c92c3f4e5aef1f4d26aa8f4abbd70f3efffe7f3af6996f2d80fa1f2a3282df28e22a6f2301733f1551f9cef463ff4eef680fbee604a92ee43f5cfed1372d8ec628b55ec489f2beb9a0147eb96dffcea5ac554e9f35729e7a23e5ee7489cb8e6c9add1
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c9544dabc56e85b2c2f82f95b777c4cfb398956eb34acaf8ad4d2290ac004ad6aa83b7faa4f402a5904481bd85e9baae7be7163e4d8b8bdc4328eb0136c21e2330be63352efa42272a92cbe429b9032425b09a1419d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff00ffffff00ffffff00ffffff00fffff0f0fffff0f0ffff0000ffff0000ffccffccffccffcc0000000000000000ffffff00ff00ff00ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffccff88ffccff880000000000000000f0f0f0f0f0f0f0f00000000000000000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xffff0000ffff0000000000000000000088888888cccccccc88888888ccccccccaa88aa88ffccffccaa88aa88ffccffcc00000000ffffffff00000000ffffffffff00ff00ff00ff000000000000000000ff00ff00ff00ff00ffffffffffffffffcccc8888cccc8888cccc8888cccc8888ffffffffffffffff0000000000000000
  | 0, 3 => 0xffccff88ffccff88ffccff88ffccff88ccccc8c8ccccc8c8ccccc8c8ccccc8c800ff00ff00ff00ff00ff00ff00ff00fffffff0f0fffff0f0fffff0f000000000ffffffffffff0000ffff0000ffff0000fffff0f0fffff0f00000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000ffff000000000000
  | 0, 4 => 0xcccc8888cccc8888ffffaaaaffffaaaaf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000ffffffffffffffffcccc8888cccc88888888888888888888ffffffffff00ff00ffffffffff00ff000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffff00000000
  | 0, 5 => 0x88888888cccc888888888888cccc8888fffffffafffffffa0000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000cccc8888cccc8888ffffffffffffffffffff0000ffff00000000ffff0000ffffcccccccccccccccc000000000000000088888888cccccccc8888888888888888ffffffffffff0000ffffffffffff0000
  | 0, 6 => 0xfffffafafffffafa0000000000000000ff00ff00ff00ff00ff000000ff0000000f0f0f0f0f0f0f0f00000000000000000033003300330033ffffffffffffffff00000000ffffffffffffffff00000000cccccc88cccccc88cccccc88cccccc88ffff000000000000ffff000000000000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 7 => 0xffffffaaff00ff00ffffffaaff00ff00ffaaffaaffaaffaa0000000000000000ffccffccffccffccffccffccffccffccffccfac8ffccfac8ffccfac8ffccfac8ffffaaaaffffaaaa0000000000000000ffccaa88ffccaa88ffccaa88ffccaa88ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 8 => 0xffffffff00000000ffffaaaa00000000ffffffaaffffffaa0000000000000000fffffffa00000000fffffffa00000000ff00ff00ff00ff00ff00aa00ff00aa00cc88cc88cccccccccc88cc88ccccccccffff00000000ffffffff00000000ffffcccc8888cccc8888ccccccccccccccccfffafffafffafffa0000000000000000
  | 0, 9 => 0xffffffff0000000000000000fffffffffffff0f000000000fffff0f000000000fffffffffffff0f00000000000000000c8c8c8c8ccccccccc8c8c8c8cccccccc00000f0f00000f0f00000f0f00000f0fff88ff88ffccffccff88ff88ffccffccf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffff00000000fffff0f000000000
  | 0, 10 => 0xccccc8c8ccccc8c88888888888888888ccccc8c8ccccc8c8cccc8888cccc8888ffccffc8ffccffc8ffccffc8ffccffc800ff00ff00ff00ff000000000000000000330077003300770033007700330077f0f0f0f0f0f0f0f0f0f0f0f000000000cccc8888cccccccccccc8888cccccccc88888888cccccccc0000000000000000
  | 0, 11 => 0xffffffffffffffffcccccccccccccccc33333333333333330000000000000000fafafafafafafafafafafafafafafafacccccccccccccccccccccccc0000000000330033003300330033003300330033fffffafaf0f0f0f0fffffafaf0f0f0f0ff00ff00ff00ff00ff00f000ff00f00000000055000000550000005500000055
  | 0, 12 => 0x33333333333333333333333333333333fffffafaaaaaaaaafffffafaaaaaaaaaffffffff00000000ffffffff0000ffffffaaffaa00000000ffaaffaa00000000ffffffffffffffffffff000000000000fffffafafffffafaaaaaaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000fffffafafffffafafffffafafffffafa
  | 0, 13 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ccccccccccccccccccccccccffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaccccccccccccccccffffffffccccccccffaaffaaffaaffaaffaaffaaffaaffaaccccccccccccccccffffffffffffffff33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 0, 14 => 0xaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaaffffffaaffffffaaffff0000ffff000000550055005500550055005500550055ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f0000000f0f00000f0f00000f0f00000f0f0ffffffffffffffffff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff0000cc00cc00cc00cc00000000000000000000ffaa0000ffaa0000ffaa0000ffaafffff0f0ff00f000fffff0f0ff00f000
  | 1, 0 => 0xffaaffaaffffffffffaaffaaffffffffffffffffffffffffffff0000ffff000000005555000055550000555500005555ffffffff00000000ffffff0000000000ffccffccffccffccffcc0000ffcc0000fffff0f0fffff0f0ffffffffffffffffffffffaaffffffaaffffffaaffffffaa00000000ffffffffffffffffffffffff
  | 1, 1 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000ff00ff00ff00ff00cc00cc00cc00cc0000050005000500050005000500050005aaaaaaaaffffffffffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffccffccffccffffffccffccffccffffff00ff00ff00ffffff00ff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 2 => 0xfffffffff0f0f0f0fffffffff0f0f0f033333333333333333030303030303030fafafafafafafafaffffffffffffffffffffaaaaffffffffffffaaaaffffffffffccffccffccffccfffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0003300330033003300ff00ff00ff00ffaaaaaaaa00000000ffffffff00000000
  | 1, 3 => 0xff33ff33ff33ff33ff00ff00ff00ff00fffff0f0fffff0f0ff00f000ff00f000ffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff0000ccccccccccccccccccccffffccccffffffffffaaffff0000ffffffaaffff000000000000ffffffff0000ffffffffffffccccccccccccccccffffccccffffcccc
  | 1, 4 => 0xffff000000000000ffffffffffffffffcccccccccccc0000cccccccccccc0000ffffffaaaaaaaaaaffffffaaaaaaaaaafffffcfcccccccccfffffcfcccccccccfffffffafffffffafffffffafffffffaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 5 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ccccccccccccccccc0c0c0c0c0c0c0c0fafafafafffffffffafafafafffffffffffffafa00000000fffffafa00000000ffffff0000000000ffffff0000000000cccccccccccccccccc00cc00cc00cc00ffffffaaffaaffaaffffffaaffaaffaa000000ff00ff00ff000000ff00ff00ff
  | 1, 6 => 0xfffff0f0f0f0f0f0ffff000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaafffffafafffffafafafafafafafafafaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffffffff00ff000000000000000000ff00ff00ff00ff00ffffff00ffffff0000000f0f0f0f0f0f00000f0f0f0f0f0fffffccccccccccccffffcccccccccccc
  | 1, 7 => 0xccccccccccccccccccffccffccffccff00000f0f00000f0f0000ffff0000ffffffffffffffffffffffffaaaaffffaaaaffffffffcccccccc0000000000000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffafafffffafaffffaaaaffffaaaaffccffccffccffccffccffcc00000000
  | 1, 8 => 0x33333333333333333333000033330000fffcf0f0fffcf0f0fffcf0f0fffcf0f00f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffffccffccffccffccaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffcccccccccccccccc00000000cccccccccccccccccccccccccccc0000cccc0000
  | 1, 9 => 0xfffafffa00000000fffafffa00000000ffffffaaffffffaaffaaffaaffaaffaaff00ff00ff00ff00ffffffffff00ff00fffafffafffafffafffafffafffafffa33333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffccffccffffffffffccffccffccffcc00000000ffccffcc00000000
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ff00000f0f00000f0f0000000000000000ffffffccccccccccffffffccccccccccfffffff0ff00ff00fffffff0ff00ff00ffffffaaffffffaaff00ff00ff00ff00ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff00ff00ff00ff00ff33ff33ff33ff33
  | 1, 11 => 0xffff0000ffff0000ffff0000ffffffff000055550000555500000000000000000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f300000000000000000000ffffffffffff
  | 1, 12 => 0xfffcfffcfffcfffc000000000000000000550055005500550000000000000000ffff0000ffcc0000ffff0000ffcc0000ff00ff00ff00f000ff00ff00ff00f000fffffff0f0f0f0f0fffffff0f0f0f0f000000f0f00000f0f0f0f0f0f0f0f0f0faabbaabbaabbaabbaabbaabbaabbaabbffffffffffccffcc0000000000000000
  | 1, 13 => 0xfffafffaf0f0f0f0fffafffaf0f0f0f00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cff00ff00ff00ff00ff00000000000000ffffff00ffffff00ff00ff00ff00ff00aaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff0000000000ff00ff00ffffffccffffffccffffffccffffffcc
  | 1, 14 => 0xfffffffffffff0f0fffffffffffff0f0fffafffafffafffaf0f0f0f0f0f0f0f0fffff0f0fffff0f0ccccc0c0ccccc0c0ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffccffccffccffccf0c0f0c0f0c0f0c000000505000005050000050500000505000000ff000000ff000000ff000000ff
  | 1, 15 => 0xff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffffff00000000ffffcccc0000000000550055000000000055005500000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcfffffff00ffffff000000000000000000
  | 2, 0 => 0xccccccccccccffffccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0ffffffafafffffafaf0f0f0f0f0f0f0f0aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffff00ff00ff000000000000000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff3333333333333333333333330000000000ff00ff00ff00ff00cc00cc00cc00ccfffffffffffffffffffff0f0fffff0f0ffffffffffffff000000000000000000fffffafafafafafafffffafafafafafa00ff00ff00ff00ff00ff000000ff0000ffffffaa00000000ffffffaa00000000
  | 2, 2 => 0xf0f00000f0fffffffffffffffffffeeaaaaffeeaaaaffeeaaaaffeeaaaa0000ffff0000ffff0000ffff00000000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 3 => 0xffffffff00000000000000000000ffff000000000000ffff00005555000000000000555500000000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffccffccffcc0000ffccffccffcc000000330033003300330000000000000000ffff0f0fffff0f0fffff0000ffff0000
  | 2, 4 => 0xf0f0f0f000000000f0f0f0ffffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffffffff00000000ff00ff0000000000ccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f0ffffffffccccccccffffffffccccccccffffffff00000000ffffffffffffffff
  | 2, 5 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff000000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000333333330000000033333333ffffffffffff0000ffffffff00000000ffffffffccccccccccccccccccccccccffffccccffffccccffffccccffffcccc
  | 2, 6 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc00000000fffffcfcfffffcfcfffffcfcfffffcfcffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 7 => 0xfffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000ffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffeeffeeffeeffeeffeeffeeffeeffeeffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccff00ff00ffffffffff00ff00ffffffff
  | 2, 8 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffffffffaaffaaffffffffffaaffaafffffffff0f0f0f00000000000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000000000000000000000ff00ff00ff00fff0f0f0f0fffffffff0f0f0f0ffffffff
  | 2, 9 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20180b0502541007030040aa040180802005
  | 6, 0, 0 => 0x403016010d0158180b088842810610030160308835810070607c0610604030061e0804d818030b074281060e0301602008358101b05808021a6060601602008698320c05858281060c00c04010b84d818030b050201360602c06150a04181e03010041a1360902018030884181e0e01808020d6
  | 6, 0, 1 => 0x60600601098a9810060602c020560602c06290a041850040180802106128204e0c0580d818180580c2210613094100c0584584a0c0580c2c1460403006240804d8300b010042e0960602c2c1408025846080607c0610604030061e0e84181e0b010041a0960580c22220a041810190607c16106
  | 6, 0, 2 => 0x403016030802984a080602c062460403006160e8418180b018bc281060406418110e8418100c0580c042e612820181f0580d8100c058b40205616020180b018418100c0185820136040303e0b080258100b01808022b60403016030a84184a080602c061e60406418110804d8100c018903a106
  | 6, 0, 3 => 0x40181602008018180b0b08428106040301611080d584a080600c221d61a020180b0082581019060782013604030221d0802584a080602c061661983016030100584a080c830161161282018030884d84a080602c063261880c04010004d8100c0884026096040c0180b028258100b008880a096
  | 6, 0, 4 => 0x12820320c058798100c0f82c4210612820183a0580d8100c1e02c0610604030043b098258100c1d02c200960403006390884184a080602c22096040301638008158620b01004000960403006021b84d816030b08828106040306c03088418180b008500a09609094100c0184581019060783a106
  | 6, 0, 5 => 0x4018180b088418100308888201360602c061e0a041824080600c020560403022210804d8840b018080210604030021a098a983036018080217604064180b010b984a080602c06416040301603200a98103f060f406106040301611080698101f0580c441060403016020d0f981007030f402106
  | 6, 0, 6 => 0x402c2222080258180b018c8281062383016030884184a080602c222160403016022302588a0c0580c0410604030161e080698100c16804262a6040308803088418180b01890281060602c06430a04181003088744410616094100c0580d8100606004262a60607c16030a0418100c088843a106
  | 6, 0, 7 => 0x612816030a0418100c059240205604030163e048a981803088742810604064183c058418300b1680802176040c01813048a984c080602c2210624030160200869818180580c02056040044413048a984a080580c222260c83016110a0418100c1d02c421060600c22140804d81019060086e136
  | 6, 0, 8 => 0x40300611081518100c0580ca61060782ca402008358100c0700c221060602c06510a0418180b01850205060c830161e0a04181007060040a0960602c06020093d8183a0580c28106060042813048a989c0c05808024d60602c064c0a04184a0c0580c22146040301611258418180b0885020096
  | 6, 0, 9 => 0x100c058789610604030165708069824080600c043e604018180b2b04188a190602c041060402c222111041810190615416106
  | 7, 0, 0 => 0x40c018021084026e080602c065f00815c100c0580442102f3820600c0580cb610709020185d0180820e250403016021c005c100200884441009b820320c01004205470600c72020085020e080600cb8010e841c100b01804b622083820b40c0580c041070406418590100420e200782c060200835c4a080602c040125b820180b01808b0107
  | 7, 0, 1 => 0x41ac16021088820e080302c040111041cd42504030160110b820180b01804d210700020180b0884012c080602c060234041c100c01804ce102a3820cc0c0580c0410712820180b2900802e650602c060200841c18640580c0414083820180b00840342a70618c300b0180802e080602c060231041c10610600c041d083820c00c0580896107
  | 7, 0, 2 => 0x40307a0b3880420e0818030166710841c002504030160308b020183d0580ce0107040c0180b01840bce1204064180200841c1030030301602083820180b01084203e7041bc183d0580420e080602c066e00841c100c1e82c02100d382060030108820137041b4180b0104012e0805804ce2111041cd8080602c0601083820160300888205e7
  | 7, 0, 3 => 0x402c0602110407ce080602c060208119c10780602c0401083880180b29008020d700020183a0580c20c6a3b894100c0580dc100c05808ec21083820600c010843a1070002018010982454c080602c06023a841cd4250402c0601113820e80c0580c0410712820da0c0580c04e0801004421d11041c10190602c04730838200e3d3900c02107
  | 7, 0, 4 => 0x12820180e0180802e08061f0160308841c4c6a04030160108383016710100428107040301603339cc20e08058b4040111041c100c3d82c02210838301603011c02810704030060108150f4e08038307a0110841c100b0180844790839bc180b01004281070902018030099c20e1204030d60301041c180b0100428100d39a84a081803016037
  | 7, 0, 5 => 0x40301603010049ae083003006020804dc107b0580c02220838207a0b2e80c441070401c7a030088820e250403016032e005c400c05974060206b820c20c05808200970403002210804c54e080580c047611041c1030018083a22083820180b01004fe1070402cfc020088820e0004064180b0f04184a080580802223eb820165d01888202a7
  | 7, 0, 6 => 0x10064180b010041ae200600c04010684dc10300600c20131538201802008401254704031060b0180420e2006038060200835d042504030160200b820186b05884202a7040c018440180820e08030301601080a9c10810602c0421083a00400c0580c040170400c02220804c54e0818030f60b01841c1007180307a0308389410610602c06027
  | 7, 0, 7 => 0x4064600c1e82c20e083582c0622080a9c10810580c0422083894100c01808025470403002210e84054e0c4382c06020a041c10600602c0667083820323d05804441070600802210a04026e08030307a0b00841c400c0580cb80106b8210c0b2e80c041770403006024284026e0c0580c025b0a041d080c0580c040108382cba030108828107
  | 7, 0, 8 => 0x902018020084012e084300c04010b84dc100300874441015380c0401110502013746020180b0180820e3023830160301041c4a0818030160210b880180b01804ce0d745820180b0180820e0845224180300841c400c3582c060206b820c00c018083a1073b894100c0580842e080602c06101f0a9d10080602c0602083894100b0100442227
  | 7, 0, 9 => 0xc8c0180b0105020e080602c047308025c400c01808021d06b820180b019d8202a7040c018030e84054e300600c04140804dc1019060091c01083830160133884281070602c06010a040bce0843030160200869c186b058084214083820186305808022170c82c04011105020e060602c04010a041c100c0580c048d083820600b0108820097
  | 7, 0, 10 => 0x4250180b0180820e6a12830160300851c100c1e82c0676083a4c100c0580c0210712820180b01808e6e080602d240200869c1802008843a14083820180b018052210712820600b0180844e1212820180301005c100c018083a8508389410900602c0602704030160200a3c20e0c0c02cba0301041c4c2504030165d0139dc4a080580c04227
  | 7, 0, 11 => 0x602c5a020085020e0c0c00c04010804dc4c2504030040109b820320c058082037712821300c0580c02e26040c0180b01041d2e080602c06110838c0180b0199c281070602c06020a0407ce263b820180b01041c100c0580c0296083a544a080602c0602704218d60b018082ee260402c040111041c16030099c44140839ac16030108828107
  | 7, 0, 12 => 0x4268180b0180820e0c1e82cba030a041c4a080602c022115381c183d01804281070403016030885020e080782c040110841c101906174041009b821020c0580c202a70403016021084076e0c0580c04014c841c600c018083a14083830167e01004281070c830300b0100420e0c059740614080a9c108601808021d0bb80c04010e88828107
  | 7, 0, 13 => 0x40c0180b0802454e08180303e0b01841c4a08060f4160110b89410600602c0602704180320c0587820e080602c069b00841c1803008502013153830300b01804ce10706060d60b0180820e2612820180b0099dc4c2504030d60b013820160111040122a735020180b2e80c20e0c3d82c06010a041c100c05808020d0d3820321b0580802107
  | 7, 0, 14 => 0x3502018030084026e08180307a0b08025c4a081803016031538200e0605808021073b894100c0580c54e080c830165d33841c181801808021d083820180b012142009713094100c010043ae080602cba0308015c103d05804441004b8200e0c01804200571282016030088854e080617406670804dc320c058042810153880180b010041a097
  | 7, 0, 15 => 0x12820600c1e82c06e080602c060250041c100c4f82c0601083894180b01004421473b894100c1e82c06e26040301601080a9c186b0580c2810153820320c2e8083a10704030169e0100420e9d04030160301041c4a080602c060242b894103d0580c0222735020320c0580420e810602c06020a041c180b01808029c083864183d0580428107
  | 7, 1, 0 => 0x35020186b0580c20e081f830160301041c10a50602c0602083821480c0580c021071803016020a04012e26040307a0b00841c10a30602c060208383006010e850202a704030c63d0580c02e080c830160108015c100b01004444b083a88160301005421070406418013384026e080602c040108069c108605808021704b82c04011105020097
  | 7, 1, 1 => 0x20180b0888420c6a0403006010e841c4a300602c06020a3894100c0580d54017042a5120c0180820e080600c040154041c10860602c06110839dc4a0c0580c041471282018030123802ea704030160301005c180b01a9802140838484c2504030040170402c04380088820e250580c040111051c100c2e80cce1d083820600c0580896107
  | 7, 1, 2 => 0x2016030888820c08062bc160308841c101906004ce1d083830300b01004200970602c06ae0085020e0c05ab406020a041c10190602c0462083820180b4900c22107042b0180b0180820e0836830160210841c4c0c05808021408388d560c01808021070618c16030100428e0805948040111041c1019061ac1667083a544c250403016027
  | 7, 1, 3 => 0x403016b53880820e080602c06025a041c246a040300601083894100c2e80c0413704030160300acc54e080621c160301041c4a0859030060200b8201e3d0580c021070403006395700420e2506060160301005c10300600c221009b820183d0580c203b704030160200ac420e0858030165d01841c10860600c0213153820cc190602c04107
  | 7, 1, 4 => 0x4228180b0180420e08180301c0301041c183d05804281004b894180b01804282a7040316e0b0100420e770403006020804dc1e0b018080214083820c20c05808421070602c06020a04076e080700c040111041c4a085b0301603013820180b0092c202a7040301603088401ae085803006010804dc180b00850200915389410190602cba027
  | 7, 1, 5 => 0x12820185d018083ae085c818180b01041c100c05804200504b820180200884205470403002670804c12e6a12820180b01805c100c018041a13153894183d0580c02147042c0186b0580c20e08062e0160300841c4a080c830040109b820600c018443a10712820180b2e80ccee6a04030160108025c100c1e82c024b0839dc10190602c04107
  | 7, 1, 6 => 0x4030d60b3384012e255d020180b01005c4a080602c04013eb83016021c004281070400c040111040a8e770403006020e841c4a080c830160133b8941019061ac16027430601603010042ee2504030160300815c4a080600c026709b83016020092c2810704064180b010049ae085803006010e841c10600c830041009b9dc100c0580cce107
  | 7, 1, 7 => 0x403006c00084026e0c0594804010a041c106d060f41603083820180b01afc02107040c016021088820e1204030040110841c10600c8301667083821020c0580c2210704030160200af820e2504064180200875c10bd0602c06110838200e0c0580c22107040c0180301040a8e080600c04015e04dc100c0100420131ab894100c05aec04017
  | 7, 1, 8 => 0x4030d60b010406ae080602c040162841c000c0580c221408302018c40580c020570618c1603010041ae083006418020e841c100c0580c04c3083821120c2e80c0410710030300b0180802e08060380601080a9c242504030ba03013820180b01084e61070602c060200b081ae0c0580c021460841c100c0099c3a1004b894100c3582c06677
  | 7, 1, 9 => 0x40318c3d0580420e1212820320c01005c100c010043a101ab89410300602c061170403016b50180820e2536020180b01805c24081803006020838201603011cc44107040f41601111f420e6d0602c06020a041c5031059740602083848ee080600c041070902006020088820e080602c0267080d5c4a080600c02670eb820600c0584420097
  | 7, 1, 10 => 0x40300601080a8a8e0c0580cec160a041c100c0580c02cb08389410b00602c060170403016ca0100420ec906320160300841c160200888fa140838a0620301004201373b820180b0104012e0c0700c04010a041c1061060f416030838201803600043a1070406418360100420e080602c060163841c46080602c0611083821600c0580420097
  | 7, 1, 11 => 0x40307a0b0081412e080633c160301041c4c6a12820180b00b820183601804ce1070782c0602008401ae0c01808ec140804dc100c6702c0602083821120c3580c041070402c02211104054e121282018030099dd9a080600c0401083820320c6602c0410709094100c3580c04e0c0580cb8010a041c1081038307a03083894100c0100426097
  | 7, 1, 12 => 0xc02c0602008402eed204344160301005c4a08061ac160204b82018cc0580cce10713020180b0100420e080602c042142841c10a90602c06020838a0626b0580c04107040f416011088820e083002c060211041c400c05808022106b820600c05884202a73083016030105020e080c830720200841c320c05808ec1408382018d00180802107
  | 7, 1, 13 => 0x403016030b05020e086a830160300841c18030100428102a382018031c804ce10745848100c0180820e0c0580cec670a041c10d40600c04010838a06203010043a10712820c0190602c04e200580c040111035c24080600c0210153820320c3202c0410704031a60b0180820e08180307a0b10841c100c05ab40602083894100c05804ce097
  | 7, 1, 14 => 0x403016030104080e0c01808ec1d0a041c100c05974e202083820603d0580c4410709020183d0180420e080602c060200b61c100c05b5c04010838210c0b01004421770580802211105020e0837830165d01041c40300602c060206b820180b019cc202a71282018020087412e1b1882c060200841c100c0597404100d3820180b0100420d67
  | 7, 1, 15 => 0x403006023804026e08018091c0111041c106f06008021009b89510080602c0602712820180b01b0002e080600802100d04dc100c0580802dd083820320c0580c2210749848100c0180420e0c05b7004010a041c100c0580802106db894100c058080235712821b40c0580802e300602c04210a041c100c3202c0667083820180b6c80802107
  | 7, 2, 0 => 0x4180180b0184054e08060f4160300b81c108906008021004b830300b01004421070437c16030100420e1212820180200825c180b01808e614083820180b0180820de7140200c0b0100420e0818030060247041c10a40c830160108382146190602c0410704030e2020084026e300580c04220a041c240c018080214083a2c4a080602c06027
  | 7, 2, 1 => 0x403016020092c20e080c831c80200841d262504030160300b82158190602c041070438c180b0100420e080602c040171041c4a08060d8060200b820186b059c40410712821120c0180802e281882c040108025c100c1e82c06e1083820de0c3582c041070403016013384034e08061ac160208069c100c05974065b0838200e0c01804b6107
  | 7, 2, 2 => 0x602c02210a04054e08061c404010e841c600c0c02c06020838984a0818030160270602c04760a04012e25140c4160301005c100c01808e01d083898ee250403016027041bc18020087420e080602c060208399c100c010043a100d38601603010044410713094100b0100444e200602c0601068a9c10e51e82c0601083820c00c1e82c06107
  | 7, 2, 3 => 0x3003016030105020e2504030063901005c4a0c0580c04760a38301603013ac2810775020180b0184420e08060f4160342841c100c0597406102f3830060200851d210704064180b0096c20e080600c04010004dc1019059740422083880183d0580c020d7043a0e40b0180420e2504031980b01809c105d01808441009b820183d0580c02e77
  | 7, 2, 4 => 0x401818020084026e2504030c80b01809c600c0580c2810153820165d0199c4410704031de0b0180820e6a12820180b2e80dc100c0580802ee083920180b018080210704030c6ed0180802e0b018044414080a9cc20c0580c041006b9a8100c058044210704030c80b0104012e0c1e82c02210a041c100c1ebb00601083800100c058040a096
  | 7, 2, 5 => 0x42186c03010042ee6a040c0180b01841cd4770403016030838c0183d0580c281070417406020e88820e08060f4060178041c101918030041009b9a8100b0180444107042187a0b018042ee080c830160108179c180b018090a14083820180b00884200571e82c06011105020e0806004ce210804dc100c0180420132f382032020088820137
  | 7, 2, 6 => 0x403016023804012e2612820180b008a9c1007060f4ba03083820186b0599c4210704030d60b01840bce0803030160133841d3a25040301603013820326b058084410704018186b0580820e6a12820320c05805c100c0580de40108382016030088820057040301603013c420e0c0c02c06c000841c10030099c441009b9a84a080600c02137
  | 7, 2, 7 => 0x401818020087420e08061740610098a9c4a080602c04010d3830160355004281070403016027a80420e080602c06760b041c100b5d8080222083820600c0580c200570600c048e0085020e080c8301602080f9c180b0180802f479ba181603010042817704030f60b2e80c20e081803006670804dc18180580c02101538200e0c3d80c02107
  | 7, 2, 8 => 0x4064180b011d820e080c8c018020e841c106b0580cce22083821020c0580c6410712820180b3880802e6a12820186b0580dc18181e82c06010838201803011d82013704064180b2e84054e0803830160319041c4a080602c06023838984a08060f4160170403002671087420e080600c021d08179c4a0837830160200b82032020087444107
  | 7, 2, 9 => 0x403016037c80420e08060f40601083e1c10190602c061e0838200601338744410735094100c018043ae080c830f60b00841d04080602c0401083820320c1e82cba1077b938180b0100420e0803864183d00841c18181b00c0401083820600c05844421070403016f60180820e9727030160200841c10600602c04100d3820180b0199c203e7
  | 7, 2, 10 => 0x3b820180b0108420e080600c04760e841c320c0597404140838a0100c0580c22107040301603013ec20e0806174061d080a9c100c05808020004b830ba03010502013704031f4030100420e0858030160110841c100c05804b61004b820180b010040a0970403016033b19c20e081803006670e841c10190600420131538984a0c0580802147
  | 7, 2, 11 => 0x4030c60b2e80c04e0806010060200841c100c7f80c0401083848d42504030060170403016037096c20e0801004441009825c180b0180828107f3800180b018582810604064186b0584054e0c0580802147e841c4a0806008022109b82102190602c041071a020180b0180420e250403016030096dc4a08059740602113bf0180b0180802107
  | 7, 2, 12 => 0x128200c0c0580802e6a0602c06010a041c100c01a98021009b8301603014042810704204180b0199c20e250400c04011104dc100c0580c0500083820320c00874202a70902018030100420e0848030160301041c320c01004281009b820600c010402609713020180b2e80820e0c0597406670a041cee080580c0422083820180b00840125e7
  | 7, 2, 13 => 0x4030c6030100426e0805804ce2208025c4a080c8c0180b013820d60b010882009735094100c0580412e7712820320c05809c4a0818030060209ba54100c0580c041070617406020e85020e2504030160133885c100c0580c0503083894100c0580c025e712820186b0580842e080600c040108409c4a080c82c04011139dc4a080600c04137
  | 7, 2, 14 => 0x4008021d1104012e0c05808027d0a041c100c01ab8021009b894106b0580c042270c83016013385020e19061ac16020a041c10300602cce1004b820c0190580844107128201802008843ae0c0580c021408015c100f059480401083898100c0100420137040301602080f812e0c01804ce140804dc100c05c100602083820c00c0580c22107
  | 7, 2, 15 => 0x402c0401110406ae250400c04010e889c4a080602c5a0200b821a81906008021070c83004010e85020e080602c060200b81c100c05808ec1004b89410300602c06677040c018020e84012e080602e0c0200841c620b0180802100038201905018080210712820180b018087ce7712820180b0199dc180b5d8080214083894100b01804ce227
  | 7, 3, 0 => 0x12820180b01808ece08180301602080d5c4a081803006020eb894100c059f80401704030f60b0084012e080602c060270841c4c080602c02670839dc4a080600c041d712820180b2e80c54e08038307a0108025c4c08061ac1602083830d60b0199c281070403006a60087420e2504030160308841c100c319ac16030138201e0b2e80c04107
  | 7, 3, 1 => 0x40300602080ec26e77040301603080a9c4a08061ec160300b8484a0806008022170403016030100616e260403004010e841c4a08060f4165d01b83006013387428107128200e0c1e80c02e00040303e0b018418100c3180c04010eb82018010804c122a704428de0c0580820e080600c040184841c11080602c0602083820180b01c1c02107
  | 7, 3, 2 => 0x4030d60b0802454e1212820060200889c10810602c041004b8a0620b01004421073b820183d0580c20e2504064180b008a9c100c05974044b0838c0180b01844281071282018030084c54e080600c040186841c100f01808021009b8201803570043a10704430180b0100434e0807838060200841c1089060080221083820180b0180802e77
  | 7, 3, 3 => 0x12820186b0580c54e0c01004281009825c100c0580c0510083820600c1b00c041070403cd60b0180820e2504204180b01809c180b011d84214083820180b87808021075803016030085020e0830064180b080a9c4a080c8307a0b00b8484a08180300602704030160300c3820e081b00c040111041c2477128201803013894180b2e80c04147
  | 7, 3, 4 => 0x1282018030087454e9513020180b01041c100c3202c0421083894180301004281373b894100c0580812e080780c04010e841c1086058b404010bb820c019060f4161071282016020088812e080600c041d080edcee0c0580c0414083821980b018084410704218180b018040ae0806008024b0804dc242604030040108382018010e840122a7
  | 7, 3, 5 => 0x40307a0b008406ae080602c046208069c180b0099c281004b820160301006241770403016030144420e0c3582c041408025c4a080602c06a600b820600c018e40410704030c60b0100412e2566820180301005c101c0602c0401083894320c058080214712820600c0580812e08018e4040111041c1603011d84414083820180b0084054357
  | 7, 3, 6 => 0x402c060200c5420e1924030160200841c100c010043a4b083820180b01c50205e704030060200c4c20e0c0c02c060200841c4c2504030160200b894180b01804ce14710020180b0184420e0c010043a1408025c4a0c3582c06020a3820180b01808203770419016030108820e600c83016020a041c100c05804ce4b083820186b0580896107
  | 7, 3, 7 => 0x40307a3a0580c20e08060d80601080a9c100c0580c020d02b820180b011c0421078b820180b0100420e8b09094100c01809c2425040300601153830160200850203571283006020087428e08060d806c000841c106d0600c041009b80010190602c2210606060162d0100420e2504030160357005c100c8b0f41603083800100c0184420136
  | 7, 3, 8 => 0x12820180b0082454e0801004447d0804dc100c0580c02108cb820320c05809e210704031980b0184054e080782c040108025c10060580802100bb821120c1e80c021070402c04011104034e080602c04101d825c100c0580c04107f38484a08060f40601704180180b0187820e088c030160200841c180b01b000214083822140c0580c04107
  | 7, 3, 9 => 0x909418030100428e25040307a0b00825cd4080602c0601083894100f0580c040170403016030140420e28188f4160300841c100c018e40210153800100c018443a1060602c06760a04054e25040301603010edc100c01970021009ba4c24250403006017040301c032e00420e0818030160208069c100c8d02c0601083820320c0700802107
  | 7, 3, 10 => 0x9047c180b0180802e310580c04018f041c100c3202c0610153820180b00884b6107041ac1602111f420e0806038060133841c100c0580c051d083a50180b0180828107060f416033b05020e080618c171c01005c1836018080214083a241803010042810704030ba0301040a8e083083006020804dc100c0580c051b083820da0c018083a107
  | 7, 3, 11 => 0x100200874447d083894180b010042809704030060200c8820e0c6602c06020a041d74080602c0401083c8418c80580c02107
  | 8, 0, 0 => 0x2019260580c040108400010860602c5a020084200008060c40602008402700000020600c0580c22107000201603010044525084000100c05c90060200842000c9040307a0b01804210000002018030099c3a10700484100c059740602084000100c1882cba0301042000230602c0602008502100000020186b0580cce10700020180b01c8c0401084000110c0c830160200842000080602c060200bd02100000020320c010043a107
  | 8, 0, 1 => 0x9440080602c060200c0001019060f4160300842000003b820180b0180820e0004030626b0580c0410800021d00c0580c0401084000000806008021009825c006a040301603010042100004030160301006241080000010b00602c0601083800183d0580c04010a04200020040301602008401300004064180b01804202a8003a810300602c060208400242080c8301602008420000012820180b2e80c04e009082018030100420138
  | 8, 0, 2 => 0x4a080602c060133b800000806008021d08025c000012820186b0580c04e0000020c0190602c0410700064180b01808021408400000080602c026708025c0121040300602008742100000020186b058082009700020180b018080210004000002504064180b01005c0008060c40602008742100004030f80b2e80c0410800020180b01808021002c00000250403006020084dc00080602c060200c9c2100090820186b0580c04108
  | 8, 0, 3 => 0xa0100b018080222084000100c1882c040108026000080600c04010805c27000128223e0c0580c0401800022500c01808021009c00242089403016030084200008061f016030099c2100014020180b0100442108001a84a080602c060108400000080602c0401080d5c0026040301603010042100000094100c01808021d700020180b01ca40401084000100c0597406020805e0000894030165d018082100004064187c0580802108
  | 8, 0, 4 => 0x22500c01808021d08400000281882c060200841c002590820180b018080300004064180b01004201a800020186b0580c04100bc00240080602c060200842000080602d2403570042100000021120c018080210700022500c3582c06020840005008180301603010420002504030620b0180803000000484a080600c04017003484a080602c060200c000100c0580c04019584200121040301602008401300095020180b0180802108
  | 8, 0, 5 => 0x20c0300602c0602084000180b01808021450842000080602cba03010502100004031986b0580c0410800094100c058080221084000100c0580c040125842000080602c060200cb421000040c0180b9600c0410800020180b2e80c0422084000000c0580c04760a041c000805cb0060200888210001282018d10580c04018000004a080602c040104b800100c1e82c06012d842000080600c04010e8402f0000002018cc0580c04107
  | 8, 0, 6 => 0x20180b0180802c20840012e08061ac16030104200025040c0180b018082100097020180b018080210800020180301004281009c000ee25040301603010420002504030f80b01808030001282016030100444108000a0100c0580c0210154000100c0180802220804e000f704064180b01004210004b820320c05808021080002102070602c0602084000100c3e02c0401080260000004030c80b0180820e004b82018030100420138
  | 8, 0, 7 => 0x20180b01808031e0840004a089403016030100600000040301603011c020e0000020de0c05808021070025c100c01808021d084000100c05cbc060200842000000403016020084034e0004030d60b018084410800020180b01004201704c00011280602c040108026000080618c1603010042100064820180b018080210800020183d6402c06010840005008060f4160300842000970403016030099c2100004064180b0100428108
  | 8, 0, 8 => 0x30172c01808021408400010860600c04010804e00008061f01603550042100012820180b01804202a8004c4100c0580c040108400260080602c06020084200008060f4172c018042100004218180b2e80c04108000201803010043a14084000500c0580c04010a042000080600c04010e8882100009020180b018080210800094100c0580c04010bc000100c0580c02670a042000000403016710100420e0004030d60b0180828108
  | 8, 0, 9 => 0x8010300602c0602084000100c05974060208036000080602c0401110401300004218180b01804ce10800000100301004441009b8001086061ac160301042000200402c0602008882100004064180b490080210800020189201808021009c000100c0580c0401082ce00025040307a0b018042100000020180200884201370002032860602c040108400000080602c06012d841c00000402cba030108820e0010020180b0100442108
  | 8, 0, 10 => 0x94100c0580c0401114000100c3582d2403010420000843030060200874210000002032300602c0410700020180b01004281004c0004a0c0580c04010a042000080602c060200cc821000040301603010064a1080000010300600c041009b80000080602c026710841c000004030160300840bce0000020186b0580842107000001019058080222083800000803030160200841c00080c8315e0b010042100012a5c100c0580c04018
  | 8, 0, 11 => 0x100c0580c04101f3800100c4900c04010e842000080600c040108034270000002016030099c441070002018af0580c0267084000100c0580e68020084200000041ac16030108820e0012820180b018080214800000d42504030160300b80266080602c060200842000800403016030100421000000201802008843a1070002018c41e82c06010840004608062bc06020084200008063b01603010042100004030169201804ce108
  | 8, 0, 12 => 0x2018310580802210840000008061ec160300841c0000040307a0b2e80c20e00044d4180b0180802108000001007060f40601083800100c0580c02670803600008061ac1603010401b00000020180b01808ec1070000010300600c041d08380000080602cba03080a9c00080602c060200bc0210000602c06020085020f38000001003010043a22083800100c0597c04380084200000040c0180b0199c20e0004064180b01004200d8
  | 8, 0, 13 => 0x10810602c060208380010070c8301602008420002504218180b01808030009082016030100444108000001019060f41601083800000c0597406020a041c0020040307a0b018042100004030165d0197c04108000210c0c05808021004c00000080c8301601080a9c0121040301602008842100000020180300840262a7000201803010043a1006c000100c0580c04012d8420002004030160300840550000401c180b2e80c04108
  | 8, 0, 14 => 0x320c058080214083800000818030160208025c00000403006010e84054e00000300602008502013700020180b0180a6c0108400010190602cbe020084200025040301692018080300011820180b2e80c041080008c10070600c0401084000000805808022208025c00200602c0602008502100004030065f010042013800020180b0180802107c40024208180301603010420000012820180b0100442e0000020186b0580c202a7
  | 8, 0, 15 => 0x8c10190602c0401084000000c3582c06020a041c000004030c60b0180802e00064e01603010042810800020180b01004200d04c000100c3582c065f01042000080602e6e0301004210000009410300602c0602700020187c058080221084000007712820180b01809c0008063201603010042100000094100b018080222700094100c5782c060200c0001081061ac1603010420006a12820180b01808030000401c180b01804ce108
  | 8, 1, 0 => 0x2018311e82c0601084000100c0580802210805e00008064e816030100421000044e4180b01808021080008c100c0580c026708400011280602c0401108420000818030f80b0180821000000300602008742810700020183d0597406020840001007060f4060200842000083e02c0602008882100012820180b01808020d80002018032f808021d08400010190602c0401258420000013020180b0100420e000003016030099c28107
  | 8, 1, 1 => 0x484180b0180802140840010c0c0c02c060200842000080602c060200cf0210000401c180b010042009800030620b0180802140840000008060f4160108025c000012820180b0180454e00000201e0b01808021070008010860602c060200c00000080602c0602080edc0008270301603010042100004064183d058080210800484100c1e82c060108400000080602c0210048a9c002612820180b018080300004032766b0580c04108
  | 8, 1, 2 => 0x4a0c0580c04010a3800100c6202c060200842000080602c060200841e700010030160301004200d800094100c0580cbe0200c00000080602c040125841c012012820180b018080300004030f80b01804202a8004f4100c0580c0401084000000c05808021408025c4608060c416030100421200040641803010042013800020180b2f808021004c00050080602c06a600842000250401c180b018080300000094100c1e82c06017
  | 8, 1, 3 => 0x22500c1e82c0601084000000004030160308841800089f8301603010042100004218160301004201780025c10300602c0602084000187c0580c04010a042000080c8300602008742100004030160200884281080009446080602c060200c0012e080580c04011104200020040301603010041b000040301602008844410800020320c0580c02670840001019061ac160301042000080580c0401110427d00011820180b0100420098
  | 8, 1, 4 => 0x10610602c0602083800100c0c02c06020084200008060f4e40b018042100013094100c058080210800094100c1e82c060200c00000080580802223e841c00080602c060200d04210000602c060200850201780002018032f8091c01084002500c0580c04010a04200008060f416020084013000040c0180b0180828108000301740018080214084000100b0180802220a04200000041b4180b0180820e00040307a0b0180420178
  | 8, 1, 5 => 0x20183d0580c0222084000000805808022111041c00080602c06010a040550000002018030100420547000210c0b018080222084000110c0602c06020084200097040307a0b018042100012820320c0580c04018000226a190602c0401084001440c0580c04010a04200097040301603008405500004224180b0180802108000210c0c058080221084000100c9c02c0602008420000c1882c0602008401b00009094100c0580c04018
  | 8, 1, 6 => 0x10300580c0422083800001204030060200841c0008180315e0b018082100004030160200884200d800348100c0580c0401084000180b0180802220a042000085782c06020088821000040c0180b4900c041080025c180b018080214084000100c1e82c06010a0420002804030165d01808210000402d240301004441080000010300602c0421083800111f0602c0602008420000830064180b0180821000040c10c0c0580c04108
  | 8, 1, 7 => 0x30160301005e81408400010860602c0601080aa000280403016030099c2100014020186b0580c041080002019460580c040108400010860602c06c00084200008180301603010401b000a2820186b0580c0410800020180b018080210a24000100b0180802220803600008558301603010042100014020320c05808021080002019433582c060208400284080602c06020084200000040301603011cc20e001402018030100420138
  | 8, 1, 8 => 0x2018af0580c021015400010070602c04011084200008064987a0b018042100000020183d05804421070008c100c05aec0401084000000830030160301041c002504030165d01808210000406c180b018080210800020180b4900c02101540001086060f416030084200028040300602008742100004064180b960080210800030160391808021408400000080602c0221080a9c0008064b00602008402700090820180b9600c02108
  | 8, 1, 9 => 0x200e0b0180802220840004a080600c04010804e000000403016030121420e00000207a0b018044410700021d00c1e82c0601084000100c0597c040110842000860602c06020085021000a3820180b018080210800000400c0580c040106b8000008180301603080a9c00080c938180b010042100004030d60b9600c0410800080100f0580c0401084000100c1e82d24030084200008430306c03010042100000020160300888202a7
  | 8, 1, 10 => 0x8c100c058080221084000000b0180802220a041c000c5782c060200850210000402c065f01004441080002102300602c0602084000100c0580c0210068aa00008060f41603008400b0000602d24030100428108000217a300602c0602084000100718030160301042000080602e8003010042100000020600c1e82c061070009410190602c0401084000100c9600c04010e842000000602c04011085020e0004030f80b3f00802108
  | 8, 1, 11 => 0x30160301004281006c000106f0602c060200842000080602c06020084035000128a0100c0580c0401800080100c05948040108400046080580c040111042000080602c06020084179000128201803010043a108000a0100c05808021004c00000300602c06020a041c00250403016030099c210000403124031c8080210800020183d0580c021006c0004a08061ac160301042000081803016032f80821000000210c0b0180802177
  | 8, 1, 12 => 0x80100c0700c0401084000103d0580c0401110420002504030172c018080300009094100c01808021080000010190602cba02083800100c0580c0401084fa0000004030ba030104026e000401c180b01804202a8000227e190602c0401084000100c1e82c0401108420002004030165d018082100000030300b0180802107000004c2504030160200b800100c059c406020084200023040c0180b018082100004288180b0180802108
  | 8, 1, 13 => 0x100c2e80c041d08380050081882c0602008420000035020180b0180420e00038301603010042810800000183d0580c021408380011480602c06020084200025040301602008401300000020320c010042013700080100c0580cb801084000100c1e82c065f008420000004030165d0199c20e0010020320c058080210800020600c1e82c0602084001ee080602c06020084200020040300602008402700000030160300850202a7
  | 8, 1, 14 => 0x97040315e0b0100421000100201803010043a1080002032300602c060208400000080c830160133841c0149040301603010042100000020320c3582c0410700000100c0580c021002b800100c0580c04760a0420000c0580cbe0200850210000002018030099c2013700020320b01808022208400040080602c0601338420002004030d60b018082100011820180b01804202a8
  | 9, 0, 0 => 0x14020180b018080210804064180b0180802108040307a0b018080210811820180b018080210800030160301004281070403016032f808021080401c180b018080210800020183d0580c0210700020180b01804202a704030160301004200d800020600c0580c041070002016030100444107040315e0b0180802108040301692018080210800020180b010044210704218180b0180802108
  | 9, 0, 1 => 0x403016030100420178044a0180b018080210804030f80b018080210800094100c0580c0401700020180b010042009790820180b018080210804030620b0180802108000201803010043a10700020180b01804ce10700020186b0580c0410700020320c0580802107000201803010042013710020180b018080210800020180b2e80c0410712820180b018080210804030172c0180802108
  | 9, 0, 2 => 0x40301603010042810804030160301004441084b820180b0180802108
  | 10, 0, 0 => 0x20180b0180802107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0x1fffffe000ffff0007fffffff800fff000ffc00000003ffffffc3c00007fffe1c000000000000000000003ffc000000000000000000001f80001ff8ff00ff07f807e07f80000fc0fc3f8787873c3c3cf303c71c71c719b333333599999655fffffc000000000000000000000
  | 0, 1 => 0x1ffe000000000000000000000000000fff0007fff800000000003ff8000000000000000000000000003ffc0000000000000fffffff0000001ffe000ffff0007fff8007800000fffe030000000000000000007e00007fe0000000000000001ffc000000001fffffff00000000
  | 0, 2 => 0x1ffe000000000000000000000000000fc0fc3e0606063c3c3cf30000007fffe1f3333031ffffe79e003ffffffffe0000000ffffffff000001ffe000000000000000000000000fff0007ffffffffffffffc00000700701b0303031e1e1e791fffffffffffe000000000000000
  | 0, 3 => 0x1fffc06ffffc0c7ffff9e7800000e00fc378607863c3c3cf33fffff8007ffc0003ffe0001ffe0003ffc003ff1fe01fe000000000fffffe00000000000007ffffff8000fff000ffc0000000000000000007ff8007fe3fc03fc1ffffffffffc000000000000000000000000
  | 0, 4 => 0x1c01c06ccccccd7ffffffd000fc0000ffc7ffffffffffffffc000000000003ffffffffffffffe00000380380d8181818c0c0c308ffe001ffe000fffffffffff8007fff000fffffffffffffc0000003fff81ffff801c03fc03e01fe07e1fffffffffffffffffff00000000
  | 0, 5 => 0x1c01c06c0c0c0c787879e4078fffffffff0000000000000000007e00007fe00000001fe01f80000000380380dfffffffffffffff001ffe000000fffffff80000007f80000fc0fc38000000000000000000007e07e1f030303181818611fffffc000001ffffffffffffff0
  | 0, 6 => 0xf1fffc71ffe000000000000000000000fff00000000003fffc0003ff81ffff801c0000000000000001ffffc0000f1fffffffffffffff001ffffffffffffffff80000000000000fc0e0378786063c3c3cf300000000000000000000000000001e3fff8e38cd999999afffffffa
  | 0, 7 => 0xf0001ffe000ffffccd7fff8007878e38fffe330000000000000003c00007fffe1fffffc39ffffe79e0000038e3f0dff99e18fffff3cf0f1fffc71c66000000000000000000000e38e0366666063ffffcf28000007ff8003fc00001fe00001e003f00003ff1e001e00f000f00c
  | 0, 8 => 0xffe000000000ccccccd00000000078ffffffe3300000000000000003c0000000003ffffff400000000000003ffc0019998000ffff000a000001f81f87f0f0c0c787879e6000000ffffff800000000000003c00000700701bc3c3c39e1e1e7981e3fe3fffffc000000000000000
  | 0, 9 => 0xffe00000000000000007fffffff8000000000007f807f8000000003fffff8007fe0000000000000000000003f03f0fe181e18f0f0f3ccffe001ffe00700ff00f80000000000000ffffc3ffffe063ffffcf3c007e00007fe3fc03c01fe01e01fffc000000001fe01fe000000000
  | 0, 10 => 0x1c01f86c0c0c0c60606184000000e00fc360606063c3c3cf20000007fffe1bffffc31ffffe79ffffffc003ffe000000000000000fffffe0003f900003f380000618000fc0000ffc7f807f8000000000000007e07e1f0303031e1e1e798000003f03f0e000000000000000
  | 0, 11 => 0xfffffffffffff0f0f0e787879e607ffff03f03c00000000000000003c7fc71c7ffbff33ff5ff99fe5fe00003f03f0fe1e1e1c000000000ffffe00007800000f180000618078fc0000ffc7fe67febfc03f03c000007ff8003fc00001fffe001fe1c000000732000066500000000
  | 0, 12 => 0xffffe07e0780f0f0f187878619878e38e38e337fe67feb33332cabff8000000003ffffffe0000001e1e0000000001ffff99a00000000ffffffffffff000000000000000078fffe38fff6666666b33332ca83c00000000033333334000000001e3fff8e3ffdff99ffaffffffff
  | 0, 13 => 0x1f80001ff8ff00ff07f807e07f80000fc0fc3f8787873fffffffc3c71c71c719b333333599999655e00003f03f0fffffffff0f0f3cc0f1c71fffc66ffffccd7fffe597f80000fc0fc3fffffffffffffffc3ffff80000003c3c3c61e1e18601e38fffff8cf999999accffcbfa
  | 0, 14 => 0xf1c71c71c66fffffffffffffff878fffffffffe666666bfffffffc3c7ffffff19b3333335999996541e3ffffff8cc0000000fffffff0f0e38e000399000033280001a6800000000000000000003ffffcf00007ff8007fe3fc03fc1fe01f81e1e3fff8e38cd999999acccccb2a
  | 0, 15 => 0xffe07fffe00700ff00f80000000000fc0000ffc7f800003fc00003c000000007fe3fc03fc00000001ffffffffffffffffe000ffff000ff00001ffff87ffff0007fff8007f80000000fc380000000000000003c0007fff19bffff3340000001e000000000001fe01fe0ffff000f
  | 1, 0 => 0xf1fffffffffffffccd7fffffffffffffffffff80000003ffffffc3c38000e38e64cccccca0000000bffc000000001fffe00000000000f00001ffff8700000007ffff9e0000fff000ffc7ffffffffffffffc3c7ffffff19bffff335fffffffe003ffffffffffffffffffffffff
  | 1, 1 => 0xffe07fffe0070000000007f81f8000000fff00078780003c3c00033c38038000004000000a000001a01e3ffffffffffffffffffffffff0f1c71fffc66ffffffffffffffff80000ffffc3fffff873ffffcf3c000007ff8003fffc001fffe001e1e38e38e38cdfffffffcccccb2a
  | 1, 2 => 0xffff80001ff8fffffffff807e0787ffff03f03c078007803c00300c3c7fc71c7ffbffffffffffffffe1e3fffffffff999999afffffffff00001ffff87fffffffffffffffffffffffffffff807f83fc03f03c3ffff80001e00003ffe0001ffe01e0000000001fffffff00000000
  | 1, 3 => 0xfffffffe078ffff0007fff8007800fff000ffc7f800003fffc003c3c7fff1c719bffffffffffffffe003ffffffffe0000000fffffff0f00001f81f87ffffffff87879e7878fff0000007fffe66bffffffc0007ffffffffffffffffffffffffe00003f03f0fe1e1e1cfffffffc
  | 1, 4 => 0xffffffffffffffff8000000000078787873c3c3cf003c71c71c719bffff33599999655e00003f03f0fffe1ffcf0f0f3cc0f1ffffffffeffffffd7fffffff800fffffffff80000003fffffffc007ff80000000000001ffffffe01e38e38e38cd9999fffccccfffa
  | 1, 5 => 0x1f81fffff8ffffff07ffffe07f80000fc0fc3f8007803c003c0303c7fffffffffff33ff5fffffffe1e0000000001ff99ffa00000000000000000000ffff00000000000780000fc0fc3f8780003c3c000303c71c7fff19bffff335ffff965ffffffc003ffe0001fff0000fff0
  | 1, 6 => 0x1f80001ff8000000000000000078e38e38e336666666bffffffe83c7fff1c7ffbff33ff5ff99fe5e1e3fff8ff8fd999999acfcfcf3bffe001ffe000000000000000000000000fff0007fff8003ffffffffff81ffff801c03fc03e01fe07e1e00003f03f0fe1e1e1cf0f0f3cc
  | 1, 7 => 0xf00001f81f87f0f0ffff8787ffe7ff000fff003fffffffc0000003fffffffffffff3333335fffffff5ffc003f03f0e000000000000000000000000000ff00ff07f800007800fc0000ffc7ffffffffc03f03c3c7fff1c7ffb3333335fffffff5e00003ffff0fffffe1c00000000
  | 1, 8 => 0xffffe07e078000000007878618000fc0000ffc7f807f83ffffff3fff81ffff801c03fc00001fe0001ffffffffffffffffe1cfffff3cf0f1c71c71c66fffffffe666659780000000000000000003ffffffffc00007e07e1c0000001e1e1e799e00003f03f0e0000000f0f0f3c0
  | 1, 9 => 0xf0000000000ffffffd00000000078ffffffe337fffe66bffff2cbc000007ff8003ffffffffffe001e1e3fe3fffffdffffffaffffff2f0ffffe07e0780f0f00007878001800fff000fffff807f83fc03ffffff8007fffe1ffffffffffffe79fe00000000001ffffe1c00000000
  | 1, 10 => 0x1f80001ff8ff00fffff807ffffff000fff0038000000000000003c00007e07e1fffffc39e1e1e798000003ffc001fffffe0ffff000f0f1ffffffc66ffff0007fff8007800fff0000007ffffffffffffffc0000000000000000001ffffffe0000003ffc001fffe1e3ffff0c3f
  | 1, 11 => 0x1ffe00000000000007ffffffff870001c71cc8000000000000003ff8007ff800003fc03e01fe0000003ffc003ff1fe01fe0ffffffff001f80001ff8000000000000000000fc0000ffc7f807f83fffffffc007e00007fe3fc3ffc7fe1ff87e000000000001fffffffffffffff
  | 1, 12 => 0xf01f81ffffff0000000000000007871c70001cc80000000000000000000000000000000001ffffe780000000000001fffe000ffff000f001f80001ff8ffffff07f807e07fff000fff003807f807c03fc0fc03fffff1c71fb33333f799999e75ffc003ffff0e000000000000000
  | 1, 13 => 0xf1f80001ff8ffffffd7f807e07fff03ffff0038078007003c00f00000007ff8000000000000000000003fffffc001fffe000ffff000f0f1fffc71c66ccccccd7ffffffd7fffffe38e337fffffffffffffe8000007ff80000000001fffe001fe03fffffff0fffffe1cffffffff
  | 1, 14 => 0xfffffe001ff8fffffffffffffff878ff8ffffff7f807f83fc03f03c007ff8007fe3c003c01e1e1e799fffffffffffe0000000ffffffff001fffffffff000000000000000780000ffffc3ff807803fc03c03fc38000e3800400cc00a00000001ffc000003ffe0001fff00000000
  | 1, 15 => 0x1ffe000ffff0007fffffff878fffffffff8000000000000000007e00007fe00000001fe01f81fffc000000001e1e1e1c00000000f0e000000000000033280000000000000fff0007ffffffffffc003fc00007e07e1fc3ffc3fe1ffe7f8003fffffc000000000000000000
  | 2, 0 => 0xf00001fffffff0f0f0e787879e7800fc0000ffc7f807f83fffffffc000007ff8003fffc03ffffe07fe1e3fff8e3ffdfe01fe0ff00fc0f0f1c71ffffffccccccd66666597800000fff00000000000000000003c7fffffffff3333335999996541e38e38e38cd9f9f9fbcfcfcf3b
  | 2, 1 => 0x1f80001ff8fffffffff807e0787ffff03f03c0787878c00000003fffff8007ffc0003c380001e781fffffffffffffe01fe0ffffffffffffffffe000000000000000000078ff8e38fff7fe67febff33fcbffffff8007ffc00000000001ffe01e0000000001ffff99a00000000
  | 2, 2 => 0xffe001ffe007fffffffffffffff878e38e38e336666666bffffefabff8007ffffffffffffe000000001fffff8ff8fd999999acccccb2afffffe001fff0000fff800000000000000000007ffffffc0000003c3c71c71c719b33ff33f99ff97f41e38e38e38cd999999affffffff
  | 2, 3 => 0xfffffff80000000000000ffffff800000000000003fc38000000000cccccca00000000003f00003ff00000000000000000f1fffc71fffccccccd66667ffd7800000000007ffff873ffffcf003ffff80001e0000000000000001ffffffffc00e0000000fffffff0
  | 2, 4 => 0x7fffe0070000000007f81f8780fc0fffffffffffff3ffffff3fff8000000003ffffffe00000001ffc000000001fffe00000000000f01ffffffffff0f0f0e7fffffffffffff000fff80007f800003f003ff8007e07e1ffffffffe1e1e799ffc000000001fffffffffffffff
  | 2, 5 => 0xffff80001ff8ff00ff07f807e07ffffc0fffffc7ffffffffffff03c00000000000003fc03e01fe07e1e03f03f03fffffe1ffcfff0ffcf001ffe07e078000000007878619ffffff0000007ffffffc00000003ff8007e07e1fc3c3c39e1e1e799e03ffff03f0fe1e1e1cfffffffc
  | 2, 6 => 0xfffffffffffffff0ffe7ff87fe7fff0000000007878787000000003c07fffe07fffffc3ff9ffffffffffc000000001fe01fe000000000fffffff81f87ffffffffffffffe0000000000000787878c3c3c30cfffffffffffffffffffffe01f81ffffffffffffffffffffffff000f
  | 2, 7 => 0x1ffffffff8ffffff07ffffffffff000ffffff8000000000000003ffffffff8003ffffffffffffffe003ffc003ffe00000000000fff0ff1c71ffffe7fffffcf7ffffdf7fff000fff0007fff8003fffc003fffffffffffffc3c3c39fffffff8003ffffffffffffe000ffffffff
  | 2, 8 => 0xffff81f81fffffffffffff87fe7ffffffffffffffffff83fffff03ffff1c7fff19bfffffffffff965fffff00003ff0000000000000000ffffffffffffffffccd7fffe597ffffffffffffffffffffffffffc00000000000000003ffe0001ffe0003ffffffffffe01fe0ffffffff
  | 2, 9 => 0x3fffffffffffffffffffe1e1e799fffffffffffffffe000ffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccdfffffedabffff557ffffffffd55fff6dbffdffaaffbfffffffffd536dffffebeaaaa8215555451f99b6dbffc951fffeaafffff5d7f223f80493ff8ff00ff07f807e07f88249fc0fc3f8787873c3c3cf307c71c71c719b333333599999655ffffff6db6af5555550aaaaa280
  | 0, 1 => 0x889ffe9249035555557fffffff8222492fff2547fff8003fffc003fffc924924952aaaaaa000000001113ffd249206aaaaaaffffffff0444925ffe4a8ffff0007fff8007eaa6dbfffed7d5554042aaaa8a3c88fe0124ffe2a802a815401401fffe4924924a9fffffff55555d70
  | 0, 2 => 0x889ffe924903000000055555140088249ec0ec3e060606383838e305436df7df6bf3333031ddddc71e001b6db6db560000000aaaaa28f444925ffe4a8aaaa00055550007a22492fff2547fffaabffffd75fe44124f40741f4343439e1e1e791ffffffffffff5555550aaaaa28f
  | 0, 3 => 0xd54db7fffdafffffd0e7ffff9e7d88249ec0fc3f8687873c3c3cf32eedb68006d5c0003ffe0001ffe1557ffdb6fff7feabfefffffffffffffffb6db57ffffffffffffff8555fff6dbffdd5005502aaaa8a3eaafffb6dffeffd57fdfffffffffffe4924924a9fffffff55555d70
  | 0, 4 => 0x910493d01d07d5d5d5ffafafffc111fc0249ffc7faaffbffd57f5fc000000000001555555eaaaabae1220927a03a0f8181818e0e0e388fffb6dfff6fcfffffffffffaebfbbb000b6db7e555555400000003f7701fedb001c03fc03e01fe07e1fffffffffffffffffffffffffff
  | 0, 5 => 0x110493d01d07c0c0c0c707071c47fffffffffffd5555542aaaa8a3c88fe0124ffe3fc03fc1fe01f81f220927a03a0fabababff5f5fff8889ffe924903000000055555140788249fc0fc3d050504282828a3044124f60761f0303031c1c1c719ffffff6db6afffffffffffffff0
  | 0, 6 => 0xbfbfffdf7fffaa88aa855555147a22492fff2547fff8003fffc003f7701fedb001c02a8020015405001564900000a0aaaabef55555d70000db6db6dab5555557ffffffffe88249fc0ec3f8786873c3c3cf32224920000001555555eaaaabae13f3fffaebacfbbbbbbffffffffa
  | 0, 7 => 0xdfdb6dfff4ecffffddfffffaebfafaebafffe7755554442aaaa083fd536dffffebfffffc39ffffe79f6a1b6fbeff5fffbbe1cfffff3cf9f9fffd75d678888888555551454a86dbebae93eeeee873ffffcf29112497ff92a3fea8001ff54001e447f00927ff1f401f40fa00f00f
  | 0, 8 => 0xfff249249254fffffffaaaaaeb86feffffffef7d5554442aaaa8a3fffc924924953ffffffeaaaabae088924bffc951fffe000ffff000f510493f81d87f0f0c0c787871c64449242492542aaaaabd555575fe44124f40741f4343439e1e1e790feffebfffffd5555550aaaaa20f
  | 0, 9 => 0xfff249249254aaaaaa8000000005559240009287faaffbd555575c3fffffffffffeaaaaaa15555451e620927b03f0fe181e18f0e0f38c55400124800400aa008000000002aa6dbfffed7ffffe063ffff8e3c88fe0124ffe3fc03e81fe01e01fffe4924924a9fffffff55555d70
  | 0, 10 => 0xb10493d81f87e0c0e0c707071c6588249ec0fc3f8687873c3c3cf33d536dffffebfffffc39ffffe79f776db40036ae00015500000a2802ab24800025000002f180000618111fc0249ffc7f807f83fc03f03e44124f60761f4343439e1e1e798220927b03b0f0101010a0a0a28c
  | 0, 11 => 0xfffffffffffffafafae7d7d79e7877db603f03c050505002828000cfcffc73cfffbff33ff5ff99fe5fe20927f03f0fe1e1e1cf0f0f3cc0ab24800005000000f1800006185fdfe4a69ffe7feefffffd57f5fd112497ff92a3fffc001fffe001e404000000420000044000000000
  | 0, 12 => 0xefb6c07e0780f0f0f187878619dfdf3ce38f3b7feeffff77777debffc924924953ffffffeaaaabae0bea082492089ffff99a55554920fffffffffffffffffffffffffffdfdfffefbffff766776bbbbbaebe7e4924104113777777eaaaabae17f7fffbeffffffbbfffffffffff
  | 0, 13 => 0xaabfc8493ff8ff55ff7ffaafebff88249fc0fc3f8787873c3c3cf327e79e71c719b777777fbbbbbef5e20927f03f0febebebff5f5fffc5f5d75fffceeffffccd7fffe597f88249fc0fc3fafafaffd7d7fff03bedb01b01403c3c3c61e1e18603e38efaeb8cf999999acceecbaa
  | 0, 14 => 0x1f1c71c71c66ddddddfeeeeefbd0f8efbefbef7e666666bbbbbaebf7f7ffffff7bfbbbb335ddddd75fbfbffffffbdfffffbbfffffffffa0a28a000311000033280001a684006db492481aaaaa833ffffcf02aafffb6dffeffc03fc1ff55fd1f3f3fffaebacf999999aeeeeebaa
  | 0, 15 => 0xddc07fb6c00700ff00f807f81f8111fc0249ffc7f805503fc02803c88800124dbe2a802a800000001fffffffffffffffff550ffffa28ff54db7ffffafffffa087fffd147d88249000d838000504000028a015d0005b6d3b2aaaa2200000001f5576d9b6edf1feabfefffff5d7f
  | 1, 0 => 0x5f5df7fffdefffffccd7ffff5d7fffffffffffffffffffffffffffd818000a28a6088888800000000bffe4924924a9fffffff55555d70f54db7ffffaffffff0e7ffff9e7d55fff6dbffdffaaffbfffffffff7f7ffffff7bfffff77ffffffffe001b6db6db56aaaaaafffffffff
  | 1, 1 => 0xddc07fb6c00700ff00f807f81f8222492fff2547d7d0003ebe8003e020028000004000000a000001a03e3befbefbdfbbbbbbfffffffff5f5d75fffceeffffddfffffefbffeefffffffd7fffffaffffffffff336db7ff92a3fffd55ffffebafe3e38e38e38cdbbbbbbfdddddf7a
  | 1, 2 => 0xffffc96dbffcfffffffffaafebf877db603f03c078507803c28300cfcffc73cfffbff77fffffbbfeff3f3fffbefbdfbbbbbbffffffffff54db7ffffaffffff5fffffffffffffffffffffffd57fc3feabfa3c2ac92000014000017de0000bae03e2082082089bbbbbbf55555d70
  | 1, 3 => 0x4efb6dffe4f8ffff0a07fff8007d55fff6dbffdffaad503fffe8a3e7e7fff5d759f777777ffffffff4001b6db6db560000000aaaaa28ff10493f81f87f0f0f0e787879e66fefffdb6ca3ffffeeffffffffc00036db6db6ac00000015555451fe20927f03f0febebebff5f5fffc
  | 1, 4 => 0x8892480000005555557aaaaaeb8788249d80d83f8787873c3c3cf037f79e79e719bffff77fbbbbbef5f76db7f03fafffebffff5f5fffcfffffffffffffffffffffffffffc44fff6db6d5aaaaaabffffffffc0036da49240c0000001555545003e38e38e38cd9999bbfccccdf7a
  | 1, 5 => 0x667fa5fffff8ffffff07ffffe07f88249fc0fc3f8507843c283ca30fcffdf7dffffff33ff5ffddff5f7f64920824a9ffbbfff55555d70ccd249248000ffff557aaaaaeb8788249fc0fc3f8785043c3c28a337f7df7fff3bbffff77fffffbefe6649240036ae00015500000a280
  | 1, 6 => 0xaabfc8493ff8ff55ff7ffaafebf8f8e38e38e336eeeeeff77777deafeffff7dffffff33ff5ffddff5e3e3aeb8ef8dd999999acececb2bfffb6dfff6fcaaaaaa855550007a22492fff2547fffaabffffd75fd5500dedb001c02a802001540501f32db7f03f0febebebff5f5fffc
  | 1, 7 => 0xf10493f81f87f0f0f5ff8787ffe2aa0009240020055004000000003fffffffffffffffffffffffffffffedb7f93faf5555550a0a0a28c223b004936f8ff00ff07f802e07911fc0249ffc7faaffbffd57f5fefeffff7dffffff77fffffffffffea9b6fffff5fffffe1cfffff3cf
  | 1, 8 => 0xefb6c07e0780f0f0f187878619d11fdb6dbffdffaaffb3ffffff3f7701fedb001c03fc02001fe0501fffffffffffffffff5cfffff3cf1f1c71c71c66ccccccd666665950000000000000000000000000003c4124fe07e1e828282141414519e20927f03f0fe1e1e1cf0f0f3cc
  | 1, 9 => 0x7f7241249254ffffffd2aaaae906feffffffef7ffffe66bffffaebd112497ff92a3fffd55ffffebafefeffebfffffdffffffaffffff2f0efb6c07e0780f0f0a007878001911fc9249ffdff807f83fc03fa3ffffffffffffffffffffffffffffea8002492409ffffe1c55555140
  | 1, 10 => 0x223f80493ff8ff00ff7ff807ebfaaa0009240020055004000000003f75b6ff27e1fffffd7febebfff9ddf6dbffedf1fffffefffff5d7fdfdffffffdefffff8887fffd147c44fff492481aaaaaabfffffffc0000000000001555555eaaaabae088924bffc951fffe0a3ffff0c3f
  | 1, 11 => 0x889ffe9249035555557fffffff830300014514c11111100000000177701b6db001003fc03e01fe02e0447f6db6fff7fe01fe0ffaafe8faabfc8493ff8aa00aa055005007911fc0249ffc7faaffbffd57f5fc88fe0124ffe3fc17fc7fe0bf87e000000000000000000000000000
  | 1, 12 => 0xf77fb7ffffffaaaaaa855555147d051450001888000110000008202227ffa49240d555555fffffffe088924bffc951fffe000ffff000feeffc96dbff8ffffff7ffaafebfaaa000924002007f807c015405c07ef9e71c71db33333f799999e75ffffffffffff5555550aaaaa28f
  | 1, 13 => 0x7f7fc16dbffcffffffd7faafe97eee03fdb6003807d007003e80f01112497ff92a3fffc001fffe001f99bfffffdb57fffe000ffffa28f1f1df7d75d67ccccccd777775d57ffffffbefbbffffffffffffffe9112497ff92a2aaa80015554001ffbbfffffff5fffffebfffffffff
  | 1, 14 => 0xfffffffffffffffffffffffffffbfbffaffffff7fd57fc3feabf83eaafffb6dffefe943e99f5f5e79fffffffffffff5555550aaaaa28f000db6db6dab000000055555147faa6dbffffd7ffd57843feabca3d0100008200000088000000000006640000024a8000155000000000
  | 1, 15 => 0x444925ffe4a8ffff0007fff80078f8efbefbef7c4444442aaaa8a3c88fe0124ffe2a802a815401401fffe4924924a9fffffff55555d70a0a208000210000033280000a28222492fff2547fff8003fffc003fc4124fe07e1fc3d7c3fe1ebe7f999bfffffdb575554000aaaaa28f
  | 2, 0 => 0xf10493f93faff0f0f0e787879e7911fc0249ffc7f807f83fc03f03d112497ff92a3fffc01ffffe02ff7f7fffbeffffff11ff0ffaafe8f1f1c71cf3ceeccccccd66666597e66db6fff25455550002aaa8003c7c77df7df7bf3333335ddddd75e3e38e38e38cd9b9b9bbcdcdcf3a
  | 2, 1 => 0x223f80493ff8ff00ff07f807e07877db603f03c0787878c3c3c30ceeedb68006d5c0003eb80001e781fffffffffffffffffffffffffffffffffffffffaaaaaa855555147dfdffce79fff7feeffffff77fdfeeedb68006d5c0003ffe0001ffe1bfa492492089ffffbbf55555d70
  | 2, 2 => 0x55400124800455ff55faaaaaeb84f8efbebaeb3eeeeee7bffffefa9dd8005b6dbf2aaaaaa00000001e3ffefb8ff8fd9d9d9dacececb2bbbb6da001b570000fff80007ff800000000000000000000000000007c71c71c719b337733f99bb96f43e38e38e38cd999999acccccb2a
  | 2, 3 => 0x5555557aaaaaeb8000000249254000000000000003d818000820840888888000000000447f00927ff1fe01fe0ff00fc0f1f1cf3c71d67ccccccd666675d57aa6dbdb6d83fffff873ffffcf002ac920000140000028000000001bbbfff6d920eabfeabffffffff0
  | 2, 4 => 0x369240030000000005501407bbfdbfffffffffffff3ffffff3ddd8004924952aaaaaa000000001ffe4924924a9ffff55055550000f10db7fb7faff0f0f0e7d7d79e7dddb6d000dab80007fc00003fa03ffdb6ff27f5ffffffffebebfff9ffe4924924a9fffffff55555d70
  | 2, 5 => 0xffffc96dbffcffaaff87f807e07fffff6fffffe7ffffffffffff5fc000000000000015401e00aa02e1e67f27f27fffffe1ffcfff0ffcf000924036028000000005050001ffffffdb6dabffffffffffffffc3ffdb6ff27f5febebeb9e1e1e799f33ffff4bf0febebebffffffffc
  | 2, 6 => 0xfffffffffffffffaffe7ffd7fe7fff92492492a7d7d7d7141414503eeffffedffffffd7fffffffffffffe4924924a9ff55ff055005c00fffffffedfd7ffffffffffffffe0000000000000282828c141430c3ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 7 => 0xeefffffffffbffffff7ffffffffbbb000b6db7e555555400000003fffffffffffffffffffffffffffe00092400120600000000000a280ff5df7ffffeffffffcf7ffffdf7fffdb6fffb7e7fffd543fffc003fffffffffffffffffffffffffffe889b6fffdb57fffe000ffffa28f
  | 2, 8 => 0xffffdbfdbfffffffffffffaffffffffffffffffffffffc3fffffa3ffffdf7fffbfbfffffffffffbeffffff92db7ff95555550aa00a00fffffffffffffffffeed7ffff5d7fffffffffffffffffffffffffffc000000000000000155e0000bae0447f6db6fff7fe01fe0ffaafe8f
  | 2, 9 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 330 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 330 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 330 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 330 then wireAt i else 0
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
  | 5 => 2
  | 6 => 144
  | 7 => 1395
  | 8 => 853
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe928ab5d924723b2
  | 6, 0 => 0x676c156265dd9fa664dc6ee9644a4bcd6301468f6015759f5fa64bd05f05ad2c5a1fa98e58d2d1d45772cbb055e796e655c0c493519af96d516df801514f837d502c78914ef10d504d6d12cc4cf7c9294c8280ea4bcf75de4ab86ccc49609a1546cf5a8e44268b843e71a7183c6fb24f3b6ba095371892c7367d553934f2d1b2347aa6c6330633c932e9e2352ac82f7329cc0a7c297b57b92742d58a21b3df2a21aa785b1f293ee01ec7fd361e4937331dffcd751d59c2d91d051fc11bf062291bcb5b911b8a1c8618afc986177d54ab16a92db212d04c5b1117e79110b361a10ef5cb580d2ed5530ae3fd4c09f8becd0875743c0807a23402dc334d02d565e5
  | 6, 1 => 0xeba2b584e9588eede7474499e6e5d27ee5f80545e0ed13e1e0778ddcdfd98a4ddda12460dbf7199cd8d18655d3abeb5ecd9b62cbca7af238c85223dcc8265448c6f9422dc5299855c3f32d43c25b9762bedf963cb78847dcb03de5faafd9bab4ae397018ad135f6aac5900f2aba36734a6e6e17da6a272ada4ea2474a32a8da4a02b8d439ec6624b9da5db939b4203ac9ac30a2c9a706eee99af52529939a03997a9cee3978ca68196ff7b0c91eeb08e90e001f18f881c218d4adf938d4944ab89ccfdcc87243f1e87242ec281e3624e7a86e5567498eadd7246ddd271b5d6917192329b70b99b777095486470425a696e1bffef6d4991d26c7ac9b86baa2290
  | 6, 2 => 0xff1f4f34fb524c77fb04d088f646d690f62cc758f6022481f532a9e7f25d4c77f1ff58a8f18246f3f127aa38f0753d77efdad27eee3052a0edb786a0ec6cae0e
  | 7, 0 => 0xb5267ab0b1f45b30b0786ce0aef37990aec1de60adc3dff0a91bd830a885b390a8682730a74d4000a57795009ff173d09acd69f0975d7d20955fa56093394830908571508ff05a50898c72f0891d3ec0877477e0868d31f0797afc7076ca8b50728576d06931115067b72fa06702c4b061c45b50606bd6e05f4b6be051f44d704fa501804c274a204bc783904b9e5b404b838b304b784ae047fc0e1039d8bc803688d650352193f03310dd502ed822502d6b59702c625c802af43b6029260bc02884e5102862a770285c8da02578dde0241e29601e7b0e20162624001520e1400e3454100ddacaa00dce48f00d8554d00ab292d00a6187500957acb002483ea
  | 7, 1 => 0x168e6279166259e6166030cc1629b54d1626f008161db57d160187df155cd01c1557faf4153fddbe152e3375152450981515ef101515822c14a27132149189b61467593813db80c413b644a213b55814137d159a13525e14133d416c1320877212e3be4f12dfbd1b1297dbf8124b489e12373fbc12344f221216783e120d0f3e11e19e1011d316a81194913011452137110d86001100ace41099bed01094c65610931955105fae6e105b5a6710315fad0ffd77280f9d2b490f5ad0bb0f3775340f34d85c0efaac110ee2c0970e657e930d95e8dd0d65691d0d1c85c60cbe7aec0cb1ef6c0ca492aa0c5b59e90c51f0e90c18f2de0bffd5c00b8a2dc00b6f4085
  | 7, 2 => 0x22776461225ef1ec222e29c8222cbc99220de889219fe997219409bf218f833b21811b9d21377e6e2116864820f2b3e120e5525020d7c66920cd21e8208cfc252086e9f02014f6c62004a7f21fc6d4f51fbbfa2b1fa360961f545e271e502afe1e1359b71d8b96251d5ce7251d49169c1d1a6fe91d18c2e81cbc460c1caf01861cadccc41c355ec21c1b4f211c0c404f1bf5e1041bbca6341b2e88f71b0398801ad7126d1abab8251a7d1fc81a5924cb1a49899d1a42a17d1a321e5d19bff79919832d151946c9ac1931313f191cc7be1910df2a190d62d619011df91874ded0184dc4d11823ad11181c0ca31815c0da17f82e6017c116be175808f016940d8a
  | 7, 3 => 0x2d3c4e342cbc7aba2c2916912c0bc31d2b7c21eb2b7a6b192b7899f42b0f830c2b03cfe62ae9ebb22acc7b582a8749b32a838c252a6230c02a23497e29dbb78d29b9032429ac4358296ceded2931c0292907653628ea922228a985ec2891e9e228727a44283e12892814a99327eb5c7527daf619279158db278b7ca5277030e4276fbca3274f28142746afd7274327e3272670ce27240e7a26e3691a26897c5b267858ab265d76572608a2b825f6fac725c1039625ba031425b09a14259806bc259602d12592bbe82557fce424d1ae5b24a7126b2490f63624381947242877e823aa1506239e6b4b238c1e28234391fb22ee679722ebc6ca22eb418d22cbbd57
  | 7, 4 => 0x398eef70398ac8683988666439823dbe395d73d2393e297538e8bcf2383e24a837ffac033786d8fd3735b41236a54b32367e9fd23652973f35d2ac5935a094a834f5a8ff34ee810e34c7b034343e2e1c343c79b93435bb983433f14833c7430733a2557d33a1d4ea338ca3333386d2de33689a1a33444f0032b0d2f1329d4a1432958d94328306533269850132607e9c325fc72431d1db6930ea050630e893b330e2f8b830c7cc3530c1874830be63353090a2652fbed9f72f996bda2f97392e2f4f3ae72f497c342f36e0852f3605002f1457f32edc79862e8bd2fe2e7a9d432e62bb862e51cea52e36586b2e2d98992e17c79a2de8c92b2dd66be52d5eedfb
  | 7, 5 => 0x487a7262481ce81547bb4e75477d641f4763d5124723bd6146ec3db9468e74ce464c3e1b46007c0b45d30e8d45c7f05645b5c21a459003fa4575c7ca4552fee744d68318449cab7f448c9cec4479814a446036eb442856a0440ff57143c02be143b7b70342eea78f41d9e34141d1236f419026f0412de94d4128b858412677a8403b1c193feb29bf3fd7371e3f9cedd33f61959f3f4384b93f3ff5ea3f04cb973ed82e5f3eb5fbe93e5784fc3e47ef593e402dd03e14c40d3e0109173da714b23d7fd1de3d6d90453d4349033d41f7523c766e513bb7bdcc3b8dcaae3b8770e43b6b59533b3596cf3a6e72be3a6dfa2b3a3594ac3a0ea20039f2e42d39b6d151
  | 7, 6 => 0x55c57fac548765b654789e8f5442c47554414aa354101a5e53fe502253f4d42853da5f2753b26fec53a12839536a91e25339be9452e70f8f528d876d5286e5e0526598325235187251f84f4f51f7152151cf51f151c3b814515f6346507acdc3504dfd1150216f3b4ff0fb434f92cc6e4f3155844ee0995c4edfaee24eddeff44ed921a54ea4752f4e5994ca4e04f6154deb8f024dd8066a4d96be3d4d9065bf4d5727714d3882744d21f0954d00fea84cdeec904caa79dd4c87408b4bc4016c4b94d3bc4b4b224f4b21f5f64b1ddb444ad8304c4ad4bf8d4abd17144ab3b23d4aa582d64a4c44124a386e6c4a2d75e249ff594849dd75b7494dc8ea493db084
  | 7, 7 => 0x62d1bbfe62ccf2c4622ef63a61c30af861b5ec6b61b2090b613cf9a560ddae33606914b1602730d05ff72cc25fd7cb9f5fd6dc105f57bf115f4ccf1d5f4173ee5ef28c9d5eeead255ec9502f5e84028c5e21f32a5e087dba5e0501665dfe5fd95ddd122b5d5dca445d448e255d2738d75d21bbb05cdf81185cb2fe005c6f06355c19f3645c10f28a5bf34b495bd7019d5bc1c96e5b680f785a49cccf5a3f1ea55a25d2055a1f30785a1bef285a0cd13059fde2ca59cbf65b59ad5abb5991b0c8595a8fb5591952a058a719bf5889655a5821f3d6581dde9757b36da4575a420557105f8756ef789f56b5173b56b3e7e056996fef563cbfc755e5f96d55cf1240
  | 7, 8 => 0x6f9c2aad6f73b4f66f5f618a6f25ea806ed607c66ea2cc196e43f5286e295eb96e28c1f46e0351376df8c5416de78ef06db22c1b6d42b3ee6d33b51a6d0f56f16c895a616c55282c6be9d66b6be08eaa6b7f01cc6b5e63d26b35032c6b0268d26afe209f6ac6aa1c6a8fa54c6a8efc196a24140c69fc764669e10c586920167868ca45766889e0736877ac186810f87c67f8662167db6a5e67c25a2a679e922067886c836770f1946755fac267506bad673ef015670e1cb8660923086602d47965cee4de659cd13d659b51006526cf0a650b8bc764e9940364e4a61b64d481e564c6c071642f99e064271bc16401096263e0daa363abe7b7636e1bed62d9b3b1
  | 7, 9 => 0x7929a61478d5104f78cfeaa478af36c17897571878952a9f788830f178804a3378433c9177353d23772f27b177210dc97703b2f7770294bf76f8c30376cb35e876a18abe7679e2cb7664c19b762e75cc761b003275e24ff775b5bd05759330d27567283f754a76b374fcac3d74f0820b741abbac73c3faf373a42e1673a2ad45737a66e67352e45773405c567318b35072fb49e772f059f372b73d1272a46468729ab36a7263c3e372562a0c72397c5b72226be5721a85c371e3825271d8735771ccaac771809d017165625d71258e107116ec297114574c70e818fb70e66c6970b89b57709b34bc704a1a6e703e3a6a6fe18a426fdf32616fd68da76fb99b07
  | 7, 10 => 0x859142d4857a9b8084b329a084948c638492fcc784677fe984634d44846045eb844e2534841b593183bdb7d783ae5f9e8395fa12837e504a835d25dd8321d07082fb099982f8a7a782729e0282483f67823ae793821c838c8211b84281b2eb5a81aa4a1781a629c48159c9f08130b352812d36fe80c9e8bc80b0623380a4b7f0800a23d07f34ac6f7f16c98d7e8f65687e36f1407e0913087dfe23147dbd17867d6c15fc7d4e079d7d48c5237d4424c07d31c4957d2cd0197d16a8c67cf9946c7caee35a7c8e66227c8bd1457bf5e21c7b4e4f277b4e07a07b2246947a64ef557a5cc87a7a3357507a19c8db79fe75a079e874f879a807f87964f55f79405c13
  | 7, 11 => 0x9110daea90fc68cc90faa9729099e295908c724c9085ce4d9013cffa9004c8ca8faa386b8f967dc68f7be49c8f58542e8f4736618f212ce38f0d1f5a8efb6e658eef412e8ec5d16a8eb422b48e9086588e6aeefe8e51afca8e4d7ea48db7dae48d93fd858d31ab898d2c73ce8d2a907c8d2385b18d21d8b08d0962348cea19c28c484c108c3f7de58c3049d48bd500f68bc23f968b9d42088b9b95078b4ea12b8a6c67b38a5d4af889a81592898d9a64898c180c8977fe13896d434e8949df0989187f7188f805f588de689b88ba203f88816c498850a225883f34458775b44a87658eed8746381b86e638ab86a76ee9868ac88b865fd645864f6fe9859960f1
  | 7, 12 => 0x9f28fb8b9f0c4dd99ef5815a9ee8402f9ee33ce79ebae6bd9e522e459dede79d9dbfc3e49d693aad9d487c209d46d0fb9d1cd3b69d1992669c9b90cb9c79660f9c115c8e9b7b2b2e9b78c7539ad328379a03611b99ffa31e99f2fabf99d39a8b993a63059907b8ee98ede31198aa0e7c989affaa9898c6c997e462b797acbdb1976dcbb0975d36c2974c7aef97497780971b8fdd9714bc0196673857965f42d89606b4f095fc9fc695d69e25959819669584891e957fab219411040593e5cbe9937bc7e4933652cc9309bfda9303171f92ce3a7a9254013c920711b691e6ba4f91e201db91cd47c691a2186d91a1805b919a97cf915194519117501e9113a2ba
  | 7, 13 => 0xac4d9952ac393ab1ac2d1129ac2a7b54ac004ad6ab4eace8ab4a57d0ab3111f6ab00c198aabf6592aa7af8f7aa1d5a1ca9c19100a9adeff5a9966fc6a96d16baa966df96a9430d46a92ab0cca92903cba8dc69f8a8ba78a9a8b0567ea868787fa865ba7da84fa4dfa84df81ca7f0e008a7d15241a7beda6da7bcc1fba7bb624ba7a959eca76d6ab2a76b286fa7474a8ea6f2a527a6d67604a6b39975a620dd3fa5efcd55a5b7b460a5b5c75aa5631d2ba5112a3ca4f402a5a4921b44a411b0a7a3db5171a3d1e73ea3120dc9a2ed63c6a2d4b0bba2c5ab50a1d88848a17419bfa14e09a6a11fb591a0fc0317a0a3f9dba0a291f7a00a0aa49fd2ddd79f73db93
  | 7, 14 => 0xb88b3d03b81bab46b7d04792b7a1f54db78e6097b777c4cfb75b6273b7599c14b754e947b74f03d0b739b4d9b6fcb986b6c626e1b6c19e31b6a008e4b6783b91b60e8ab9b5e91c9cb5afe1ccb599ab0eb55e57c8b5582c3eb50de9bfb50a61c8b4ca4e05b4b13997b4a22ac5b48a66c7b3b4a7e4b3a760c3b3a1fe6eb398956eb374fb76b363f10bb354735fb350a29bb34acaf8b2eb9b59b2df2d80b2b73e45b253f4acb1ea7882b1d6f7a8b1aaa775b1a32fb5b0fcf396b07ac4c7b0645f7ab0560262afae72acaf9e39efaf52cb6aae610e59ae609ac4adede56aadbfe1a6ad8b5bf0ad568b90ad4d2290ad13c30aad121609acda571bac9d4b7eac590283
  | 7, 15 => 0xc244f79fc21db6f2c18604b2c1816788c17a63ddc1609695c12b4a28c1275bc5c11c134cc10ff2eac0f7b388c0f31e4bc0e62d03c0babac4c0ad224fc057b4e0c047c27ec041c7fec03691f8bfd91259becbed58bec19d45be8be309be631552bdc78934bdb777b3bdb67b22bda6d551bd816734bd67066dbd59cc46bd492427bd3adb21bd39fa9cbd343ab3bd339cbebd26e0acbd0f724abcb499b3bc9cfae4bc8cd5b6bc62989dbc59c526bc3a2bdfbc2fee86bbd24414bbc0fc61bb907953bb45ae94bb44bb44bace1b3bbacbf2a2ba9ef381ba856c5aba28122bb9fc4fa0b9388b3db9375b9fb8c3dad5b89f86c5b89c9b0fb89a4bd5b893aa48b88eb957
  | 7, 16 => 0xce85770ace28f730ce143b7dcde82ec6cd7581b5cd679067cd46c8e9cd3d5fe9cc5d2d7dcc5ab0bbcc493475cc478247cc446739cc3dd6abcc37351ecc2a1858cc15e770cb9fec7acb8df015cb82671bcaf987d9ca67c5dfca63322bc9e741a6c9dbe0cfc9766bbdc96dabebc95db6abc9544dabc8b17495c8af9a56c854c46dc847c3bdc8024131c7b1a5d8c76058dbc74bd66fc6bc353dc675d919c65ac91bc61e73d1c5fefeb5c5fd51b4c5fce653c5e5c489c5c05a0ac5a24412c57678aac5336dafc515e0e9c47e3942c465a25dc439c78cc404f669c3f6374ac3ec82f8c3e9993ec3a65215c3418c63c30144a4c2aac395c29cc184c28f3b66c25b691b
  | 7, 17 => 0xd8820aa4d8726130d84cc917d833a1aad7d96f2fd7bdf7b7d7b762f6d79fc674d74be65fd74b9fccd744fe3fd73385e9d72631afd723b091d6ecf6dfd6cdde00d675aa21d633f60ad621e117d6193a7dd6076318d6037abbd600ba5dd5810646d572e472d512fa53d4fca1f7d4eb6a13d49d8724d48e1c56d46a395dd45cea96d3e1dad9d3bf3db6d3bef083d39c51fed37e37fad3628d8ed31ed56bd303e4a1d227c0c0d202a09cd1d9204fd1c2410ad17678aed168923cd127e10ed10f2d3ad10a9143d0463fbbd04278c0d03f9e2ed02833bad01e5080d008803ecffe75a4cffc8818cfcc2646cfc1de9bcfb91ec9cf75ceeacf40c71fcf1008b0cec838b8
  | 7, 18 => 0xe3c0d0a5e2e25028e2c36058e2bad37ce293de15e27f78bfe23e7474e22c6feae2269ec9e1a96f2de18bb99ce17f25fde15be786e119059ee0f8803fe0efbecce0dbc101e0cf0ae9e0b5db1ce06310b9e05786c3e02ea024e01f75dbe01c9ac7dff0c459dfc005fcdf6a9961df690362df358e02df1ac800deb3187cde966681de6f68a2de495e59de096a95dde56c90dda7b50cdd7ee344dd777b33dd1950dedce9a11cdcc12330dcc11cffdc9f5b07dc668afadc185a64dbef145fdbc2816ddb8b2296db57c61adb34f89ddb322c43db126aabdae8fa02da83980bda7d8061da6b6eeed9ec8cf9d9c529f5d9bea2ced9a07129d936c051d8c02ba6d8b3a6c1
  | 7, 19 => 0xee9f484bee763e2eee5ea42fee0f2c2aedc161b4edb5ee6deda5ab84ed6c2a85ecdf4bdaecd6a87feca061deec9982bdec48cf8fec28540aec26a709ebda0d36eba62559eb9112ffeb7cfa05eb6ae469eb5b6847eb4dbf57eb12ade9eae07d5beac73b67eab87239e989b9d4e988f496e97d9a48e9614a7ae95de944e91819bce8bb2120e8b96856e888e5d8e87895c6e7e1bd1ee7cb4202e7911db5e7627b59e73c13c8e7014dfae6e25abfe6d02b6de6bd7ad1e6ac7296e68b35a1e676e192e668c321e6422b07e603d098e5eb0704e5ca9898e59422ace574d706e56d3d5be5661d35e5272d10e4d7559fe4b2b810e4ae3a4ae485ba91e459506ae3d9d697
  | 7, 20 => 0xf7af1987f7aedcd5f79fce03f766e720f737c9bdf6e9d742f6be1b59f6a6a6fdf68ac326f6819ca5f64e6eebf64e45d9f5ffd47cf5f49226f5e99d22f59009adf53df61cf4f61812f4d3bca8f494a606f49329d8f48dc47df48935bff3f424f1f3f11e62f3e65ab9f3cf99bdf3c3f0e4f36e7553f367cc98f342bbfbf3304a19f31f0266f2d95ea7f2d5091bf2c866d9f270447af264f621f1ff60e9f1ff58a8f1ee5b8bf1e3725ff1e1c55ef1aa0670f1a6a93cf170cccdf1558e16f10f8f43f0efa983f0eb88a8f0a4b23ff09e2330f06e3af4f042d506effe0a6fefc08131ef856315ef660c43ef55f99cef2ead6ceefdf988eecfa477eeaaa534eeaa9cb3
  | 7, 21 => 0xffdf9f6affd53bdaffc39132ff900cd5ff6babe3ff68985bff49b02ffed01455fe2ccde8fdacc1effd9c6aa0fd5aec58fd3b8b21fd1e2335fcef2995fc5a1117fc56c853fc10bd4efc09642efbc7885bfba17b77fb914d86fb8547f4fb81bb5afb28c0b0fb16ef62faf72a31fad5b815faa06856fa8ce26ffa76bac0fa73d564fa03ea7bf9b23920f94afaa9f9400ab5f91d257df906bdb1f900f0f7f8d869e2f88a04c2f884a177f87247fdf86db615f85763bff853e3f6f8452433f8230059f7ea53a7f7d28129f7b651ee
  | 8, 0 => 0xfd78a7a0f8b0a810f3fa5900f3ad1d20f0eb80d0e6e27760e1ba54d0e0815b50da60f790d35e4690c96cc030c773f860c6477820c5937bf0c0d30c80bfe0a830bb540450adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a6775ad0a4627ff0a2c15650a1fa6d6092d7b59089092cb088e2d48084ce4640833f081082f42f20816e3da07db97c807b290a5077fc41e06f8520306e1b524069910f8068a0226068504fc0632ec6405dedabf053879fc04f8aa7204d92638048b09aa0455b2390449746d03adfa42034fb32f033360f9031a46c502c61e3b02b2e7c0029f3d0302364b0c01dbcf08011ae94c00ddf2a3009a68d50028e6e600274461
  | 8, 1 => 0x2386ef3923511c7e2337f35b22e2f89f22cbe4a522a83ace224ab5592227758f21f21be521bca959209f67771fbbfa2b1f6c42e51f598dcd1f233dd11e4504de1e1f0c7f1dedaf2f1de9b2d51da0ad9c1d6cc1251d29cf891c726da01c4f9d401bff427b1bfa5e071b7a5e6c1b458e0c1b23c1681afe2ed51ab26ac11a3c9bce1a19358c19cec221198c7073191da05118f6971718d249fc1884162218668b021849a47e17d0b1b817beeb921795e8971674c538165c071915ecdf7b152eeb8e1527ed7e1526407d143b447a13f1825713e213d413d5d671139e092c1398ef5013741cbf13172ba712afea60127e08431212504611f56dd811aa665d10fb98ac
  | 8, 2 => 0x36650291360b263135a63ddb35758c3a353ad8eb351f28e73517af4534fd8f9434f24128340a2dc333fa8a6f32c6f131327bf053322fe9df321af59831579351313616a9307e3de22f6adf782efb36e42ee480802e8161812e5ad0f42dc2dfc42d964cd22d8fa4172d85324f2c75d4d22b7606152b6edaf12b6276682b44983c2adb030f2a709c152a68cb132a4383fa29cf964b29c1469029ad3a94299e18fb298a64c92946da27292cd5a028f77bf628e43b1e28d33cda28c93b4a2835eea327fbd72727fb74ab27b71d74277001772739bf7127335ae82629e4ba25c7729b2592bbe8254a64ef24ebbc0224b74147247c3e7f2406283b23d66c0123ba19b0
  | 8, 3 => 0x4a558d764982a83a48f21333487a726248729a8747b97a1f47aa86504732c7a14719203d4674aa7a465611ed460f732745c4a49d455186bb451cc42c4504157e44bce07c44a1f91243cfec7243b73dc443b590c3437dd1d542f46acb423aaae841bedf3841a7931141a5e610416d3a7641579f7d4127055140fbaa5140c24e17404f1c0b404bf1994005044c3f3c68383f22939f3ef803273e95daab3e5686343e26646d3dd234a33d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53bef7fd43bec44403b6203c23ac240543ab903833a9b4ae03a909cad3a5d6d8d39b5888338066d9637839df3375cae6736703f89
  | 8, 4 => 0x5ec4e5225df314645d9313835d2578a05d16d8ca5ce185ba5ccd19515c99a7b05bf1e6dd5b94ae005b642e405b03cc9f5abc8ed05ab1743c5aaf22835a9e160e5a659f515a126cd759ae26245843cc14583fe4dd57fb0ff157b36da457273c375709eed657071c3856f6dacc56cab362563eb45255802c5955432b3054faa4b654acda40547a381d5459f5dc53f2a6e153af9a6d5398c6f2536d36bc530624a652d9dbb35288adbf5259d3f6520cb61851e8ca485169f3c25146eedb4fd261444f47666b4f3dc68f4f2eb7bd4f23b3f54ee79c974eaf31d84e456e254ddd2f934d654bd94d6518eb4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b1a6c94
  | 8, 5 => 0x712eded371246430709f29e0709007b36ffb47d66ff842d26fefbffa6fe334a96fc23a426f7703606f18262b6e9f6f316e6019a66def1a866dc9ac696d9071996d0443e06ce1db266caaddd26c7230226c3fb0cc6c2af9786be59fe46ba28d866ad2bbe86ab65cf36a98c82a69f4777369a020e9698745fb68f2e2c1687be4eb686b79bd67c38335679d2e7c6718f764670c27f966e9ba75668492776673a3f365a9e55465a07173658d4dec6589e6d0650d018564f452d764ea79b1640b0b2163ea43a363e0daa3638c7ff9632cf89862e4a82462e15165623d59bb61ef8f45615cecf9611f4c956119ebcc610b409960e283725f41db0e5f0070025efb95e6
  | 8, 6 => 0x800163fe7fd0a08c7f3218677ee18e567eb1fcf27e66cd0b7e5546467e29b6107e22d36f7e1902957ddf8e827da9a8a77d8efbe07d7af2fe7d4fed507cd1c3137c35fc257be224367b71e4607b4906297b36ec387b34b1e67b0410d47a7d51517a32246e79fcbc3979eed83c79eac4a4796de2c77922f37978e8b0d578cb407b789c2ad678684b4e781b5a2d77f911f877666fac775fe21d7703944876f5200b769239d8768099a47610422375a3384475846a7275799391755088bc744b2fc67433b9e77432ac4a74202eff73f2d57473e2a59b73c806ee738e4b24737eae2a72ddcc4d72b23c17726882b67265fc27724be98d723112c271e3484c71d87357
  | 8, 7 => 0x8fb8059a8f9deae28f7d2c1b8f532f108f50254b8f36318c8f15c2b78e9eb3de8e8a72468e53f6198dbb17a38d9263128d8d8c8c8d7050208d6196138d2ca4e58cf9d90f8cf5db518cac0e998ca131358c7642ed8c564a1f8bf9ac1f8bd5dd3d8b485b348b313f378b1feaf78af104c38aebb8cd8abc432d8a80765f8a59084f8a11f00d896abc1d891d8b73890870db888cc9de887fc317887d9a7e8870e3ea878f7c00874219ae873ff224873e452387229b2986ae6631862c0e78860986fd85f541f484c7ef06847d64f584515c6283eba4b283a7510f82bdd06b81825f168162dfe3814eb243813494a080f8674380bf2f29805cdfa18059a2528033a9f3
  | 8, 8 => 0xa4df4548a493f4f9a46ebd41a4396397a41dbc29a408e3d7a3bc95ada381d7eaa34944c9a2bcd0bba2b5914ca230c1eda1f93924a1d9244aa0996627a08c4c909fe86e8d9fabd1cf9f9d36f59f7083209f665d639f1e214a9f0c4dd99e7fde839e6b37349e57715f9d99e6009d7dd3be9d1eedb49c2db8489be8037b9b2729919b2579739af4a6149a6fb1559a2e810c9a24df759a1f044199e605dd99b0d3c298a02c33986b230f980b97869749932f973e1753971b0b0c971576b396c7ac3d96bfd52d95dafd7595a5e4029462b9ff93ed392e92fa430d92e0a5cc92b76c1d9292db5692251e76919acc22916cbbed9117501e90ca03d590bdf752904481bd
  | 8, 9 => 0xbac7e909ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526ddb8fca74cb816bc4ab7709ca2b7304f88b6b9fdb8b6b87180b5fea94eb5f3d32ab5c96880b4125d4eb36f1e86b359fd8cb2fefee4b2b08fa7b1b2272ab1902a73b12b8a76b1209a82b0ba412eafe6373aafdf0f0dafb0dd90af18598aaec60e88ae42d19aade478c5adb40031ac905a35ac6a2aeaac36fad4ac0707d9ac03c689abd1ae2fab8d39dcab8343f3aaa5def9aa8f5ebaaa0ea173a9dcb0daa9c4022ca9a9ef92a9873909a9167427a87d0737a873edcca854886da8249728a7b45779a787170ba7325707a69ea38aa6762c30a61d6b52a5bb94fba5863b51a570bcdca4df6420
  | 8, 10 => 0xcf1e1ca8ce791111cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcb4cccc0cb4a5d35cb1b126ccb0bf4d2caada87dca30b375ca247a61c88e04d1c8755623c7b2b977c78ef939c749d4ecc712a95cc6fce2b0c6b13515c6961c3bc665ab70c5abd254c57678aac50159e2c4fea445c401c7bcc3c94e1ec3b48228c397ce49c35c2706c31a71ffc30c1d85c25b793ec24ca125c249bed2c21de5d3c1c961a3c1b2fdc6c1a17268c1905420c18d666cc188a4c0c16ff612c11ea7c2c0b1d38bbf604b5fbeaa9bedbe46a967bde04f65bda79e73bda2c2a9bd29a123bcb47917bc9a7581bc61b383bc493651bbe65413bb73ec4ebb314856baf6b536
  | 8, 11 => 0xe48b24f7e4491768e39c45fae2b31bb3e2699555e25122e0e1daa23be1b418c1e1424fc0e11b01c6e10884fde052c65fe02ff8c6e00c7aa9dff6d8e6dfdf8bdfdfdc66f4df632782df3590d5df2178c2dd4e61d9dcdb46dbdcae7700dc400327dbadbba2db8f2f5ddb8dcdb0db22e5a3dadfddefdacbd15ada4257a3da3e4308da3bba91d9ce1a0cd95c10dbd94d664ed8a058a1d85dc771d833a1aad7cb2525d7a55292d702bf77d6069045d5a17579d56e1b5dd544fd3ed4faffb6d4950c5cd4555e61d4029aa7d3770f2dd33a43c5d2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d289d360d220727dd170931fd0a58c92d0a04b2cd0198869cfa4eee7cf2bfc21
  | 8, 12 => 0xf98187cef9305a69f7e6f7f4f7e43a7df7a2ccccf6ba45b7f6b1a46cf65a6128f60a30a3f5fca222f589f083f50052a3f4eb2b32f4ea3e47f4d53b27f4afca68f4a87c20f4873ac1f39a63bcf383df66f3481209f2d2750bf2becd6af23707acf16dda4df110d2ecf0cb414af0ca0198f0c94cbff09d6ea6f07ed1b1f06af465f02010b5efa70086ef56e089edc89cd9eda38237ed4cb68ced407379ed235708ec87022dec49cb77ec02065ceb6e52dfeb5d2db6eb3a2a73eb2abf7bea7dd9e1e9ece1f0e9b0e5b2e98d012ee955a311e9310227e90c618ae8518078e7b46f4be7919837e646e807e642a797e5b9d19ce5b3348ae5427ecae4f1973be4c3df4f
  | 8, 13 => 0xffa59132ff4ee851ff27f417ff11ddb5fea82cddfe2ccde8fe02d276fdcbb131fdae81a5fc9a46a4fc5f5fe7fc481500fbfa4a8afb8c9ad2fb7f6cb6fb6a3b2bfb12882dfb10db2cfaea3f8cfa8ae9a3fa15893b
  | 9, 0 => 0xfbb07c3ffb97cd91f98822ded292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20014010200
  | 6, 0 => 0x9081000500408000000000008000008110000328429030000014040000c21824060004050202e62324098280000140400000000820e0000000000000000000075119204c1400c218240600000000000030860901800000000013ac218260c00610c120300000000000000000000000000242000036081205000000000000000040403a8408a860a00000000040a1282a182f5081150c1400000000001425054305
  | 6, 1 => 0x20000000000000c218240c00610c1203000000000000000000010002a12840600610c120600000000020018430480c0000000002000000a100000a84a1018000000001000000000020015094206000000108000000000004284a0a860a0065085206000004088075189404c140000024200000000000400000080800000000000400000000020015094203000000000200000000000a8ca10260a0000006100
  | 6, 2 => 0x20005425080c0000000000001509420600000020838000000000400c21824060025054206000000000237081324c17a8408a860a0000000001000000000080000028400000000000000000000000000001080000000000100000000002003010d20500000000020000003840000c21824060000000000000000000000000000000284a0a860a0000004107000000000000144250818002a12840c00610c1203
  | 6, 3 => 0x20838009415080d28ca20260a0015094203000000000000000000000000000000400650852060000000000f5081150c14000000000000610c120300000000020018430480c00c218240c0015094203000000708000000000010000000000894650c530500000000020000000001000a808240400610c1203000000708000184304818000000000400300d5205000000000080000000000000000000200048c0205
  | 6, 4 => 0xea1022a1828000001840000ca10a40c005109420600308609018018430481800ca10a40c0015094203000300910280184304818000010220000610c120600000280800005425080c00000000080000000004
  | 7, 0 => 0x300000028418000000000a0000050100000000000000114028814000002020000000000000000000002000814348140000102206000000000000000050818000020440c008281440a0002854205000000000200000038418000000000000204c920500000020838000000001c0000000008000000000400000030830000000001400000000040000914205000000000300000048408000010220c0003806205
  | 7, 1 => 0xc0a1028000032440c000000c20400000000040000060881800c52048140086a1840a00000000040000000004000d9204814000921a40a0060416205001282a10280000000018000000000000000000040000009080000d535081400c0a1840a000000e10300000000020000004840000000000080061115205000000108100012424814000b01440a0000006106000000000100000204400000001c20a0000010100
  | 7, 2 => 0x18a091028000015040c000002820600008542050001c0a10280000000024000001c20c002501220500024809028000000001c000001c2000000006100000000908000000000000004080c40a0003854205000002a0830000e150814006282c40a0000000001001280b1028001601881400000000040000000005000b0071028000000840c0000014206000180a20500000608818000000001c00001922060000000000
  | 7, 3 => 0x18a4090280115314814000302440a0000054106000000000100000000024000320240a0000016103000000708000081404814000102c40a000285420500102071028011525081400c422a40a00000c1106000000000280118354814000000000200204152050022a8a10280000058414000010a20c00038162050002c071028000000001c00000000060000000004000000708300000000014000001c2060003802205
  | 7, 4 => 0x22a011028000015040c000702440a000281220500000070830000e404814000018a20a00000000000001c0310280015048814000b22840a0000000000000000508180000048418000010a20c00000000000001c0a1028000020440c000000000c006500a205003280310280016028814000001420600059052050030a0b10280000000008000001420a000000000700000000010019543081400c022a40a0045054205
  | 7, 5 => 0x70818000030440c0000000000000000610000000080800000032440c00000142060000000004000000000280000048418000018220600000000090000000002800000000180000024204004540a205000000000180000058418000001c2060000000004000000000300000000010000000000c00000c1106000000208380081038814000000000a0000000004001286090280101304814000001420600354d4205
  | 7, 6 => 0x30000003840c000000000c0000012103000004a0818018505881400408a840a000000000600000840818000005841800c622a40a000001210000000050818000015040c000a01440a006250c205000000000080000000018000000000a00000c110300000000008000e04881400000000040062416205000000000180000000010008aa2840a000000000200000010800018905881400000a02040000000004
  | 7, 7 => 0x10a20c001040e20500000070818000005840c00000000120000016103000000000000016150814000b10240a0000000004000000108100000000010000000000800000000040010203102800500408000000000002004350c205000000a0818000000001c0000014200003040a2050012a03102800000000140000014204000000610300000000020000025040c008c1aa40a0000000001
  | 7, 8 => 0x1022a10280081018814008a8a840a0000000000000002a081800160488140000000008000001210600000000030000004840c000002c206000181220500000000038001404881400000a820c000000000000000000048000000000c00001022000000000004000346290280000000010000000000a0001814205000000308100000000014000000000e002540e205003002a9028001215081400001822060000000007
  | 7, 9 => 0x6088300194204814000900c40a003608120500000070818000000000c004a00440a002040e205000000000380000008400000018220c00455142050002c4090280115058814006a80c40a00000c1106003020b10280000048414008c98a40a000000000500000000000000e050814000000820e002041220500000050818000021441800000000060000081106001028090280000000000000002c20c00250c5205
  | 7, 10 => 0x30000032440c006a9a840a00164d42050022a8a1028000e048814000000000c006508520600000000038000004840c000b18240a00000121000000007083000c502881400c2a1840a000009410300000000028000004840c00ca18a40a000000a10000000000020000030440c006a81c40a000000000000102031028000000001000608a840a00049012050018a011028000000002000001822060000000004
  | 7, 11 => 0x8400000000000e000000210000000000038000000000000000a8206000000000100000000048000004840c000000000c00000000070000080081800060288140000014204000000000900000648818000000001400c21824060000054103000040510280000048408002c01c40a000000000000082409028000000002000000000080025414205000000b081800000000080000024206002040e205
  | 7, 12 => 0x200094150814000008220400000000070000000001800000284000000000004006050c205003006a90280000028400000000000e00000541030012a09102800940188140000000000000005410300034409028000e028814000000c2060000000002000002a08300000028414002082440a00460d520500000000010018505881400c290240a000001210300000000000000000001c00000000080000000000
  | 7, 13 => 0x128629028000000000400000000080000806205003280510280194008814000000001200000000050018a0b102800c5038814006c8a840a0000000007001026a90280012050814004a02c40a000009410600128071028000e018814000700c40a00000811000030860901800000000240000000000006500a20500000648818000000001000000a82060000000000001aa0a1028000021441800000000020000000002
  | 7, 14 => 0x280094008814000001c200000000000000000090800000000001800c482c40a00354122050002c011028000001841800050a840a00000000020001c011028000000001c00000182020045006205003020b1028000004040800628aa40a00000000000000c0510280181058814000001c20a0025055205003106a90280081048814000000000e0000000001000000308180002150814000002420c006010d205
  | 7, 15 => 0x142a9028000000001400ca20240a00610c12060018a0a10280000304418006281440a0000094103001280a1028000000000400000000120020412205000000000200000038418000722840a0000000008000042a902800140288140000000000000000000400000a408180194018814000b01440a000000a1060001c05102800c5008814000720a40a000000000500000208810000000001c00ca10240a0000000004
  | 7, 16 => 0x1400ca10240a000001210500000000040000025041800000000000000000006000040510280000000000006282840a0000000007000006088300000000010004a02840a000000000400000000028000002840800ca10240a0000000004000000108000000000000000001c20c0000000008000000b08180000000024000001c2040000010100000000000280000000000004c82840a00204c9205
  | 7, 17 => 0x1c4090280000018418004081c40a00000811060000000000000000000240000000000004350c20500000000020011545081400c218240c0005806205000004a083000000000100000000000000000000500000070800000025040c000001c200000500a20500000000038008131481400000a8206002500620500000000018000002840000c4a1840a000000a10300000050818000a048814004080c40a0062416205
  | 7, 18 => 0x2000000284180000000000000000e106000002a08300114050814000000c20600000c11030000403102800c5048814000000000e00000c1103003280710280000000020000000000e0000000003001282a102800140288140000000006000000000500128091028018430480c008282840a0001812205003028610280000000010000001c20600000161030002c2a1028000003840c00000a02000003854205
  | 7, 19 => 0x50830000000001000c282c40a00008122050002c2a9028000000001000000a820c00000000040032a86102800d5350814000010220000000000000000042883000c50588140040a2840a00000000070001c0910280006028814000702440a004600e205003020b10280000140400004a02c40a00204062050022a0310280000018418000010220c002050520500000648828000005841800001922060003816205
  | 7, 20 => 0x38000000000000000000000000000004000000000300000048418000922840a00050542050000c6090280016008814000008220400028542050032a409028000000000000000000080000000003000000b0828000a04881400c218240600049052050001c4090280000018400008a81c40a00000000070000040881800003044180000012206000000000300000000010000000000c00010a840a0000010102
  | 7, 21 => 0x48818000000000c00caa1840a00164d420500000608830000000000c0000000008000000000500000070810005805481400c212a40a0000000004000000908300000000018000a0a840a00315092050000000000001854308140000000000000009410600328629028000040040c008c1aa40a00000000000030a0b10280016050814000000c20000650062050002c051028000030440c0000000008000000a103
  | 7, 22 => 0x3120b10280016018814000018220600251012050000000000000001404000000000000002041620500000000028000000840c000000000a0000000000000000000080000038400008480440a0000000001000000b08300000028408000000001000000c110300000000010000000002400000000080000000008001022a102800160508140062a1a40a00610c1206003188a9028000003840c000001c20a002510d205
  | 7, 23 => 0x21a0510280000000010000002420c0000050100000344090280000000014000000000e000000000700000000028001a31481400c082c40a000000000700000000020018435481400000242000000012103000000b0830011505081400000000000000012103000242a1028000000001c004082440a006250c205000008008180002434814000000000800000101000012862902800c540481400001a820a0000081100
  | 7, 24 => 0x4088300094038814008081440a003141520500000000020000001840000000000120000000004000a84a1018009405481400ca10240a0000000000000004a0830000000001000ca10240a0000000004000000000380000040400000b0a840a00000000090022a40902800160488140000102206000008110000232409028000030440c004a00c40a0000000000000000b0828010d430814000002420a0000012100
  | 7, 25 => 0x2122a1028000001840c000700440a000000000500000000000001945081400c082c40a000000610300000000018000000001400000a021200000000070000003083000060288140000020204000009410600000030800000001840c000010220600204c1205000002a08180081048814000000000800454122050000403102801940088140000000006003140e2050018a05102800d915081400000000000000000005
  | 7, 26 => 0x70810000000001c000700440a00610c1206000000308180016434814000000000c006150c20500000000018000000000c000000000c00650c5205000000908180000000014002c01c40a000000610600000050818000032440c008482c40a00434542050001c051028000001840c006082440a000540a2050000000002000c5038814000001420c0000041102003020b10280000000000004a01c40a0000000004
  | 7, 27 => 0x18a0a1028019531481400000000100000094106001280110280000250414000701440a0000000004001280a1028000015040c000000000e000000610300000280800000003840c000001c2060000000005000348090280000000000004a0a840a0040454205003086090300000000024000000000c0000000002001320a10280000000010000000000e000000a106001026490280000000020002c9a840a0000000000
  | 7, 28 => 0x408830000000000000000a8206000545420500000000028000020440c000b00c40a00038062050000000000000000000200000024200000010c105000004088180194028814004a0a840c00610c120600102629028000000000800c2182406000000a1030023040902800c50588140000020200000000000900000000020000032440c006280440a00250162050002c8090280000048400000001c206000000e106
  | 7, 29 => 0x2c05102801814308140000000000000000a106000000000180006028814006282440a0000000005000000000080099050814000a82c40a0031501205000000a081800000584180000000000000500a205001280910280000250418004a20240a0065006205000004088180000000004000001c206000000000200128031028000e15081400050a840a0000000004000344090280000000014000000c2060003802205
  | 7, 30 => 0x32a861028000015040c000000000a00000811060001c2a1028000000001400000000080006881205000000000100002018814000000001200000c11030032801102800c5038814006c8a840a000000000000000000010000032440c000002c2060062416205000002a08180094038814000000000a00000c91030000000002000000000240000000006000000000500000090828000e058814000001c20c0065006205
  | 7, 31 => 0x38000e008814000502440a0000000005003020b102800000284180000000000004040a20500000000000000e058814000000000200610c1203000000000380006050814000c82440a0062501205000000308180006028814000000000a0000094103000002a08180095040800000000000e00000811030030a0b1028000032440c000002c20c000081220500000030830000e154814000000000e0000000000
  | 7, 32 => 0x9081800000000140000182206000000000000082629028000032440c000702840a00018142050000007080000412508140020a0240a000380a20500000000000000000000c0000000008000001610500000000000018943081400000000080000000008000000000280000000024000000000a0000000004000004088000189058814000002c20c000000000700000000010000014040000001922060000000006
  | 7, 33 => 0x22a8a10280094050814000000c200000000e106000000b08180000058418000002c206000580a205001022a10280000000000000002420a000000000100000408818001605081400000a820c00000000040001c0a10280000000000004c82840a0063115205001026490280016150814004080c40a0000000000001300a9028000000001c004a98a40a00000941030002c2a1028000015040c0086a1840a0005054205
  | 7, 34 => 0x102649028000004840c000001c20c000000000700102629028001215081400000000040040454205000000000000000000010000000000e00000c5105000820510280006048814000012820c0003806205000282a90280081058814000018220c0000085106000000108000081038814000028820c0000000005000000000180000304418000000000800254022050018a0a10280000000000000000000c0000000004
  | 7, 35 => 0x4088000000204418000001c20000000000030001c2a1028000000001c006a9a840a0000144103000004a08180016048814000002420c0000000000000000b0830000e048814000b20240a00354c5205000000000200000008400000000000a00000c11060002c031028000025040c000000001200250d520500000070830008115481400c221240a000000000000000648818001a314814000000000e0000000000
  | 7, 36 => 0x30000000000000000000080000000007000000b08180185430814000000000e00354022050003462902801943148140000000008000000a1060010262902800121548140000014200000381620500000000038000000000c000002c206000000000600000000028000001840c006282440a000000000300000408830000005840c000002c20c0000094103000280510280094048814000000c20c0000000004
  | 7, 37 => 0x1800001282060000000003002306a9028000005840c0000000012006141620500212031028000000000400000a820c0000000007000000000000181314814006a81440a00614162050000000000000120088140000000004006550c205001302a9028000003840000000000000000012100000000808000000048418000000000c000005010200000000038005935081400000000000000094103
  | 7, 38 => 0x1020310280000000004000000000a00000811000001c849028000014040000000000100000054106000820b10280000008408000000000a000000000500232409028000005840c006281440a00000000090000000003800000000200000000012000190d205000000000000000214418004a8a840a00000000050000000002000140488140000000002000181420500024051028000004840c00000000100000012100
  | 7, 39 => 0x18000001840c00ca82440a0000000001000000000100000000024004a18a40a000000e10600000408830000202881400000000120000012106002306a90280094018814000320240a00610c12060001c869028000000000c000a0a840a0000085106000000000280000300414000d10240a0000006102000280910280000000000002c01c40a0000000002000000000000000300414004a82c40a0000081100
  | 7, 40 => 0x1b22a1028001a314814006a8a840a0000000004000000908300000058418002c01c40a0000000000000000000480094038814000720240a000000a100001280710280000000000000000000c00000000070000000002800000084000000128206000000e10600000000030000000000000c082c40a0001812205001022a1028001605081400000000000000000004000000000300081048814000000000e0063115205
  | 7, 41 => 0x20000e018814000301440a0063115205001288290280000304418006a82c40a000000a100000242a10280000000018000000000e0005406205000000000200194028814000000001200000000070018a0110280000000010000000000e000000e10000328409028000005840c00000202000000000007001280110280000000020000000000a0000000004001020b1028000000000c000000c200003140e205
  | 7, 42 => 0x1c20c0042414205000000000180000000014000000000800000000030000000001800000384000062a2840a0000000007000240b10280000204418000000000c0000094106001288a102800c502881400c882c40a0000000000003020b10280000000000008298a40a0000012100001022a1028000004840c0000000004000000000800000000000000000001c000001220600068c5205
  | 7, 43 => 0x5841400002002060062416205000002808100000000014000101440a0043414205000048290280058038814000000000000000000070001c0510280180254814000701440a0000000005000002a0818008105881400000000080003815205
  | 8, 0 => 0xa08280000314414000000000c00000000030000062882800001544140000000006000000e105000000508280000150414000012820a000000000600000000028000000000000000000000000006105000000000380000000018000010220a000000000600000428830000000000c000000000800000d5105000008088280000000000000001c20a0000012103000000308280000204414000021820a000000a106
  | 8, 1 => 0x80882800000404000000000000000000000500000070828000020441800000000000000000006000006288280000214418000021220a00000161050000000003800002504140000000000000000e100000002a08280000454414000002420a0000000000000000000380000038414000002c20a00000000060000007082800002144140000024206000005410600000000000000015041400000000000000000000
  | 8, 2 => 0x608830000000001c00000000080000000007000000a88280000038414000018220c0000054105000000a08280000028414000001c20c0000000000000004088000000000018000002c20c00000c5105000002808000000000000000002420c0000002105000004a0828000000001c000021a20a000011510500000090800000001841400000000080000095105000008a08280000000000000001420a0000000003
  | 8, 3 => 0x2a0828000043041400000000000000006105000006488280000000018000000420a0000081105000004088280000000018000000c200000000000600000090828000002841400000000060000081105000000a08280000000018000002820a000004110500000000018000000002400000000000000016105000006288280000350414000000420a0000094105000000000300000304414000012820a0000014105
  | 8, 4 => 0x6a882800000484140000000004000001510500000000020000003841400000a820a0000000007000000000280000000018000002420a0000012105000000000180000000010000000000e000000000700000000018000005841400000000000000016105000000000200000054414000001420a0000101105000000000300000048414000000000a000000000300000000000000001841400000000000000000000
  | 8, 5 => 0x908000000058418000012a20a0000000005000000000280000058414000002420a000000000300000000030000005841400001aa20a000000000600000080800000030440c000001c20a0000000003000002a08280000204414000010a20c0000109105000008288280000000010000000000c0000000000000000b0828000000000c0000000000000001410500000648828000000000c00000a820c0000000006
  | 8, 6 => 0x70828000000000000000000080000000007000006a08280000000014000000000c0000000007000006088280000000018000000000a0000014105000000000300000000000000001420a0000000000000008288280000000018000000000c0000016105000000000000000204414000010220a0000000004000000000000000038414000000000c0000000005000002a08280000048414000000000a0000012106
  | 8, 7 => 0x40882800000184140000000000000000000000000090828000000000000001aa20a000000000000000000030000000000000001022060000055105000006288280000000018000000000c00000c5105000000000280000000010000012820c00000941050000080882800000000000000102200000011510500000000038000014040000000000000000081105000000000380000000000000000000c0000000008
  | 8, 8 => 0x180000028414000000000c000001410500000070828000020440c0000000006000000000600000000018000000840000000000060000105105000000000380000000018000001c20a0000000006000000508300000038414000001420a000008510500000608828000032440c00001022000000000005000000000180000000018000000c200000000e106000002088280000154414000000c20a0000081106
  | 8, 9 => 0x8688280000000004000000000a00001011050000060883000003144140000000006000010c105000006488180000250414000000c20a000000000700000070830000000000c000021820a000000000000000000018000000000c000000000c000000a100000000908280000204414000001c20a0000000006000008a08280000008414000000000c0000000007000000000300000434414000001c20a0000006103
  | 8, 10 => 0x300000324414000000000c0000114105000000508280000204414000000c20a0000000005000000000180000000018000000420a0000000003000000b08300000058414000002820a0000000006000000000180000000014000000000c0000002105000000908000000050414000000c2060000000003000000000180000038414000000000c0000054105000000000280000314414000002420a0000010100
  | 8, 11 => 0x38000000001c000000000000000000030000000004800000484140000000000000000000600000000030000000001c00000aa20a0000016103000002a08300000048414000000000c0000000005000004a8828000000000c000000c20a0000000007000000708280000054414000000000c0000000007000006a8828000025040c000012820c0000000008000000708180000000018000010220a0000000005
  | 8, 12 => 0x90800000000001c000000000c000009410300000000030000000000c000020a20a000000e100000000000000000350414000001420c000009510500000608828000000840000001022060000000003000000308280000000018000021a20a00001091050000000002000000000180000000006000000000700000408818000000000c000010a20c000000e105000004288280000018418000010220c0000000003
  | 8, 13 => 0x280000048414000002c20a000000000300000000000000001841800001022060000000003000002088280000204418000000000a00000c91030000000000000000000180000000006000001610500000000000000005840c000000000e0000054105000006488180000028400000000c20a0000000000000008a0828000000000c000001c20a000010910500000090830000000000c00000a820a0000081105
  | 8, 14 => 0x4088280000414414000018a20a000000000600000408800000005840c000002c20a0000000006000008a8828000031441400000a0200000000000000000000010000032440c00000000060000014105000004a08280000000010000000000a000000000500000408828000000000c00000000000000006103000002a081800000000200000000006000000a100000000708280000000010000010220a0000000000
  | 8, 15 => 0x100000048414000012820c000001510500000000038000000001c0000000000000000000600000000000000000001000000000060000014105000000108280000000004000000000a000000000200000030818000000001c0000000006000000e1050000000003800000000140000000008000001610600000000018000000000c000012820c0000012105000006488280000314414000000000e0000000003
  | 8, 16 => 0x18000002841800000000060000054106000000000300000000018000001c2000000094103000000908280000204414000002c20c0000000002000004a08180000424414000000c20c0000081106000000000180000000000000000000000000141050000000000000002044140000000000000000610000000000018000000000c000010220a000000a105000000908280000000018000000420a0000016105
  | 8, 17 => 0x380000040400000012820a0000094105000006488180000018414000000000e0000081105000002a08280000454414000012820600000d5105000000108000000314414000000000800000941050000020882800000000000000000000000001210500000000030000000000000000000000000000009000000000300000000018000002c206000001210600000050828000000000000000a820a0000016103
  | 8, 18 => 0x628828000002840c000000c20a0000081105000006088300000008414000001420a000000210500000000018000000000c000000000c0000000007000000000000000038418000001c20a000008510500000000028000000001c00000242000000000006000000b0828000000841400000142000000000006000000b0828000005840c00000aa20a0000000003000006288280000314414000000000e0000000006
  | 8, 19 => 0x180000000018000000420a000005510500000030830000043441400000000060000081106000000000100000000008000000000c000000000400000000030000000000c000000c20a00000c110300000628828000003840c00000000060000000006000000000000000250418000022820a0000000006000000000280000058418000001420a0000000002000000508280000000014000000000a0000000000
  | 8, 20 => 0x908180000304414000008220a00000c110300000000038000000001c000019220a0000000003000000b0828000000000c000001c20a0000000007000002a08280000214418000010220a0000000000000000708180000000000000000000a0000006105000002a08280000404414000012820a000000a1060000000001000000000000000000006000000000600000030828000000000c000021820a000000a103
  | 8, 21 => 0x8088280000424414000012a20a0000016105000000000280000008414000000000a000000000600000010828000000002000000000060000114105000000b08280000000008000000000e0000012106000000908280000000000000000000c0000000007000002a08180000000018000002a20a0000000005000000708000000058414000002c20a00000c5105000000000000000038414000000000c0000094105
  | 8, 22 => 0x5081800000000140000000006000008110500000050830000000000c00000000060000000003000000a08280000350414000018220a0000000000000000708000000050414000000000a0000000001000002a0818000005841400000000000000000002000006088300000058418000000000e000000000000000628828000004840c000000000e000000e106000000000300000150414000002820a000000a105
  | 8, 23 => 0x3000001504180000000006000001210500000070818000030440c000000420a000000000300000408818000000000000000a820a0000012105000000000180000000024000001c206000000000300000000018000004840c000018220c00000000070000000000000000384180000014206000010d10500000408828000031441400000000060000000003000004088280000000008000012820a0000006105
  | 8, 24 => 0x908280000000000000002420c00000c11030000000003000000284000000000000000000e105000006288280000048414000001c20a000000e103000000000300000250414000000000000000c510500000828828000000001c00000000060000085105000004a08280000028414000010a20c0000115105000000108000000018414000008220a000000a105000000508180000314414000002c20a00000c1103
  | 8, 25 => 0xc000002420a00000c110600000000018000000000c000001420a0000000003000000000180000000018000001c20c0000006103000000000200000038414000000000a000009410600000050828000021441800000a8206000008110000000000000000000841400000000000000050100000004a88280000000014000000000c000000000000000010828000005841400000a820c0000000003
  | 8, 26 => 0x1410500000000000000000001800000a82060000012103000000000300000350414000000c20c0000006100000000000180000314414000000c20c00000811060000009083000000584140000000006000009410500000808828000000001c00000000000000000003
  | 9, 0 => 0x280000000000000000000a0000000000000000000280000000014000000000a0000000005000000000300000000000000000000a0000000005000000000280000000014000000000a0000000006000000000280000000014000000000a0000000005000000000300000000000000000000a000000000300000000018000000000c000000000c000000000600000000028000000001400000000060000000003
  | 9, 1 => 0x6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 4 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 8 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 9 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 950 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 950 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 494 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 494 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366366279595107306634873459965952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111117__k11_aux

theorem PEqualNP.Outside.V_meta_111117__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595107306634873459965952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366279595107306634873459965952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111117__k11_aux.upper, PEqualNP.Outside.V_meta_111117__k11_aux.lower⟩
