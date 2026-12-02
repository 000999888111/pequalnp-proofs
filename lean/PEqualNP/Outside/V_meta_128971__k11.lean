import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128971__k11_aux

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

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33cccccc33cccccc33cccccc33cccccc33cccccc33cccccc33cccccc33cccccc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x33eeeeee33eeeeee33eeeeee33eeeeee33eeeeee33eeeeee33eeeeee33eeeeee
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0fafaaaaaaaaaf0f0fafaaaaaaaaaf0f0fafaaaaaaaaaf0f0fafaaaaaaaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaaffaaaaaa0000aaaaffaaaaaa0000aaaaffaaaaaa0000aaaaffaaaaaa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcccccc33cccccc00cccccc33cccccc00cccccc33cccccc00cccccc33cccccc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f0f0f0ff000000f0f0f0f0ff000000f0f0f0f0ff000000f0f0f0f0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfcfcfefeeeeeeeeefcfcfefeeeeeeeeefcfcfefeeeeeeeeefcfcfefeeeeeeeee
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcceeee33eeeeee00cceeee33eeeeee00cceeee33eeeeee00cceeee33eeeeee
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0f0fafaffaaaaaaf0f0fafaffaaaaaaf0f0fafaffaaaaaaf0f0fafaffaaaaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0fcfcfc33ccccccf0fcfcfc33ccccccf0fcfcfc33ccccccf0fcfcfc33cccccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0fcfefe33eeeeeef0fcfefe33eeeeeef0fcfefe33eeeeeef0fcfefe33eeeeee
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_26
def pairsG : List (Nat × Nat) := [(0, 2), (8, 10), (8, 24), (26, 10), (16, 18), (16, 24), (26, 18), (26, 24)]
def r1sG : List Nat := [0, 8, 8, 26, 16, 16, 26, 26]
def r2sG : List Nat := [2, 10, 24, 10, 18, 24, 18, 24]
def mpG : Nat := 0xff
def pool6G : List Nat := [28699407811074]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf05bd43da94bd37d99214f0f
  | 3, 0 => 0xdb5482f299214f0f889112a078668e3262ba2992
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x140016800280505000000a0a0a40404068000004040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x3228882
  | 3, 0, 0 => 0x10630414a8e507083
  | 4, 0, 0 => 0x1283
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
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
  | 0, 0 => 0x31cef83737c8c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x51aef45ba4a45b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_26

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (4, 36), (16, 17), (49, 17), (20, 21), (20, 52), (32, 33), (32, 36), (49, 33), (48, 52), (49, 53)]
def r1sG : List Nat := [0, 4, 4, 16, 49, 20, 20, 32, 32, 49, 48, 49]
def r2sG : List Nat := [1, 5, 36, 17, 17, 21, 52, 33, 36, 33, 52, 53]
def mpG : Nat := 0xfff
def pool6G : List Nat := [54087345307905]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000033000000330000c000c000c000c22002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf90e78066a10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4c78d66abb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 1), (8, 9), (8, 24), (16, 17), (16, 24), (49, 17), (56, 24), (57, 25), (32, 33), (49, 33), (40, 41), (57, 41)]
def r1sG : List Nat := [0, 8, 8, 16, 16, 49, 56, 57, 32, 49, 40, 57]
def r2sG : List Nat := [1, 9, 24, 17, 24, 17, 24, 25, 33, 33, 41, 41]
def mpG : Nat := 0xfff
def pool6G : List Nat := [62917932286209]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000303000003030000c000c000c000c0202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0af8cc6aa0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf000fccd6fab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000, 24, 56)] (by decide +kernel) (by decide +kernel) low_26

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 36), (8, 24), (12, 28), (12, 44), (16, 24), (20, 28), (20, 52), (56, 24), (32, 36), (40, 44), (48, 52), (56, 60)]
def r1sG : List Nat := [4, 8, 12, 12, 16, 20, 20, 56, 32, 40, 48, 56]
def r2sG : List Nat := [36, 24, 28, 44, 24, 28, 52, 24, 36, 44, 52, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [61814110427160]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x33605d95
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000111100008800880088008804444444400000002200000022000001010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf0a8ef8088006d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf6abef498b6f6d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 0, 2)] (by decide +kernel) (by decide +kernel) low_53

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (8, 9), (8, 10), (8, 24), (26, 10), (27, 11), (16, 17), (16, 18), (16, 24), (49, 17), (26, 18), (27, 19), (26, 24), (56, 24), (27, 25), (57, 25), (32, 33), (32, 34), (49, 33), (40, 41), (40, 42), (57, 41), (58, 42), (59, 43), (48, 50), (49, 51), (58, 50), (59, 51)]
def r1sG : List Nat := [0, 0, 8, 8, 8, 26, 27, 16, 16, 16, 49, 26, 27, 26, 56, 27, 57, 32, 32, 49, 40, 40, 57, 58, 59, 48, 49, 58, 59]
def r2sG : List Nat := [1, 2, 9, 10, 24, 10, 11, 17, 18, 24, 17, 18, 19, 24, 24, 25, 25, 33, 34, 33, 41, 42, 41, 42, 43, 50, 51, 50, 51]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 68
  | 5 => 393
  | 6 => 271
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbd5e863a
  | 4, 0 => 0xe85b1712e559c614e504b41ce412308eddb5529ad7c05570d6cfaab5cb038c44ca458304c0314c27bfcf63d2ba10015ab9d46e33b8892ccbb0aed23ba61b69d1a330d3bda2bf8db6a15af2369f9005f39d2de0c09c1792867d674d567c9d88b07a63e02474c4b325728985946e6b5eb36bdbe0f967771b08645675b75f0d92455e60fb8b5d9532de5d0ade67596e1dff573337b5532cb5b74aaf0ece48a91c56405504bd3ff323853f4200af38690d0f337bdcfd320711e6308eb27f2fdfb9092db694522c57c64d29a120d6282552ec272a4ff02668cc6524c837ef237cf68721c252501f1edace1c123f1e1ba29bf71ac9cf36197560fb190bbeab02b521a7
  | 4, 1 => 0xfebf8d01fd472d9af6e53271eef8038a
  | 5, 0 => 0x28fe87b22856fde6278b0a2527882bf825c99863247a3e0f2370d56922bf99d82216872f207fc48e1ed770c41e7cb65c1df403e01df125b31de604c91ddcc1a81af15dc11a72a8831a43df221a30ef2318f3e83f176a357f16a330a215ceb3ec15c7fb3814af578d13dfcd0313c34dbd137d626e135d8dfb1260467311901f730f12e8370e60bc6f0df4595c0d82ef0f0d00b0070c9e133c0c37ada70bd44e960ba96ca80ba783bc0b5fec910b4f81b10a3946ef0970e87a0874a9a60833bb0a081183ec06ada57b05d7e68805a9e4d7058c3e32054c8eb404ac3d3b045d531703e9312503b2692f0323eb3002ed56e402752b7f02689f290181c3e10096c9bf
  | 5, 1 => 0x52f21bb652032a8650c12a9d50b30cab507755c84fd137024d7874084d6a6b7f4cea8a754cb8922a4bac56564ae2622149f3c76b47f8c4524775327a47290ef04681cc064586913d453d2e1443a850314348eeb943337a4a42d189e242a6846641ae35c341878253413af6e7411d35d140fa42333e6731b03e10334d3d970af43d8a7e9e3d0786323ca3a3563b3c1f3f3aec29213a6c66fc39ce784a3966549738685b0e37f0234337c0b16a36a19f3c362a574f35210d4034792485338667e63354f72e320b7d1a31a80ded3163d37630dd009130c6c19f2f91c9742db694522d550dd52c7cca1e2b4b2ff92a9e685e2a63c2a829ef61a129de22a2293fc9ca
  | 5, 2 => 0x7a1844fd79fa3cac789a912e7897b30175c1faad737de4b3730a829272f5b5027210c2cd7175ad2e715d64c8711f9fc77042ecb5700f79c56eca8d4e6ec19d866e76d6a36e552a7a6d2a99216cd928816c8b8b0c6bdbe0f96ad3cf9b6a8a0d7a68e652d568746290679ea993670f24d1670c46a4670125ba66de3af5667c4a8d65e0397464b71dab649bc8f0637f2fb6635f846d61cfc9255fc7fb5f5f4f4c905f03e0655d3881fb5c5b867e5bf860c45ba1a4035b794efd5b2dd11a5b04c2ab5a29449c59de76c659ae197f598430af57976b8656d433bc566310b5564f7c0155d9ab8c5552ce9854becfbe544cb2fa53c749735372ed925339a220531963d2
  | 5, 3 => 0xa42e1b45a41fe39ca3db0f5aa3bcd53ea29f51a0a25839bea09b67bb9f27de7b9f19c97b9e3d16699d14da0e9d059c399cba93f79c2417b19bebc4eb9bdfa12a9b1e95be9a25bfda999831e5991fa43c99040e1698cb0087969329ab9582c33694a6102493bde42e9179596a91715b76915465c99105dcba8f22fc178ee0809b8e5206b18e34ce258bc1a5578a975eb08a91298889eb17d98907ea18886199988846172f87874a9386c09ff185356fb98515a6e08495eeef8430ed1283b5e237839bce47836b7ac28330e103829d838f812a6c9f810b4bc980dbd25b80cdc9d2800647297fa3216f7e6494de7d9ad0387d8efde67b6127ac7abaab4a7a7ef467
  | 5, 4 => 0xd1701449d15f570dd115ce32d0f9fb18d025d7e3cfcce195ceda967bcd891e2dcd430eaccd046672cc506d41cc01ea1dcc00d3ccc9f5e4d0c99564e5c81be8a1c72c4039c6d8725ac6d5942dc67fa97fc5eeb8e5c4a2f1e6c429c98dc39fd084c2b16a26c1b308e7c11175f9bfb7ce64bf8a61d5bf51e5a9bb0d48e2ba79df97b9f5d9deb9867453b92a9ab6b7dd73d4b74e9fdbb5ab4ff9b51c1c21b50b8a3fb3bc70a3b3b99276b3aed837b2cdbcc2b24db5ceb212412fb165a476b0c56063b0b95f43b06d8ab0aec7bfd4adc5539ead731961ad6b0d87ad41c191ad32a242acb2aac3a952a3d9a8a5ac96a86a6d81a811d179a7ce9e31a6f5d577a6db3693
  | 5, 5 => 0xf7414dddf6862e78f517b953f3423218f326f904f223f341f12e6937f0e9bf22f0d3220ff0cd2f6ef0295084efd2a1c3ef4c9d72ef41e333eeeaad0aed3d5ec3ed3420a4ebbbc13deaa7b8eeea107abbe9585e9ae906cd10e88cecfce7d48a38e7cf793de7cbe190e7a4c106e65c2ad1e559c614e50b4998e4e3f433e4bc36a4e3ac8f3de296daf9e289002be20fa79ee1813b6be0a51fe4e0a4004bdffa2fa8de9de427ddc13115dd0fde50db6d4315da5625b6da496458da4841f0d91c4c91d91be07fd8ae69e0d75998e2d74950a4d6cfaab5d6440ce0d5f85369d5e64593d558ecf2d31070efd30638cad2d3d01bd2bf6e9dd287efe4d25ec811d1d63cd0
  | 5, 6 => 0xffbcd489fcc70d3cfb64177ffb25ba5cfa2dcdc8f9bc2a50f990e071f98e0244f8e44062
  | 6, 0 => 0x3f6af7753f6479383ea163cb3d45a29b3be970a93aa69dd83a9ef4f838685b0e385ec8e5384485d7380242eb378eeb7936f9446f3483af6e3452812731a80ded2df7e5342cc19fda2c72e1272c4877812b7939922aeca9292adb6a2a2ab476292395a0e32313ceb721d2f2dd21c98ad1208dcd171fe660b91f67255c1f65d2121c69f4651c2b91e01afd6b9b1af15dc11a30ef2319da406216d7f0e015ba0beb134e83c412948b9b128d66fb11ac5fa5110cd4ff109f5ec70fd568ce0ef458310e5af45c0e1cb4050ca4cb440a625f7c09eaa88c0994c1c509310292091720e508a582c60711df5306a72c5f068985ba0323eb3002ba013b029e0a3401747920
  | 6, 1 => 0x7710c424766ca3b67493c4e07407ca1a73f2fc8a73c631b0734caeea730a8292721ce74f7130ad8f6dc3019c6dbcc28b6daaec266d3b18e96cd928816cd59d716b26dd0e69e39a5d68b6b4d4686ed04f68420393675fe497670f24d1670c46a4640fd9c661acb03860855670604c94185f5742815f4ab62b5e63dae35e6198e25e119dbf5d0e41fb5cf4d2525bafac8c5b25c0045a1c091959ec11cf58f63c6558f1d00356fd873c5552ce985436e9a85366037953476869523241d651be7225519c681a518fca975096e820501b71054db5d9b24d7874084d0b67864c2eb4744bc13e3c4a002b7b48727a0247f8c45244c40fa44446364143e5a6ea42ab7d4b
  | 6, 2 => 0xbbe5f767bb78fa15baf32166b99e7f7ab92a9ab6b796f743b66647b1b5f8d179b5f0be62b5891973b4d7401eb4929f1db341a186b30f88b7b0895a51af93e06eaedfb9e6a967b509a86a6d81a60b8ae6a5a38837a576a76fa41fe39ca30ad715a29f51a0a2965c22a086d4d2a01711039e4905439d1f6fec9c1bdd469bdfa12a9b273e6696f76f9596800abe949eeb849491ac1992590b0992032442912c7f739113e5438f8041d08ef90e758be91fc38b8e7110895ee120889e72828850daf3883e11d28747e9818715e09a8663251d85933677812576f380dbd25b809e439880571aa07f60166a7cb2496b7bb003667a7ef467795292f6777c7dbb77130625
  | 6, 3 => 0xf9248aaef8b71476f6862e78f6194ea3f61500dbf1474e22f126980cf0e9bf22f0dd32cceff65784ee82f3c0ee6432c6ee31682ceb8a28b6eb191498eac8395dea01995be8ec77c6e8c92918e864a89ee63fe7e1e5549f1fe4fac21be3671ea8e17805f1df9b2bafde9de427ddc13115ddb676d6dc502ae6da90f8f0d9ec5d2dd93e4dbbd91c4c91d7fa04c8d7ccf23dd772ac26d6e04b7ad6dc53aed64c046bd57ca830d579ca03d50c53cbd4ec02b3d3d117a3d3bcb625d2ad4b35d0fd7416d0b1d339cfd7de03ca1aedeac921681ac9193029c77c2abfc72c658fc6ba47ddc5e73fc9c4539c56c3c051f7c1a9de74c0b515ecbffd4df6bf8a61d5bf67a6ec
  | 6, 4 => 0xff8168a2ff7f26a1fe8d4fd5fe78a72afdd207b7fd3ce970fc9147a8fc34942dfbc71df5fba20aa8fb2b1550fb19a5fafaca85f9fab971d8f9d48034
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafcf7e460ec5e73fc9bb341e12b5f0be62a967b509a1841c5a9d544d899113e5437d6da2187a230fa4771306257407ca1a6ecbae435bafac8c3d562263208dcd17104786800f0260ba0d6ebd4708a582c6
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000c000000a0a0a0a0a0a0a0af0e0e0e0f0e0e0ef0f000000000000e0e0a0a0e0e0a0af0f050500050505f0000000f000000c0c0c0c0c0c0c0c
  | 0, 1 => 0xf0f0f000c0c0c00f0f00000f000000f000f000c000c00f0c0c0c0f0c0c0cc0000000c000000f0f0c0c0c0c0c0c00f0f0f000f0f0f303000000000000
  | 0, 2 => 0xe0e0e0e0e0e0e0ec0c0f0f0c0c0f0ff0f0f0f0000000000f0f00000f0f00f0c00000f0c0000f000f000f000f00f0f0c0000000000303030303030303
  | 0, 3 => 0xf0f0f0c0c0c0c0cf0a0a0a0f0a0a0a0000f0f03030f0ff0f0f0000000000f0f0a0a0e0e0a0af0f0c0c00000000f0f00000c0c0000505050505050505
  | 0, 4 => 0xc030c030c030c03f0f00000f0c0000e0a0a0a0e0a0a0af000f000f000000f0f00000f0f0000f0202020f020202f000a000f000a00101010101010101
  | 0, 5 => 0xf0f0f0c00000000f0f0e0e0e0e0e0ee0a0e0a0e0a0e0af0f0c000c000c00005050500050505f0c0f0c0f0c0f0cc0c00000c0c0000000030303030303
  | 0, 6 => 0xf000f000f000f00000000f0f0f0f0000f0f00000f0ff000f000f000c00f00000f0f00000fc0c03030c0c0303303000003030000f000c000f000c00
  | 0, 7 => 0x303030300000000f0f0f0f00000505f0f0f0c0f0f0f0cf0f0f000f0f0f00f0f0f0f0c0c0c0c00f0000000f0000f0f0f0f00000f0ff000f0f0f000f0f
  | 0, 8 => 0xc0c00000c0cf0f0f0f0c000c00f0f0f0f0c0c0000000000003030303f0f0f0f00000c0cc000c000c000c00003000300030003f0f0c0c0f0f0c0c
  | 0, 9 => 0xf000e000f000e0000000000f0f0000000000f0000000ff0a0e0a0f0a0e0af0f0c000f0f0c00f0f0f0f000c000cf0a00000f0a0000202020202020202
  | 0, 10 => 0xf0f0f0f00050005f0f00000f0f000fe0e00000e0e0000f0f0f0f0f0c0f0cf0f0f0f0000000f0000f0000000f000000000030f030f00000000f0f0c0c
  | 0, 11 => 0x30300000303f0a0f0a0c080c08f000f030f000f0300a0a0a000a0a0af0f0a0a0c0c080800f000a000f000af0f00050f0f0005f0f000f00000000
  | 0, 12 => 0xf0f0f0f0f0f0c0cf0f0f0f0f0f0000f0f000f0f0f000f101050501010505f0f0f0f00000f0000f050f000f050f0000f0f00000f0000f000f000f0f0f
  | 0, 13 => 0xe000e000e000e000050f0f00050f0fa0a0e0e0a0a0e0ef000f0c0f000f0cf0f0f0f0c0c0f0f000000003030000c0f0c0f0c0f0c0f00c000c000c000c
  | 0, 14 => 0xf0f0f00105010501050105f000f050f000f05000000003030f0ff0e0f0e0f0e0f0e00f000c000f000cf0a0a0a00000000f0a0f0a0f0a0f0a
  | 0, 15 => 0xf0f0a0a0f0a0a0af0e00000f0e0000a0e0a0e0a0e0a0e0000f0f000f0f0f0000f0a00000f0af0f0a0a0f0f0a0a00f000f000f0000f0f0e0e0f0f0e0e
  | 1, 0 => 0xf030f000f030fc0c0c0c0f0f0c0cf0e0a0a0f0e0a0af0f0f0f0f000f00f000f000f000f0ff0f0f0f0c000000f0f0f0f00000303f0f000c0f0f000c
  | 1, 1 => 0xf0c0f000f0c0f00a0a0f0f0a0a0f0ff0f0f0f0e0e0e0e300030003000300a0f0a0f0a0f0a0f000000000000f0ff0f0f0f0f0f0f00f0f0f0f000f000f
  | 1, 2 => 0xf000ff0f0f0f0f000000000050500000505005000500050005f0f0f0a0f0f0f0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x1a01000641901001841501171641500061440a13120641101000640a0c010640a01061040f01000640e0d00064040c0b0640a0006094010006084070100064040501004040103004
  | 4, 0, 1 => 0x401250041c1e01004192400064152322004041e000941921000640401002040a1e010041f0100064041e000b41a01170041c01061040100061d40406100941c00060941b1901004
  | 4, 0, 2 => 0x4012d0042c01000640a01290641a1e010040401002b40a2a010641901170040401172941a01061040100062841a0006094152327064190100064010610084260d00064041e01104
  | 4, 0, 3 => 0xa0117004040006094153300064191e12004191e010041512320640a0100064150117314193000064190c120642f01000642e0a01004190c01064190106104190006094152322104
  | 4, 0, 4 => 0x401171041c0117004041700094193400064
  | 5, 0, 0 => 0x2300063f3753e23120006515231210205153d01000653c040100065152301002b51a1200063553b2300060952300063a365230412030053923120006515231e0037515381700355231700373651523211700515121716355
  | 5, 0, 1 => 0x3923380006512000635445152300180953b230c0106523041e01005401912000653b23010610540041229065152312002b504010042065152324170051523012d00543120006355152342064153b23001837540010006365
  | 5, 0, 2 => 0x152338000652307120006515401e0100515230117005231200203653b491200065152310483751523011810515121606475392312170053b230c12065462312001854523010006523041e1200500041e01004150100063a5
  | 5, 0, 3 => 0x15234c120051a2301000651523300018515001837355391206103550a231206105150006093550f231200065154b0100065041201170054a230006375150e00420653b2330000653b0006373553b26120006515120048355
  | 5, 0, 4 => 0x150e121700523010006445151206103553b231e010051b231912005232a420636515234f00065001a010006423191200185152338170051501061035515231217165231206104e53b3c0100065150100064d546120006355
  | 5, 0, 5 => 0x230610373651530000635515232106105152300203754004010006523120006515154012291851c23120610523120006445231200065053b231e12005230400063a50401000b06523041700375231200061d5153c0100185
  | 5, 0, 6 => 0x15232406105572312000650a120100065155612000651519010006515121710355191200063553b233400065150155000651523010048554230d0006515234f1700553231200065010006353651538000652515380610355
  | 5, 0, 7 => 0x15591200065582300063753c1c010006538000635365151e010035539231206105152300060950401000609546230100065040100290652304120020523121729365231217004453b230006375042a010006515120300355
  | 5, 0, 8 => 0x1c1201000650a23000637515230c420653b231700375235e1200065151e1200355150006093a51217003536515235d00065152301061052306103f375152301005c5041200060955b23120006515011755005152300065a5
  | 5, 0, 9 => 0x1523000662515120006615152300183a523042a420651523000660515231e21005230006374e53b40010006515231700095154900420653b1200183551200063f35504120106105151229065f5390006373553b2300063a5
  | 5, 0, 10 => 0x150e1206105152312006451523172937523191200065631200063550019010006415230103005151210483551540010018523120610085152338061051523300006515000637355152612000651523011710523190100065
  | 5, 0, 11 => 0x1500063a3552301170036515233017005151700373552312000628566191200065153c0100065154001290651549121700523122d00365156500063a504010006355230406103753b2312002051c23000637565041200065
  | 5, 0, 12 => 0x231200066a50438000635515236906685671912000651523050100515234c3000515231e12005041e12010053b230100185230100063f5231912170052304121729515231e004251a2312061052338000636515231e01005
  | 5, 0, 13 => 0x1512006d3551523011048515233400065156c0006355150100065f53b1b231200504121700355153801000656b120006355152305120051a2330000653923000637523120610445153c011700515230c0b06515231229205
  | 5, 0, 14 => 0x150100063151523061009539120018355152300095c5401a1229065231e7101005632312000653b0100063553b23061037515232d0037515232a42185120610353651523706f0050401000637515120020355151200066e5
  | 5, 0, 15 => 0x2304122d005152300063a5150e00063752c231200065152317003750a2312290651523736f005231e711200515010018355152318103750a232a12065152300067253b232a121751a120100065452300063753b120006355
  | 5, 1, 0 => 0x3b23240006515231200765152375000650a120006355230438000653b121700355230006093651549120610523040117005231200067451206103f3551540010006515231e000b53b380006355152a42063553b232100065
  | 5, 1, 1 => 0x154001170052319120610515231200205153c000609515781255005152317003a523010610365231200067751523300610515061037355120006354e5152301002056b23120006500040117004153800183551a230006375
  | 5, 1, 2 => 0x15231e01105233000063650006373536515230125005152100063550412000652504120610355392312001851c1200063551523000679515121729355153c01061053b23010006515231e000952e0a231200523000637445
  | 5, 1, 3 => 0xa230100065154030290653b23011700523120300365040c0100065152400063550401000610515231e12105151200067b523121710365230106103f5151e49010051523121731515230048375157a1255005401a0100065
  | 5, 1, 4 => 0x401229063653b0e1200065230100064e5157f2312005000a0100064157e12000651523007d375151200067c5462300063753b231218105151b23120053c0100063653901000635504131200065151e49120053b233800065
  | 5, 1, 5 => 0x152383000651549000637582230100065157a491200581231200065231e12003657a19120006523040006095150100063551523061037515800006375152338001854523120018519120100065231e010036539120006355
  | 5, 1, 6 => 0x40106104001c010006439121700355157f0e120050a23121700584230d000653b12061035523040106105157e12170051501061031515122d003551c2301000650004000609439380006355153c1e0100515230117295
  | 5, 1, 7 => 0x231286000651512170035515400106105152303003751523702100515121810355152385120051538000635565040006375152306103a5150117003554512000635515231710375231217004e52319000637515400006095
  | 5, 1, 8 => 0x230412171053923010006515402906375152300068753b19010006515011600065230430000650400063735523120018445
  | 6, 0, 0 => 0x1523731200066152312176f006230412004206688152300063766615230100066230412010006640231200063663b23120d0006600152301000651523011700066153d2312000663c230412000660039231200065151200063552615232a12061061540233000066
  | 6, 0, 1 => 0x15230e1200066001523121810523120029063660015233800065001523011700500452312000651540120100066232a1200063661512000610356003b23120610515231200063a6001523122d0051523121700376152370121700615231200064460004120100065
  | 6, 0, 2 => 0x3b2312010006615231200065268915231200066152312061035615402300063763b3c23120006615231200064d646152312000660023040006375154b231200066661523121700600150e12000650015231217005152373121700667152312000663b15230006376
  | 6, 0, 3 => 0x15232a1242066231200063536615230c120006615230029063764023041200066152313120006615231200421860023120006445841523120610615230c010006615232a000637615231201001861523010006106153c2312001863b7a2312000660015120610355
  | 6, 0, 4 => 0x15231200068a600152300183751570491200066151200420635623041200290660015230006095151201000635615231206103761523701206106153c12000635623042a1200066003b2300063750012000635365152319120006654152312000661523125500066
  | 6, 0, 5 => 0x15231203000661512008e0635666152312061060015231206105152349120006615231217061068d3b23120006615231200068c615652300063761523008b0637600152301061051523121755006157a12000635600462312000651523120d000663c1c231200066
  | 6, 0, 6 => 0x1578231200066154023120018615231269000660023010006365152312240006615231e01000660015233000065001500063735515238f1200066152300063735600154912000653b40231200066153812000635623120006373661523122100066157a232100066
  | 6, 0, 7 => 0x157a23010006615232a12001861590231200066153c231200066154023122906615230100420663b1512000635600153c010006523041200063560015231203005841523000637615231e1200066153c230100066001523121710500231912000653b232a1200066
  | 6, 0, 8 => 0x15231200069261523120006916152312008e066003b231200185153c23121700615237000063760015231e12005157a23701200600231217003651540120006356157823121700615231200291860015231e01005001540122906500041200063551523120100066
  | 6, 0, 9 => 0x230401000653b152301000663b2312000635615230006373a6001523121048566152300063762304120006376151200290635600152300063751523170006376157a231217006152a12000635615231200065f6152338120006615231201170068815231200066
  | 6, 0, 10 => 0x3b1523121700615402312000660015400100065152312000620615231206108c6001512001835500152300063a515402301000660015231700375843b23120006600000401000641523120018356152301000b06623120006103661523120006316003b120006355
  | 6, 0, 11 => 0x1523120006096002312061036515402312170069315231200066001523120020515231217002063b231200063763b2370120006615232a1200066152301000609615230100290668d1523121700693152301000660023041217005391512000635615232a0100066
  | 6, 0, 12 => 0x15121600063562304120006106157a2312061060015230100185401a23120006615232a1217006663b2312000663b23120006446003b2312000653b2312170006615231201061068415120006356153c2312061061523120018376003b2301000651523000610376
  | 6, 0, 13 => 0x152301000635600391200063551523121729066000a231200065003b23121700515652312000662312010006366673b231200066152312300006615120006373561570120006356152312008b0663c23120006366392312000635600231206103f50015232a42065
  | 6, 0, 14 => 0x3b1523120610615231e1201006152312061031684152300420666615120006356841523010006600151200063551512170006356153c12010006615231200063560015010006355001523061037500231200064e5151200063547639152312000662312004206366
  | 6, 0, 15 => 0x152301000637615237001000660015121700355153c230006376154023120610645152312000661523121700356001538000635500230006373650015232100065152312000694615231200064160023041206105152338000635600152312172951523690006376
  | 6, 1, 0 => 0x1523120006376157a2300063761523122d0006684150e1200066152312001810684152312170061523126f000661523004206376152370004206615230006376863b231912000666615232400066543b23120006615231216000660015232400065
  | 7, 0, 0 => 0x154023120006600230412000653b152312000660015230006375157a23120006615231200420661523120100066153c23120006600231200063650015231206105152312000610600152312170056615231200066001523120006515231217000660015230100065
  | 7, 0, 1 => 0x152312000637615237012000668415231200066001512000635515231200063560015231200185003b231200065152312002906615232a1200066
  | 8, 0, 0 => 0x15231200065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe4fe3055265103b93f8c1fc94400ee4de307ffd1e7f383f0c1980b860
  | 0, 1 => 0xffcfe307f27f1833e3f0c19c1f860cc05c307f27f180c7c0f3e6494400
  | 0, 2 => 0xee4de3066dae1ffffe8800638079cce0fc3067c7e1f3f92880067f479f
  | 0, 3 => 0xffcfe307727f18006c073fff94400fe4fe307f251003f93f8c0ab66bbf
  | 0, 4 => 0xfc75ff1ff27f183b9378c19f1f860fe4fff07727f183383f0c0236439f
  | 0, 5 => 0xffca2007f27f183b9378c1fc9fc6011b01cfe7c7e1f330170c0036039f
  | 0, 6 => 0x30703c18002effc06c003f9f1f860ce3fc31e6dae1fcc928f019c1f860
  | 0, 7 => 0x33fa2007ffd107fff3fff9ff9fffcffffe3018201e03ffe883f9f7f87f
  | 0, 8 => 0x7ffff183ffff8c0000039ffffa2006602e180c1c0f07fc9ffe0
  | 0, 9 => 0xce0fc300002ef8000c0007dc9fc60fe4fff07ffd1003b93f8c04490400
  | 0, 10 => 0xfffa3c1ff27ff8fb9378c1ffffc7cfffa20180c00070000073e000bbe0
  | 0, 11 => 0x1b000ff7e7f1833eff0fe4080400fe4fe3018201e03f9fffc7fcf4400
  | 0, 12 => 0xffffff07fffff83f9fffc6236439ffffa20e18f81e7c06c003860e079f
  | 0, 13 => 0xce0dc3008d80e7ea9328819f1f87cffffe3f80000e03f1d7fc60000000
  | 0, 14 => 0x5dfe08d90e7f3eff0fe000039fefcfe3e18201e03b928801df9fc7c
  | 0, 15 => 0xfe4fe307727f182a932880036039f018000e7f27ff80c1c0f01fc9ffe0
  | 1, 0 => 0x31f03cfe602ef83b93f8c1ffffc7ccf8fc3ffffff183ffe883ffc9ffe0
  | 1, 1 => 0xcf8fc3e55fe517fffff8c0071401cba7cbe18000007fffffff9fff4783
  | 1, 2 => 0x383ffffe3000d8007c40c0707ff9fffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf000000556e5317fffffffe000000fadcee2fa9024a8003c421fa4196a
  | 0, 1 => 0xff80cb4780788403e000d1fa5fb7a00000007e9065abffc3bde0000000
  | 0, 2 => 0xfffcef7fff865bfffc0001ff01decf00fd8807c789f3f40000005be695
  | 0, 3 => 0xffa0cb5556fdb543ffcdffff00000fadcee2fe900003c003200aa46b3a
  | 0, 4 => 0xd50274f807ec42ab7298a1f1e210f00ffc8016f9a542a3c4a80006210
  | 0, 5 => 0xffa00007ffe77bebf729dbfa0006855204957fd7edfbc00320005be695
  | 0, 6 => 0xf070ec18007fffc3fc00de1f1e278007f109f9686414003cd201a1e278
  | 0, 7 => 0x2d00007ff800abfebfffdff1fffcfff0cb578007603ffc00de1ffe27f
  | 0, 8 => 0xd200357ff801a3ffc3200001e695fff0035068001a00140903fa5fffa
  | 0, 9 => 0xf8f13e0007fe4001c00075fbf6fdfd0fffc7ff8640a803ed2005b8485
  | 0, 10 => 0xfff04817807fe4fc033b01ffffb7efff000187c001b0003ff2e001fffa
  | 0, 11 => 0x2d0002d7e841a03f7c4fb55a14c5fad0ca078287607c0bff25e0e0000
  | 0, 12 => 0xffffffd7ffffe43c1fff260a4623afff00367ab876ac3fc00d9e0e1def
  | 0, 13 => 0xf8c0362ff825bebff29de1f5e27efff0cb780079a43f5c3bd7e041902
  | 0, 14 => 0xfffe2811ac483ebc4fc001e6ffffffffff810760aab400015fbf6fd
  | 0, 15 => 0xfadfb6af807fe43ebf3b8e1fe1def0fd0036fd6fff57c1c3b01fffffff
  | 1, 0 => 0xf2f0ec3fe97ffebeb7ffabfffe27c0f8f13ffff80003ffc000be05ff92
  | 1, 1 => 0xff8fdbe57fe53bffff3bde051e214fafcee3800001bfffffff9ffe1d83
  | 1, 2 => 0x1d83ffff108029000a94081205ffbfffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 149 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 149 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 149 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 149 then wireAt i else 0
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
  | 3 => 2
  | 4 => 34
  | 5 => 283
  | 6 => 238
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf14f700b3dfcbbdd
  | 4, 0 => 0xfb40d679ee3279a6edbc3002ed3420a4ec2e0506ebbbc13dde631e12d968d45fc71339e8b212412fb141ebe4adb005f8ac37a691a5d5ab68a3413e9da1e71419a086d4d29a0cb989974b9009864cc11283c72b7768cdc4bc68a4cb6966c534a460ca70d95539c8474b2ae19d3a442d5f3100f648261620311e41d8cd126046730830513a01e6652a
  | 5, 0 => 0x37f8630f376fd858343fded432ab765b329a2e74326d0d22321c8a31303772052f8f44a72ed8c1a12eb3dbda2dec53182d4e6cda2c5e76b62c2f71302b65acbf2a3a5d152a1210ca28eab5a328e2a17b28158c9e276613ed271367b926f18ee626e16f4a253c66e6241ff7f82395a0e321c98ad1216fb661210846eb21013bc4208dcd171e03d84a1c2b91e01bf77f971bc716be1b6cacdd1b0163da19da406219cf69041717e8fc16e1e8881697e92b164e919915427bc51512d3df12948b9b11ac5fa5110c83000f0260ba0ef458310ef216300ec24c770b8f4ac208d86fc708a582c60658de2f053ff4f80523a21204d8043003f3e906023525150023559f
  | 5, 1 => 0x73ebf78772724afc72647b62718875d67130ad8f6eecf4856ecbae436eb711496e5a87dc6d3b18e969a212f16922e000686ed04f67fe672b67c27c2c6780c2e866878c3464d62f5664d2d4c664aa46fd63508bcf6102ba2660c3122b608556705e59ab775dbfa6d75c095e125bafac8c5ba323ba5aa990ee5a28787c599dcdbd578e61ba56370fcf5539c847546ba53e5347686952c58ad1518fca97517fd1865034b3544fda31db4fbfa50d4e0ec74a4de880e54de3aa564cba39774b768b284b22f3924a55577347e460474737eb35467be4b745107b9544c40fa4420ca50e40be74154065c1cb403f48373d02a5ec3bfea3323a3c3ce7399f7540386fc7e6
  | 5, 2 => 0xb0723cd8aead4d80aea00b2dae877c75adee687dadd603edad34ee19ab4b065ba885eccba80cf89fa7adadd0a59e61d9a576a76fa32de262a2e45ba1a1fdf3a7a1cbfa98a1841c5aa086d4d2a07b4c549ff4b43b9f064ba89ef3315f9e325c2a9d21b5ba9c541d6e9b273e669ad1f2b49848d7919491ac19935e51fb93293089931a34b892faf80691e8b78191b5d2409113e543909866828f73fa238e2319bf8c563bd48addff538a6502f6897f4eef883a036688054cc287e253258663251d85ffff6384e5d0f284c472ff842a729e8278132481d2e59e8192d85a80571aa07f7fb8ca7d35f12b7bf4df697bc306547964ecea795292f677f3e292777c7dbb
  | 5, 3 => 0xe56f3e5fe4fac21be438b792e4118637e288e073e2457025e1cc03b7e0ff092fdf9004aedf12606bddb676d6dc3555a9db80dfcbdae22952dad2bf4dda661be7d97fc8e3d8489458d7ccf23dd772ac26d7574a9bd550710bd3a77301d2ad4b35d1de983ed17469e9d0fd7416cff1a5fdcf7e460ecf703d85ccfaa4b6c9b624bbc921681ac8913eb4c7790d20c5e73fc9c4a12e64c3a74ba6c3862a67c328cefdc24164b4c232fe10c1e34792c0ccab5ac04ea3f9bf2891a7bedcb4d6bdddf961bcc6d3d4bbe54403bb78fa15bb679fc0badb6f9fba506588b9b444e9b87fd6e2b82ab85eb73768a7b4fe16c1b44b4671b30f88b7b1cdda6ab1591820b0c9d09d
  | 5, 4 => 0xff4136a3fe447522fce7d46cf9d48034f840a0b2f7784efff5f0f440f4d6245ef4a8dc1cf4745e8ef45af9a2f454351ef3071210f2ed2880f2ca73a3f0dd32cceff65784ef2fc12eee31682cedc0c206ecb908c5eb191498e9cd5433e97dba26e62e0954e5ec255fe5e3370d
  | 6, 0 => 0x42ab3da941bbbb9d41a37f50408ebacf3fdbde0f3e7591563e70bac73dffed743de9876c3d6f1eff3d5622633cfbeaba3c55fb053983e33f396d0f6e38c9eb163648f6d534c5507734996d143107eeb32fd609292f4793972eb3dbda2d2ec19c2b11d46e29dfe90327a96b3424bd8a78249d6108240767322397bb5722e0944b226cfde91d626ae71cf4c71f1c311d641c2d5a561c2883c71bc5544f1a7060ed19c45e54170178b315862d3b14fef9e014ecd21f1227ae8810a49abf104786801036f8d60fef5db80fb6f6d10f0260ba0e6d31dd0e310d2b0d6ebd470bbb604909d5b74f0911589f090c821007e169e406b4a1570657c9850620e99a03876782
  | 6, 1 => 0x7ebb14a77e3e48a57e3338b37d6da2187ccd0e8f7a230fa47990861f78f12a1a77f3e292763821f075b96b537516ee3b7361c2ea7348ebdc7344154d72944c267218fd2171f4eae17010d4096fb458d16ecbae436d380ad06cb2dc48696d0a136655fe54641c84cb638b81de620001ae5fa23d215f90f1ee5f4421ba5edd3ff35ebcee5f5dd032dd5d6d0d235d2ea3ea5d06a59a5af908cd58550ce057c4286056370fcf5557695054a8fd2553de039150fd74fb4faa48a44ee98b7b4ee5c86d4ee18ec04ee0f1de4c2c264e4c0bcfb04b7aca9c4aa2d9084a5987c1495a244b494e4b3548d48d6a47e4604746fc9e734638bc0343cbfcf34370c8e142f16d41
  | 6, 2 => 0xc60bfdbac5dd817cc59e75ecc5700b44c4261685c2e08f1ac03d848ac025d92fbf8fd7bebe681753bd59f062bc640ccdbc5f363ebb341e12bb2aee5ab960281ab8ac1506b82ab85eb6072ed9b602584ab453c10cb3e83135b32afe92b2a3e9edb1857134b038cdb0ac2d6267aa1a58f5a9833453a828d88ca500150fa4a5e337a3ff4a9ca3f04d9fa3954a7ca30732c0a2c94220a1841c5aa15648f79ff078e79d544d899b35481d961dd61194177c409374a8b292e607d592cc13e3925c6e2e9257979f9195ae0a907948c5903d756d8feb42498da572488d17cabe8bae7c018a7c967789a9dbc08902944a85ffff63834cfdcc81729c498114018c7f95e64c
  | 6, 3 => 0xff13f26afd61eb87fd1d9b12fc4496c0fb02aea3fab0dc02f43b0172f0dc2aa3efa8af33ef6113a7eec460d1eebe098eecb908c5ec490353ebb17d13e7ec2142e6e07e95e66165f1e5ece2a2e59d0667e56f3e5fe13f0746e021f484dd36efa1dd329d31dceac13fdc3555a9db824017daf47542d929f383d88f1b14d7735298d6d5bf3dd6572792d64db893d5fe7452d2dbdfc6d0c36bd4cf7e460ece1d5439cdf7ec3ecdef792acdeaa29bccbf8a6fc84a408cc6d05b76
  | 7, 0 => 0xdd329d31bc640ccdbc5f363e9374a8b289a9dbc078f12a1a6cb2dc48638b81de4638bc0343cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42001221080c004208180002103001822060000000400208808008c1010001c2020000000800050808000a1000000c2020002840c0000001800c810140908400122308050a42100000841004600c402c80188048264100848c82016401c4024123080592641008388420080990402c53208060246100a1002200
  | 1 => 0x32040c00070818000210100090200c121080d080510180006100409084060001840d9042101a14842034201c406c8008804000000021002203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x38a1052800c930034424a20830b243289207185100083081
  | 4, 1 => 0x20f
  | 5, 0 => 0x45a7106906d66965906166565984503175904155024d2450
  | 5, 1 => 0x50c61a7d071685069f6915d655d32059a7cc75c59541079d
  | 5, 2 => 0x59a41d5969904d031d96575641945d85d5d641a8648d5622
  | 5, 3 => 0x457a565926a59964d042866659a591a0c99d59d9d3311750
  | 5, 4 => 0xa9031054c6d741640959059b69c65631a6195507d04d6417
  | 5, 5 => 0x75f59241a85341885149b4d641a41659532169b41c85c85f
  | 5, 6 => 0x7565da29074548c95a3104562144d254c65d694710650a1c
  | 5, 7 => 0x4575a85ab59631d69d58c9615d56964e559375059a44c1d9
  | 5, 8 => 0xc8564268564da65f6cc5e155d85375a5835e6750
  | 6, 0 => 0x696697b6d85a49aa2169641a6a199169146669c716b1669a
  | 6, 1 => 0x5da59b42699145d5ad597b1a6515966a16ac69c59a46c696
  | 6, 2 => 0x4616904565996915914615ee5ae69a69d85245145169169d
  | 6, 3 => 0x59969159659a41645945b6d059a6ae6a16944116a14919a1
  | 6, 4 => 0x457b6169a5a169185b4534524a171669131665169a75c69a
  | 6, 5 => 0x5a64d16ae59a45669145669369a75d5ad49645385369a856
  | 6, 6 => 0x69669069545a7e145675b69145175cba1461455691456556
  | 6, 7 => 0x45169155b59159a551691
  | 7, 0 => 0x45146145a69a691
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 68 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 68 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 393 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 393 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 271 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 271 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (4, 36), (8, 9), (8, 24), (12, 13), (12, 28), (12, 44), (16, 17), (16, 24), (49, 17), (20, 21), (20, 28), (20, 52), (56, 24), (57, 25), (32, 33), (32, 36), (49, 33), (40, 41), (40, 44), (57, 41), (48, 52), (49, 53), (56, 60), (57, 61)]
def r1sG : List Nat := [0, 4, 4, 8, 8, 12, 12, 12, 16, 16, 49, 20, 20, 20, 56, 57, 32, 32, 49, 40, 40, 57, 48, 49, 56, 57]
def r2sG : List Nat := [1, 5, 36, 9, 24, 13, 28, 44, 17, 24, 17, 21, 28, 52, 24, 25, 33, 36, 33, 41, 44, 41, 52, 53, 60, 61]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [62917932286209]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3a0bcc8d
  | 5, 0 => 0x788d0285782e51cd1010b7e4
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00000000033333333cccccccccc00cc03333000033330000cccccccc00000003333000033000000c0c0c0c0c0c0c0c2222222222222222
  | 0, 1 => 0x333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x371085471065534105
  | 6, 0, 0 => 0x347105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce303e0003bfffff13e3e4ff00fff1003e4c400000e39aa48400
  | 0, 1 => 0x1b00ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce34be000df7bfffcbf3c0ff50ffc8213c0f250f48e39aad8d2b
  | 0, 1 => 0x3f00af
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe3c1d732e335c3d3d56418a177f3a2c96a777819653667d830ead967
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x921
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (4, 36), (8, 10), (8, 24), (26, 10), (12, 14), (12, 28), (12, 44), (30, 14), (16, 18), (16, 24), (26, 18), (20, 22), (20, 28), (20, 52), (30, 22), (26, 24), (56, 24), (30, 28), (30, 62), (32, 34), (32, 36), (40, 42), (40, 44), (58, 42), (48, 50), (48, 52), (58, 50), (56, 60), (58, 62)]
def r1sG : List Nat := [0, 4, 4, 8, 8, 26, 12, 12, 12, 30, 16, 16, 26, 20, 20, 20, 30, 26, 56, 30, 30, 32, 32, 40, 40, 58, 48, 48, 58, 56, 58]
def r2sG : List Nat := [2, 6, 36, 10, 24, 10, 14, 28, 44, 14, 18, 24, 18, 22, 28, 52, 22, 24, 24, 28, 62, 34, 36, 42, 44, 42, 50, 52, 50, 60, 62]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 2
  | 5 => 15
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcda390273bc12e06
  | 5, 0 => 0xe276f2b0cc0ede0eb081cc25afcfd194ad5cf1a993787a548e9d958c89d613647b76594372bf2f3658003a8041682c4a3bc12e0617b655ee023b7c80
  | 6, 0 => 0xd1229a479e7b792b9c0899408159b529616ad6cd3a2c7bed1ded6f731a3d9d91
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaab5554000155540002a802aaaaa802aaa9111111111111111aaaaaaaa0000000141414141414141422222222222222220055555500555555
  | 0, 1 => 0xaaaaaa00aaaaaa01555511115555111002a8000002a80005544444455444444aa000000aa0000000154015401540156a8022002a8022005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3240432104
  | 5, 0, 0 => 0x3fb21536b2453b210503b2443eb215321a753621d53cb2153521753b21a5362105369215032104382475365215
  | 6, 0, 0 => 0x3f6821603682453e68216368b21636821a6036b215003b21403621a5
  | 7, 0, 0 => 0x368215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c003bff87ff8839ff89ffade4eddfffc8000000678f1a90d89100de0eddf
  | 0, 1 => 0xff3ffff1f87ff8806007600721f1220e43e24403183b01f90f8910739f13f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c006dff07ff2431ff25ffa94ec994ffe10209a5678f1ab589b359fe1b76f
  | 0, 1 => 0xff3ffff1fafffbece00da0076bf7efbc03c91207186d01f14f257c639e4bf8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 8
  | 5 => 33
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7b6949bd8538c208b8ddeed6fc72f2f5bc538294c622fae1ded6f73177f3b5f
  | 5, 0 => 0xf9ab7ccccb4a44f7c9e2d608be60ee6dbcda4e93ba7fcd8db63a281592d970df8e7760287a39868463e269ae619201265bdad971503469f94a70dfc03b0dd7453aac5030320c5da431c95a622b8d307d24aa313a24017aee226651e715ea8946137ba511134f4da411ea56c111100f440c99170a0a75f436058d093701ad06c900e8afbd
  | 6, 0 => 0xf9219bcdf438b0ceef945754e8572463b9f5ec8eb88e7d9fa92b7524a4e5cfac7d2307bf4a8681083ee011902957f7c720b8053b1a38d81412ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8000000100120408000210200008400000a102000284000048100002104080000000002104003884202002104061002202840088004884200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40132100
  | 5, 0 => 0x575e575db7935cb57a83598577765353
  | 5, 1 => 0x5
  | 6, 0 => 0x6ee66f6ffe66f6666f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (4, 5), (4, 6), (4, 36), (8, 9), (8, 10), (8, 24), (26, 10), (27, 11), (12, 13), (12, 14), (12, 28), (12, 44), (30, 14), (31, 15), (16, 17), (16, 18), (16, 24), (49, 17), (26, 18), (27, 19), (20, 21), (20, 22), (20, 28), (20, 52), (30, 22), (31, 23), (26, 24), (56, 24), (27, 25), (57, 25), (30, 28), (31, 29), (30, 62), (31, 63), (32, 33), (32, 34), (32, 36), (49, 33), (40, 41), (40, 42), (40, 44), (57, 41), (58, 42), (59, 43), (48, 50), (48, 52), (49, 51), (49, 53), (58, 50), (59, 51), (56, 60), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [0, 0, 4, 4, 4, 8, 8, 8, 26, 27, 12, 12, 12, 12, 30, 31, 16, 16, 16, 49, 26, 27, 20, 20, 20, 20, 30, 31, 26, 56, 27, 57, 30, 31, 30, 31, 32, 32, 32, 49, 40, 40, 40, 57, 58, 59, 48, 48, 49, 49, 58, 59, 56, 57, 58, 59]
def r2sG : List Nat := [1, 2, 5, 6, 36, 9, 10, 24, 10, 11, 13, 14, 28, 44, 14, 15, 17, 18, 24, 17, 18, 19, 21, 22, 28, 52, 22, 23, 24, 24, 25, 25, 28, 29, 62, 63, 33, 34, 36, 33, 41, 42, 44, 41, 42, 43, 50, 52, 51, 53, 50, 51, 60, 61, 62, 63]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 71
  | 6 => 1268
  | 7 => 1909
  | 8 => 443
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbe52e1dc
  | 5, 0 => 0xed8efba4ea018f6fe93c3469e805bf83e3e8b453e3432c96dc51d04fd834dea8d0b0ed94cf045485cc6024cacbba5e02cae43692c445a2b6c3db196ac38162a2c2de7170bce94de9b343b896abbbea46a6e374a1908343a68eeb8ead8c1450588b6e899089b6ebfc8352b69f825f0b4a7dcafabc79491e5f7904105575799d06737f3f2a7120e6166643ab675ce3d4105980714f531553994eed7b194dea96034a1b14aa465adb3a45ed4a0f444a7a16437491ef3d2c6bb2364274d0343b4fb931e7a428247190b5243488c51ed2fccd1e17a9311df3cfd9154f85641316f36410c480c6099d0594093aa82509139f030805966204dd079704afa38702474759
  | 5, 1 => 0xfbfb2b83f9130859f6326a1af6166caef55111a8f19bcfb6ee6e90cc
  | 6, 0 => 0xcbe042f0c8cbb280c0dd6490bf72c9d0bcdfd280b9c08e10b7d13890b7630b20b3302ae0b2abafc0a9854f50a917e9a0a7edde40a03b6990a01c30c09ff90ce09f32d3509ee512d09d3464509a0ecc4098e818309861dab0927c23408f80c4308d24ac408a101bd086f4a46085d874a085a890707d92f8c0793b6d60754a7140743886807351f29072f66ab06ac9b8a06a5c52f068bac9706845f9e064dca6c06412d5205f030eb05224b9d051de1c104e91b9303c0c9b80387705902d156a302cf27d802c2107702c07d6502bbf68e02aee6150289305d01fbdd8301de5fa10129970201192c7b0115b77e01068613010342d100dbafa900b1af4e00438ffd
  | 6, 1 => 0x1b3757f51b23941d1afa1c9c1ae7e3841ac8e8961a415aaa19a1836e196c97e8193a83fa192dde0a1904c0b719019604189f084417f30ffe17e2da6717d3b92517d0931a17c0240a178680b21747dfed17441f12173f262e172eba1716d6650316ad323416a577ea1666ccf21662461b1618a6df1616a04b1614d321150a53e814c105ba14974aac1401165d13ff1bdc1357f8d512c9f22f1297d0301239e65012394b8111c178a1118f83c71176375f116f9b791132bf0011179c131091a6fb107f7899103a0353102ed6560fa481bf0f79d92b0f6414450f34b1e10f2602ec0ed6edb60ed55aa40eb3e65f0e3573d50e1aff220d8251dc0d6513260d3e7441
  | 6, 2 => 0x2a9bcaec2a83f49e2a3e6450297d80812974d866296f3ef42906608728b7797e284cc5ae2836c60627d44fcf27bc2732279f670d2746c7e527446bdb2723ca1d2702bcf426e617d7269a5d3725d5d27025a1f0782586a6f7256b42772566ee292563a9ae254d5fef2520bf59251e0d66251157f124861e07247f620b247bc46124670322242db4e22401338a23665c8e234808ac230989cd230502f622f62b1c2287a4192283ad882281ef12227baa3122493e39220daa8b21954f9b214e229d21280abe20affb5c207d1da7204599f31fcdb5c51f7f0f911ddc186b1da996301da461061d50b6411ce3a43e1cdc860f1bd8fb411bbf72901baeb44a1b41ce0a
  | 6, 3 => 0x3649e78c35d0a874355c7f79352ad430351b3dc6351aebb734ff752034fd004c34c1515934bf797634bc0e6d346ad2c33430d320342bde5033ff8a1933c0967d33bc0fa6337b179d3360d8373360c6d33357b701333f394633313b0e3319478e330ced7532a210c4328fba3b328f63af321178fd320b23e631f1e2de31d5af5e31bfec5d31a5229f31801fb6317bcb68317158323165fc26315a3819315212ec311146e130f08c6b30177cfd2f8d63c72f784b022f6288012f1e670c2f11ae742ed483652e98b8a22e75e82d2e3e47cc2ddfd7482db0e7062d6386e22d3ce7fd2ce43ae82cbc77eb2c4d49ff2c15fcf72b8b20782b6fe7e02b3f021e2b38bd3d
  | 6, 4 => 0x42e80a6a4247b1f542389017421df47341eee9d741c7d0ff41c5554e41c0ce774193c35741857df24183073a416e592241525a854093e5924068dc4440440daf4039eedc3fe859f63fd573bc3fad27e53f880f533f75a4123f73a4333f21cab43ef3b0d83ef1a37e3ef1a0e33ec7a3c83e652f5b3dc841f63da809ec3d6d0c973d4754ba3d2aaaf73d0fc8923cec1fbc3c6a15803c4ecb713be5f8243bc6b2ea3b7faf513b4c76bb3b4041c63b35cbb13ae9e1633aaf3d103a0f25f839d97f2939d83f893906f73138ff94b438f0e0df3842614037e1a9b437be97c637b9e3d53762e39b375fb4b03750d53b37475e8f372558c9371508823712bae2365ddf89
  | 6, 5 => 0x4f9bc8d14f65c77e4ef1c9204ebf41f34e2dd73f4e06ce154dda328d4d4064864d3e64754ceeb8a44cecb0324ce8c4094cbf94614c9656674c1470b34c107a224beaa9084bdfefdb4bc205244bbcc0a34bbb45984b423d644b1eef4b4b1349174af11fb24add5fd34ac43aa04a8115b34a09ea414945224948b5ed3a48b5a3a2488a29bc4876857d486c10604847afe44823afc847c01a734768e50547472ad147437bed46e596024673009c466922ff4619212145d13f1e45a06434458dee534569b633456561e54552901b454bab3d4532692b452ef744451f460844b86f9d4496bfe5446a2374441e3fba433241814321833b431cbec8430fa3ec4307fd89
  | 6, 6 => 0x5d291eb35c96f7485c7456145c6fcf3d5c2edd5e5bf6e2025bb9e9785ba334185b9231ad5b7b865e5ae108925ac99c475aa6055b5aa29a525a1c3b2459a5dc64597e1ad95948a11c592fbc9858ef549b5888b115586057835825890e582584d557f2723f57d43baf5739e7d856e1326656d2583c56c14a4956974599568ebd3b5668bf05562c34c655ed9919554303545511476e550b028d54fb740854f4389a54e31f1e549abddd547f4487546607a453aece4053842adb5358270a52b4817152a5504152a303d05277618d52146179520d4d1351f4d68b51d64f6e51a34481517e9372511ca64f510fba9d51001fb750fac2ae50b6a942502159fa4fdf9412
  | 6, 7 => 0x6967f8106943960569034aad68cb94f368c3e63368c2e72b68b3417e68893353683774ab682e3dda67a70eec679a87466754e507674e9166671aabc766ad3f1b668cb6e8661b36ce65bc215b65b76dc465b2c29b65741424652bdcc2651ebc0b6512871665081101648b712363f63a2d63e16b4863abc47963979f5f63244e03630b3d06630a046962cf693861d067f061b9dd8161a02c38616e764e612f30d0611c5796609516b36079c622601169dc5faf886c5f8cc7f05f86830f5f5478a55f3f04345eed31075ed1ba705ec4324a5e91bec65e8e53bd5e0e3aa15dff238d5dde25d75dcb69ec5da523ab5d9abeea5d8fe57c5d8f6d6d5d58bf6c5d2f6394
  | 6, 8 => 0x75ad10e87589e9ee74d9bc0874d190a474b0449f74a51df7743415e07424c99873af6485736e188473651c0072b2f52d72a6204672a1b7ed726722717252e043722183d071f8dcfa71c79fda716a0705716499b17140ba0171276455711cee4070de5dd47017e3e86fc8abd06fa204a56fa1e49e6f9a3c8d6f76c52a6f5febed6f43da8a6f37a7356f1df08d6e8ab4ed6e79d1916e5cebca6e35ca656e2c4afb6e20db946e1f7be36e1cbf666da375986d3cd8316d1cff7d6cea7d416cda42d96cd5bc026ccc21e76cc3623f6ca98b626c7b6a406c413fb26c19f7456bff876e6bbad2116b409e726b204b876ae697af6ae4c6a86aa69c056aa330fc69b5ace1
  | 6, 9 => 0x81c2004f81387ec28078dd0780698ae9802e98958012aa8f7fddcce37fd3e3c57fbe7eca7f470aa07f3d77f07f28d9607f11fda17ebfb4f47eb5646e7e9ba30a7e8cc7797e018c2c7dfdca617dfd97497dfd4c087de9dd567d7ee4447d7976f07d32a3117d2c5e307d1360207cda27567c9a9fe37c6e42f97c61e59f7c53574c7c1e1da77be6a6c97bdf92637bc041e97bbb68bb7b703b457b50d8c27b4c84747b2f647d7b198bba7aa10e0e7a5b435f7a1210f6799ca212797c8e957903e15778ef201878c40e70785ecb3f782ed4847805b84778035c1d77ebb1d677d9de5c7750d56b773db87776d37d4076c01cbe76b5fadb7635f33275ec0cd575c163fa
  | 6, 10 => 0x8f0d56378eff2ba68efaa4cf8ecc36ad8e0e5d218dad690c8d5fd58e8d4017ae8d351d4b8ceb69ec8c7b87998c7adff28c02c6eb8bf621418bab1b348b70d0088b6ac3bd8b3f122e8b15492e8b0e10c88ae50b6b8accea258aca41ad8aa1a4b88a9d6f3e8a57968989e3af2c894da4d48903ac0788f4b8a488e688c988e1453f88c259ef88b1b53a888a072b8887a70f8876c2de887512ce883874b1882e237a87f46fa287a3a048879b073b8794ff9a87868de0875358c386f0407886bc302e86401292860d383486048db7860122ae85f7f5c185737f8e8571af228569166e856256418550f4c884e01b728462ca7b83def2228352b69f8351e32182d64163
  | 6, 11 => 0x9bdbbf439b99e52a9b73fd8d9b6eaf019b17ff769b1408e59ae941099ae0e7759a9e05e89a7e6886997b910a996c81dd996babeb991b1b0f990d7904982f311a982aaa4398080fb597f320e497ef6fce976afd059742cf4597399d3297195a6d970f407296b46e9796a456849695a78f967e2306966c73c896670f7396469259963367f7958c540895885daa9573ea7f954a6e2794d6c8c1941c5a53941ba45193add11a93a3fb7c938cc636937c57f69366d140930055e392d1b60792b36d6392943de3929017479281c02d924fb3c5924f3b849215ffed916b97ce91687ac191444c5491405e299107069f90cf6d4a9058d04e8fe79d438fbf15748fbd39ea
  | 6, 12 => 0xa7dd134da775be53a75954efa6fdd69fa6eeb434a6af8801a6ac6ca6a676473ea6462bdea5916f50a5815f1ca5709952a5678a2aa52d7c28a4e849a5a4d0e5e7a4b3c504a4b314f0a4440e59a3aa9489a38e3900a36022eba32e1b67a3195a28a2c0b33ba290adf1a2405b21a22b26f3a1d7fd97a1afe366a16c7cb3a07a3b33a075617ea0716e67a0648877a0612b1fa034b4109fe419569fbfc3709fbab7649f5ce40f9f527f0a9f2ab8949f23a29b9f1d8ee29f105d979eb784909e6d60fc9e40c3939e30321c9e28c9cc9e1cd6d79e04a8a29dec442c9dc936fa9d1668d39cfcb8df9c79f88b9c4c8af99c0a99379bfc9e0f9bf6b7eb9bf3c9209bde061f
  | 6, 13 => 0xb3ca1bd5b38a9b92b35db83ab31754c7b30b4c0eb2c149e5b2bdab8db2b1e11fb2a861e0b2949f3fb21473a9b1ff5c2bb1e2d771b1567e1db155d904b11f4a72b0fbd513b0f4b62eb0e05728b0720511b0408619b00a9aa0afe482c1af837ba7af7b09f7af3f6d9baf2f848caf07ce8baf074ed2aee9886caea377d0ae7d37bfae75b8ccadecdad6ad7766e3ad275690ad17f659ad0f63b0acf119caace64e7fac8b1308ac7a8f35abac837bab9c6d65ab70e544ab6c1ff9ab583b07ab326c21ab1d0726ab1081b7aac2f6d8aa815e7faa05a9a1a9e222e8a9b3cc82a97b3773a8bdf71ea88ae68ca8887ae7a8493042a83e4a5da8099fefa808a65fa7f2e35e
  | 6, 14 => 0xbea97c7ebea249b0be89cffbbe5f6d7ebe273d88be22c0dfbe08b09abd7640ccbd4e9d46bd4d80d0bd322760bd2d9389bd1392bdbcfb2c9bbcf5cc57bcf39ddabcae9b17bc9afa7cbc8ae269bbf96000bbe5b401bbdffb08bbad1a25bb9d040fbb9858e6bb58d1b1bb4d28b5bb40a914bb3ac011baa34debba889ad7ba4d3daeba2d414cb9c45214b9b9e293b986622db9811da0b96a36c2b8fadc53b8efc459b893a5a7b8520120b78ec735b76970c1b754a99db7236463b68f9474b6429119b5fbf79ab5c9253db5b95c08b544eb8eb505a7dab4fc1911b4f5baa9b4e78e7eb4d51713b4c7d71bb46fb48eb45e0d81b45c0edfb4431efab40b7e16b3f64444
  | 6, 15 => 0xc9f27e90c9a27cbbc9997946c98b1e0bc9895831c94acc88c942ad11c9408d16c8f9926cc8df4ba4c8ddf7bec8dbedc2c8b61c9cc861346dc844512ac7d880e7c7c50422c7becabbc77284e0c76e7eeec7635589c74f9d50c746e307c745185fc6e548b5c697b942c687b35fc663557bc659f0bdc60794d9c5cebfd2c56f0d0ec5571508c53b179cc535aa5bc52befe4c51e469dc4d3d0afc4704b38c41e0110c3ad83a1c3a64041c3669811c34dd65ac32215d5c2f7355cc2bc021cc2a8f88ac22ed9fac1bc6ae2c0ff4c28c0fc6bbdc0c79be9c086b3e7c0769bd4c07214fdc04c2f52c035511dbf621cefbee846c5bee7709abee41071bebdbb59beb7bbc5
  | 6, 16 => 0xd8ec59efd8d0c10cd8bfba59d87b058cd8767eb5d85333d2d7e4d402d7864076d7386f5fd6faf5c1d6b6c363d6a4c945d69c4b10d61646c1d5deecabd5cb0ea6d5bfbef1d571631fd55326f2d54c52e1d53e6549d504b171d4ea35d4d4281106d40f1995d3d3a7fad3c88f91d38611d2d364b57dd3083506d26a8ef1d1d42500d19dd96bd175b47ed152db11d0d01befd081cd51d07d467ad012e1fad0090e5ccf93546bcf686408cf62b399cee8dd6fce773a63ce210d4bce1f3b97cdec39becdb8facfcd40e3c1cd1094d1ccf66301ccb6918bcc9b9126cc9613e6cc8b7913cc1d54f1cc07429dcbb589bdcb713fc1cb150d8ecad0fe79ca670254ca037ce2
  | 6, 17 => 0xe7635a33e743bd36e6b054aee6a75173e5ce91cae5cd338ee587dcf9e5830bc1e56a9e36e553bd9ce5474a52e5341e17e51cba59e48fe2cbe471a8d0e4666ccbe445f963e4338d99e3abf75de388fc9de3863a40e358a77de30dea3ae2ebbedfe2b17150e276fb65e22b3dbbe1fbb7d8e1dfebe5e193a60ae162adcae1534288e11743c2e0c60fa5e0a373eae061d9c4e020e7e5dfdba66adfce3ceadfacc775df333b1fdece5e61deb83f03de6cff2bde15644ade06ea3cdcd90c30dc96aa90dc7aa730dc364279dbc44abcdb5e87b2db4b9c71db03afa1dae2a4f6da964a16da09c7e8d9b8564fd97a003fd962150cd9257210d8f9500fd8efcb27d8ee3815
  | 6, 18 => 0xf55a6e63f546c737f4c01828f4b5137ff48638c0f44218b6f40e6017f36bbe96f3632939f2bcc7f6f2bb90b0f2546b4bf21144c0f20f0369f1ed2d40f1df56c7f1a75f88f1a6cd18f18474e6f1654d81f12a0dfbf1192857f0e13fa7f0d1e4f9f0c5423bf080410df07bba36f01a0464eff02215efcc573def5445ddeee165eaee4ce430edeb16f8ed79a390ecf45b25ecdaece4ecd3329aecc9e3f9ec9487a2ec8e476cec7b3ddaebcac29ceb723cdaeb3d4a87eb190f32eae33ba0eac0a54bea930adeea8fe4d6ea74e7c2ea03686eea011d12e9900dc7e9294e78e8a28e01e8721b19e85ef72ee85e670ee85454b3e81e3fd1e7e96ac5e7da2f97e7befe43
  | 6, 19 => 0xffe73637ff9e7927ff88909cff809bd5ff615373ff341b37ff256c42fedfdbf4fec18ea2fdb6824efd72268bfd524285fcfec1c4fc980b89fc951e4cfc569eaffc4c69f1fbf695f3fb98fd27fb94a8d9fb81e886fb252061fb1f0928fb01cdb2faf46d54fae932befac606d9fa281e9bf9db53acf99fb8b0f937447df9093864f8f17792f8d807def8a2ab2ef89708f8f876f8e9f8173d76f812d5c1f7f49c42f7ad9751f7880cf6f6fd1859f6b5b323f6326a1af6166caef5ef9a41f5dd6067f5c98262f5c1080ff5a2eb27f58ca352
  | 7, 0 => 0x747230006fc9d1906f8164206ecdb3a06c89a4106967026068d68cb067f5423067cd2b5067b3fe2065e04c60653813606239bf405e1d83b05de176005ca190c0598ea4f0588180e05623e9d054d7f99053daab9052de97a051de1c10502db41048e198804851d63045bb6ee045b01ae044953d004430eef0434f89303eefceb03e5e33603cc0b9403a44c36038a9b9f0378a9f3031fd4a2031125ad0310e3ae02e5416b02cb955f02c2107702c07d650297dd02028571c1026d9fc20263fd8e024d4adc0248c4050237e289022f20ca0227b9070224d15b02037e8701fdfe5701bcf0b80191e0f901722b620135f8eb00e587b80063290e003a78a60037299a
  | 7, 1 => 0x10ae7c2c10a2a7b61089fdd7106cf67410382ee9102276730fff474c0ffb37260f9f78de0f859f890f63c1eb0f3d456f0f3305970f1d0f820f0663670eeeffa90ec245a40eb7a5e40e62281b0e4a42ea0e30bb310e272a790da693750d9bf9500d8ca62f0d89bd030d84d5430d7e3cad0d4b2c940cfa64f70ccc400b0cbe042f0c8cbb280c835cb50c4940b50c2693fa0c1dbad20bdc68c60bcdfd280b6329f90b337d770b3302ae0b2f41d30b07cdad0af2a1ff0acbec790a9a2b620a9854f50a3808730a25f85909b5513c0980090409491a73092013a40910fda808f576a9088ce768085d8943083b7bbc0820b1fe080b01b407e57c6a07ba5817076cd9bc
  | 7, 2 => 0x18f60d5318edc8f618c3339318a7e6f3187075f5186a7936184900c6183ff810181ad03c1789b3db1787f8a117780738176f810d175abc681738daf8172dad1d16e0cdd616992b531678f51d166e481d1666ccf21663e955165a85d5162e40e11624110615e53f0b159f1f52156c22d615496f74152a94451503d79b14e52b0914a7b92914a52f6b148e6121145b70d31456c86d1449e31914358f3d13e6f09113e13a6e13d0dc8513c2e41913a4e2e01373f22f136d45ab136a32521349eea413296e92131977aa13117a5812e92e8112ca5ad012a6cce1122fb77411fe0c7711eecd7211ca6fc911757fac1172c20c1157851e11066fc810ea003c10b3d322
  | 7, 3 => 0x2149aa932135e7f4211e0850210be07320cf5da920cb153b20ab714b206dbbff2038ec62201a18042015c3b61fd4e8f81fafa5b71f9bc7b21f94a0111f8222ea1f6840531f4cee9d1f3d1a4e1f397a6b1f29fd461f26afa41f23dffe1efe0bc01eeeb30d1e67b0c51e5b164a1e314b761e145e061dfc29a81dfb54201dd45e7b1dbd1c4f1db85f5a1da1f48c1d453b431d39bef71d356e891d0dc38c1c283ddd1c16b4141be92f8d1bbf72901b7e33361b5fb7f31b218f931b04db1d1acc83231aae4d2d1a9d6f251a61f3671a52865d1a4dff861a28939e19ef06f619ac813e19a71348199c86e219680f29193f205619220a211920aa4e1911c6d9190add4a
  | 7, 4 => 0x2bd6d1f12bc4a3452bb0a4f12b9901022b619db52b3281502b1eb32b2b14755f2ae8d31c2ae7fcce2ab7cd082ab6dc9b2a8114db29e07cce29c9156c2922a0cb29066087284d4e0a2828e2982822d220281f25ba27c5c12627a6908427a0ef7f2791d41227888f4b2778fff827780acd2755802126cc139d26b8672c269c8d9e2699c1fd2667639c26539a372623335d26116e4f25fc9bbe25e156dd25d3dde0256b42772566ee2925492c28253d2c412530dd27252d766f252b2aef24d27e19245c077d244ab97024321609241a274d23f0c10f23b5361423ab8e90238993d1230989cd22b3fd14229650be2223451721fea32121ba8cbd219a7eaa2166ec46
  | 7, 5 => 0x347ce367346dfa8d346b376c3463816f3453ff0534373204342d7e4e340d501b33c0967d33b5ccbe337332143360c6d33348626033393691331b7b14330b4ed332fa078432ded39932c8ce8c3273470d3221de3131b372bd319b8a7731789cf1314a413d3115cdb830f1a52430c173bb309ae7b530780a7f306e52a9306b6a30304b7899301b239c2fcd80922fabd5d92fa1974b2f942bcf2f9380ef2f3dd8eb2f2476a82f02d4922edf3ab42e93e8dd2e6f6c0a2e2207a12e1936fb2df6655e2df494572da0e3fc2d8da9262d87a40e2d841ca72d7db8df2d59b5a92d1506012cf219f22cd7388d2cd0bd6b2cd0b3be2c8b9f5e2c73f4b02c68a91b2c28d487
  | 7, 6 => 0x3e2fbf323e2959693e229e4b3e0a7d053df8aa513df224433de651353dc3f2593dbe46c03d78517b3d5c94d33d3c77a23d2023213cdacc003cd245dd3c698d833c56dbfb3c0ed2893bfeedc73be25dd13bc539ef3bc112c23b870d6e3b10e4dc3b07b9423aa8c61c3a9be2e13a84ec9a3a6067233a47448e3a1d217439f7aec939e1137839ca8b4939bc61df3906f73139054ae738ef834a38cfba6638bfb30d38aa54e6388d58c637e8854f37d5595737851c5637767af4371d71e436d5d7d836d3a5fb36ccaa4736bda81636979f0f362a74d53611eadf35e82bba356a68773562855734fd004c34f7a43434d76d8934ce116834a8d18934a88859347e9c00
  | 7, 7 => 0x484ee3d74841aef7483150dc480c5f074809d0fc47d5f001479beaad4786c639472b2d464728a7ec4722fb91471883e6469835b94689ca4545f17f7b45cdb3f14569b63345479fe444e497a544e488c544df40fc44d0f1d544a9683344981a2644189b0943f46fa5439e806c437958984373c8be431d53f84304b26c42fc4cd142e680fd42e3b17442a31a4a42714d9441f7b3af41d77d7941c5554e4198f26641715f5d415b827f4158c60241579a3741541f5c411664624108001f40bff72d4089449f40891ca1403c2bdf3ff96db43fb9f92f3f930d233f76927c3f3b8e0a3f2119cf3edba7753ecd8b593ec9ff3d3eb82aec3ea877003e6108393e5c5223
  | 7, 8 => 0x51aaf3dc518b11235154b6065152a9c1515046e85114417450956fbc508aac7c506ea9ad505c01894feced3a4fe3b39f4f93a3cd4f58d11a4f5564ff4f4e1a414f2325044f13cc294f13be704f0e63c54f04a3034ef304a94ed963cb4ec230984eb8befc4e51a75b4e4968914e1285704e08a4704e05b19f4df4d91a4dda0f5c4d57845a4cd8acc04cd0dbe74ccf31274ca832ef4c72686c4c59e9694c28dd314bcc445b4b9a278a4b9774be4b2812be4b043d514afa500e4ab752664aaad4ea4aa76ad44a8d71754a82685a4a7583b04a0301c84a0263b049c60b8f495154e149007ce848f6254e48e9178448dbaa9148d9bb3748b848a94855dcdf484f5e01
  | 7, 9 => 0x5a636f4c5a3928a959eb85e359ae3caf59a7e3ba59808ffd597ebef6597c417759778eae5970e8705952454c593d294a5934cd5158ff6c5858f6bbf858f2934b58dd29ef58af5a7158a8c8a2588bcc825883b82e587d734d58769663586afdf257d3cd1357d27d0c578e2187574c9e225735cc3257232ba1570f2d4d568ebd3b567a15535672fdbb5651f615561247ff55e183b6553f052a5525cd9c5518053854fb740854e0c8a854da9c5954ac8dd754a745455464e8e35451e62a53f5064f53ddd49153dd068253b4e3a35371a5d05319d37f5319750853162f4252ca2a5c525da074524f705c524e043d522a9bf95229ab8c51f95d6251f16b0a51b63576
  | 7, 10 => 0x63c9aaec639b41d76375157863723c7a6333e1b362b8d1c2628dca6a62887c9062495cd3623a86436236ab6b61f6276b61e6531c61b852ed6190dd1661770cad6114d81e60fa7ac2606198286046f30860277088600b98d6600759e55ffef9ed5ff458f05f83a0885f3ecd875ed1ba705ecfe9695ec01ea55eb21f315ea9b2d95ea6eabc5e91bec65e8ea4885e8e53bd5e7872355e74b59d5e4f78d75e4eccd85e4a17645e27cd255e23d6945e08f0c15e0648495dd1cf695d630db45cccc3ef5cc7d1225c8b00d85c7456145c7382965c68013f5c48e8f65c1d46b35bc4282e5b9231ad5b747b4d5b062cfe5af98a7a5ad3fabf5ac2947c5abdf96e5a655c0d
  | 7, 11 => 0x6b9ab43b6b7573746b6bbd6f6b66b0df6b409e726b2e2bc96b249fd56b0507056b04b31c6b04926d6b02b10d6af1957f6af0773c6abe90186ab77dba6a9d97856a6405f66a5768d26a5597fc6a1652ff6a15e93b69cea02f69b3840869a87a64697f6d35697245ea6965591d68d5c61368cdb71368aff11b689c448d6892436868912ccb684d2b10683869d167fc139067f264f667de180f67d463bd679dd9a5679a8746677f7e4b677a4f3c6778d2bb6753dc0866e9616d66a0045666528cbf6629ad3e65ef73ff65d3756265cc27ad65b2c29b6567228b652219ef65189be2651287166508110164e6342d64a7dbef64968de2642e42c264164b1763ebe122
  | 7, 12 => 0x72e4c94672b9686c72b5bd0c728e85a672770c427273ef4a7203962c71ed7ac771e1aada71bfa24371a96798717e595f716499b1714ebaa47140af3e711780f170b7db5270839659708207e9706d46aa704789b270432001703dc9586ff3e55a6fd6fc336faee6616fa68b7c6f8596956f72a9846f65cb5a6f612cdf6f52f8016f469fd36f3bfb836f38a4ab6f37a7356f04ae7b6efc7ce16ea337256e94eacc6e6ddc136e677c176e545d4d6e500f816e4239d06e17dcc16e0f18716d92053c6d8b90256d8692b56d626b616d4bb8536d18c1b86cf187d06cef04186cda42d96cb2a7b86c85067f6c7ec19e6c497fa06c19f7456c136f3e6c03cafa6ba9e56b
  | 7, 13 => 0x7c927b1c7c72c9d07c60a1387bdf92637bc9eff47b8629fc7b7fc3927b7c92507b552a597b538db47b50d8c27b215b757ae1ffed7ab814647aad4fa37a7c595679e755d179c09b1679b3de8b796439fb79605e0478fcbb2778db9dab78cad40378ac081f7866b4147813a14577d0f0c8778014f577636cd876e69b2576a176777691d9b1768e67f0765fa8b57652773a7634ff897600233d75e6b60375e5e41475d161f175c37ae175944a7475792b7075244158751a029574ebea0274eaa35274df3c6474a8981774668f26746247c67454adaa7451cde77444a0d7742bf2db73db64ff73bf068673ae8fb773a08f137399ce787368595872fbca0c72f6be00
  | 7, 14 => 0x849284b9848228e68417fd9a840de2cd83ef7ca683ea54de83dbfba983ca7c1a83c4ed7c83bf9d3083aa383583a815088332556f82c199eb82b7457e82b653b682a652e88299d2e2824e8d2481f22e1e81b94a2d81b07e71815b2265814ab0ac813918e3811f7aaf8118179b80ecb8e380cbc43d80c5613780b6e25c80aff83b809608b380768d94800828518005cda17ffe7a167fccacf07fbe68c67fb8e4c67fab33bc7f8f6f367f8842657f7ed7397f7c14957f3b21837f1f214d7eea4a887ed02e2c7eb5646e7ea826957e9f3bb87e8cc7797e798a957e6e72bd7e2521d37e18736b7dbfefbc7dbb30e67d8c26cf7d2f51407d1a24a57ce874927cadb4a9
  | 7, 15 => 0x8bf746218bd0db288bcfac438bb8986c8bb411958bb2b3928ba57b648b73e7308b6a312b8b3f122e8b0326d88ad7d15b8a9ea4648a94acb58a90b0398a8e67d48a5f6aff8a5796898a489eb78a415fe48a33dd788a17ac9789f8cd1789e3af2c89ae013389adcd03897d8e7d895f0d408958c85f894242b58909ec7c88fd51d188de8d8188d8d03c88d76a3488c8994f88af4029889ab8498876ecbf8831c14587db361187ccdf0187b70a4187a771528701a8e486fb640386ec1d6986bcd8c8869fd634869e7812863a468f8635bfb88632ed968624ee22861c81ca860122ae8600b9e785e14e2b85c1f7a88579c21a856498b3850b341a85066c1684b0cda8
  | 7, 16 => 0x93f0135093ea2b749365b3d2935a65da934b506b93377483932dd5ae9315db5592de06a792b7dc2892a70b41929c4b01929a9ff4928901b592757ffe924f23ce921fa29c920209e891f82506912aa63f9120d6b690f2d95f90ed4f8d90caa6e490c5aae790c5a86190b296d39080a24b907cc6cf9034c2d0903157c7900a9ec68fede93f8fe1daac8f99e6268f8f491b8f8507eb8f7e52208f74d3738f5fa09b8f21ba9d8f0322378eff2ba68ef3a19d8eeae1328ede53c98e8928a98e3adc808e244ec88e175a1e8def69db8deef8c68dd8f0db8dc134838dbaefa28dafcc178da103068d6f78d38d134a918cf89bc58cce459d8ca4b43a8c9aebba8c6137e2
  | 7, 17 => 0x9b6a8c989b39ec789b1fcf319b1487839af4a1b19ab296099aa221529a811efb9a375a5599e04ad199da05f099cc646f99c3b9fb99ae63ad9976651d996c81dd9964d08f991d534698fb2ee398ea188198e266af98d1f4d798cf8ca098c947bf98c83c3798c2822c98aae84f98a6b1ce987916a29834e83e982f311a9823f08298147f20980fd74b97fe904b97e636dd97dd49fa97cd75ab978ff37d9764513a975c9609970f1d8196f9d51196e19eb296ab150b96a29ead96a194f3968cb425967bd0b2965e1c719648bab79616061695f221a495d1ccbe95a9533d958bfea4956ae09695394ab89512f67094f961a694a460b69440d6d89428c5b593f47e16
  | 7, 18 => 0xa330cc03a310fab2a2f1b175a2b95169a2aabcc0a24308cea23c27c6a231108fa1de2220a1d8fe06a1d7fd97a180be63a15eab99a15b4233a13a1999a128405aa11bbac0a115ad8ea0e761c0a0d7b3cca0ca37f9a0b32d7da0aefadea0904ef1a065b1f6a05134b9a04ace5fa0402f51a01813639f96b3919f54da0c9f25a5e39f1d8ee29f0bfd5f9edac2a09ecd97fe9ead465d9e9e4f749e7d46e39e1445689e02983c9dfa2d2a9dd987859dcea9209dbad9f29db5a4999db327f49da308f09d3761509d1898619ce3a27c9cde83579c91585d9c86d3249c853a7d9c76094d9c353fbf9c2fb1f39bf3c9209bde061f9bc3d8ee9bb34a3c9ba533e09b99e52a
  | 7, 19 => 0xabf5b9ddabf4f7d7abb28551aba120fcab9787e6ab60e860ab489365ab3d4b0baad32c17aa48d2e4aa471273a9f2c9ffa9edbf6ea9dc51e2a9d812f1a9a62915a9804178a91d0c8ca90fbd40a8fbc58da8e50ba1a8e4e9b7a8dd013da8b06eaba8aecd3da8ab7ef9a888597da87a6be5a85f0cc9a824872ca7dd3d04a7cfdc99a7cb52bda7c24a2ea7bf2994a79fb07aa7674638a747fd80a6eee386a6ac6ca6a66ce533a6408849a5ff966aa5f9f96fa5c3b84da580cb5aa576533ca4dde542a4ca4386a4b1bb1aa4a373b9a4998c22a48eb27aa473535ea4631037a45d27d2a45b4383a454fea2a4295c5fa420839aa405e777a3f575bea378a942a361a76e
  | 7, 20 => 0xb48f4924b487dd25b473ea08b468b820b4649df5b4273971b41b00b3b3e41e7ab398792ab32b675db2efa9cab2949f3fb26cfd99b262fc74b259ec5fb1f24243b1744821b16a0c10b13ab043b12f2593b1259e13b103afc4b0e9b2bdb0ac9ee0b099bdd8b092456eb08e757eb04792cab02fcb83b02af3f7afebde9aafa3fc2aaf983ce6af96640baf837ba7af67e94eaf66dff5af4e0502af4ca1cbaf43f472af3b066daef21559ae81442eae5d78a4ae38646bae15cddaae0ef580ae0966a0adfac3d4ade67549add76497add31855adae3fd3adad1580ad888eb6ad7c7d85ad45ce84ad178e4dad06780ead049abfacb606dbac8f5f2cac8503f7ac4b413f
  | 7, 21 => 0xbd2be40dbce21638bcd29b33bc4a2129bc44a856bc2c5d1cbc190613bc111f2fbbd4c2ccbbd44f38bbb7ed4ebbae21b5bb905b4fbb8d2bc1bb86b336bb84d9bbbb5e49bdbb5a466dbb3ac011bb257161baba09b4ba0d6ee5b9b9e293b9a95f0bb9a7b53fb99964dcb9377937b930a4f9b92b3997b91977feb8c3e395b8a4aceeb89e680db89d7530b85b6df9b8251659b81aab99b7e895cdb7ddf74cb7cbe967b7a426b8b78170c0b76f9435b71e2dc6b7113beeb6941b4bb644571fb6416465b60565efb5f7f074b5ecf030b5b1710bb5a7c6f9b5a32078b54b9dc4b53d090db537be74b4ed5d82b4e78e7eb4d5f187b4c13048b4b750bbb49f2f75b49693de
  | 7, 22 => 0xc4f21481c4ea44c6c4e814ffc4e6ecd8c459b73fc427d01bc40970abc4045b33c3f3e97ac3a61561c3a1bb6cc3915422c38278dec34dd65ac306b21fc2ff2446c2ee7bd9c2d40030c2d12cbdc2cd7433c29a8187c2906984c28f891fc26ac619c21da943c21a432ec1e45a51c1388d55c1065b16c0ff4c28c0fc5b94c0e185c2c0c9e7e8c0b5aa2cc099b346c086b3e7c0769bd4c06469b4c042f01bc03d6de7c03061c1c02adb0ec0233046c01de63ac01980bfbf5e9958bf5db0b7bf5aa2fabf1af8b4bedb221ebe81dad8be795123be5e0f4ebe3c4eeabe0ba659bdfcabe7bdee9fa3bdd7fb41bdbf4c95bdb0ee5ebd97cacdbd82d5bdbd7669f4bd7640cc
  | 7, 23 => 0xce07da5ccdf96ee8cde4e905cda4d454cd956b7ecd76862bcd53717bcd36d2cfcd217d36cd160209cd1094d1cc98a1f5cc770bf4cc453f00cc190cd6cbcff6c3cbc2e72acb30a2decaed6d4acaeb7833ca89b8bfca648066ca49cb4fc9e06bddc9b2273bc9aae1b2c9a49cd1c99d65fcc983bb1ac958b586c940c14cc9184e59c8fd0eabc8efd432c8e37f5dc8b2218bc8902fccc870fa66c85fca76c83fa64cc8348bd5c7fcd380c7ee26e2c7e92c77c7c23f5cc7bf6a5ec7b4a6eec774d0c8c76e83a5c751a4a6c7362773c6b3e40fc6a7ef28c67ecc50c6419459c61bc56fc5dd844cc5b3bb4cc5b04b6fc5a1fadcc561c8e6c54d4b5cc540f451c5388e4c
  | 7, 24 => 0xd581c471d57ec8cbd56899c0d5418914d53e6549d504b171d4dec9d4d4d8a13ed4a57167d46f5d70d4659d9ed453fd55d445b550d4428cafd40ecd18d4006f60d40058b7d3edb5ead3e865a3d391a44cd38611d2d33d0a80d329db19d3233cd3d31e5de0d2b11a38d29d5a0fd281128dd2684f7ed25af86fd1f3036fd1e6bb65d1e52853d1deed71d1c528aed1adb290d1a2f900d1991136d17c8649d13923ffd106f1c0d0d410eed0c0f984d0a30df9d093f57cd081cd51d056d344d02d9e58d01e7ce4d0060af8cfed3ad6cfb386fecf95fd9dcf6e674acf4594a4cf3551bfcee25172ce96c162ce9566bece7847bace767132ce5bec60ce34e75fce096e7c
  | 7, 25 => 0xdcfe8ebadce8ee2ddcd10eefdcc55b99dcc22447dca82bb5dc84266fdc527a51dc483b19dbf3646cdbe6b8f9dbc48793dbb6610adb9d5b1bdb8e52dedb64aaf2db1e4a59daf2a816daf0ca65dacac351da88bc5eda834fdfda6278bbda57ad9cda1f1208d9dfcc8ad9bea24bd9bc0100d9b8564fd9b6c811d989d108d97d33eed972e0a3d955c0f7d93ee05dd935ecf3d8ee8818d8dad6bed8c45aa9d8bfd3d2d8a1f484d87b058cd84f70b0d81a2197d805145fd7e38c53d7bcf4ebd7a29a74d7982294d7262b41d70510fad6fcd054d6ea3ba9d6e99eddd6add55ed6aba8d0d67c783dd6433e3cd6165768d5fed1c1d5ef918dd5de6693d5d5e635d5989859
  | 7, 26 => 0xe57f5f75e57696d9e575ecece571c1b2e56a9e36e565c156e5643624e563cae1e52f75bee4f49e51e4e688bbe4e56094e4d937e8e4b1a081e4a60a0fe3fcf069e3fb7d2de3db8346e3c4cc07e3c114dde3be8726e3956262e38ca535e3471e29e31e327ce30525dbe2e0885be2c8a21de2b5dfc7e297f00fe28edd40e23dfb74e2396ecde2317988e20ec390e1f343d2e1f2e0dde1db22dae12d4f15e0facf50e0f9a729e0e713fce0e6f87ce09e0888e07a7adde0704510e066609be02e3502df891486df2882d4df196c70df0a03c4def60af0dece5e61deb91a25deb2374ede5c830ade4e6caeddd03673ddbae480ddb8ba2dddb2754cdd2a57c9dd134ff9
  | 7, 27 => 0xef41525eeefe3534eeee9580eeca0b42ee96c37bee907e9aee745c88ee5daca2ee488aecee1a9423ee0fcbaeee0986cdedc1a7f3ed6695a8ed6362bfecf45b25ecd6099eec9715b1ec8e476cec884085ec64e372ec178092ec0aed54eba221e2eb7c6e96eb1ee103eb15c943eaedf78aead1ea91eabbdd2aea83e689ea21edc5ea12be6ee9eae718e9dd950ae95d7b1de952a6e7e94ac208e946a70fe8c87fa2e8c0d921e84c9f65e843db00e831b2cee80c8df8e7f982d8e7e2b9b1e7ddeba9e7d35148e7cae636e7c26592e7b31aaae7a330b2e73d1cf9e6cd71ebe693ff71e68834a2e6858648e64af599e6400815e6252838e616ee12e5cba550e58b77e0
  | 7, 28 => 0xf8b52778f89fb04af881ece2f82b0b75f7d598d5f7cb7ce0f7bb68a7f7b9cfd8f7b72e55f7b2a77ef7a4e098f7969650f78ac973f77050aef74e5a71f72aa682f71cc33ff684d3e0f64ebc17f64b8c43f628b4a8f6060938f5fd457df5d3f5eef5bfb424f5bdf5aef54ce8eff52146acf503252df48fed65f48b9917f45eacc1f3f7be50f3ee6641f3d240a4f3cb74eaf3b92443f36bbe96f34bf07ff33b7e3cf312d266f2fc8deef2eabac5f2b13dd6f294efe1f2596c2bf22e34bbf229b7f1f2199fdef1d3aa99f17afa05f1181f07f1019d62f0fda704f0b82bb8f0b29f6ef0a433faf080410df0406b9aeff80478efd5f21cefb158e5ef79cf29ef440860
  | 7, 29 => 0xffe24f5effd6753cff920441ff884cdcff26f690feff9804fefa415bfef2f06efef03f51fecaa1ecfea43818fe99b856fe8f7e6dfe7b08bafe2ec68dfe1ea45dfe1d404bfe13d806fdceaa2ffdc5e1b2fdbffb3afd9ad4e1fd66e755fcfc2069fcf79992fcdfef88fcdc051afc8e6499fc582c3efc1f96b4fc15a22dfbeabbd1fbc3575efb909a03fb8eac68fb6f1fbbfb53df73fb252061fb13cfb9fadff9fafaafd971fa9124ebfa5fd0b9fa500e6ffa40d9cef9eb7dc2f9eaf6f1f9db53acf9db0c09f9ba74bcf9ae0d82f9473db9f8ef553a
  | 8, 0 => 0x230f996922bf4124218dadf72168dba0214e8c0c20938af6208dd8be2013f7481fcf8acd1ed56a7d1d6150f01d0dc38c1ca951811c2bb17b1b73b20c1b4d3f551aff720d1a84e4be1a64ae881a52865d19164db018472a3e1735a80f16695b0115e9c5e21533ba4b147474a813a53d6b11e47d9c11855ffa1147ecda10e583f810172fd210124d650eb7a5e40dda29b70d5331ea0d0bcd0f0ce130140cd76b2b0c6122900acd14a00a9ff33e0a675eb3099997f408ebb1c0082eedda082ec85a0820b1fe07baa29c079005a1076984ea076883d906fc9d1906a3543f05babcd80588a65a055de4cd038a9b9f0308324302cf878b024d4adc0174dfc40101f1f2
  | 8, 1 => 0x4c68960e4bf58a674bdbdedc4ab951ba4a0b31b249a72e4848d0511048cafa6748c0f85d47e02910478cc9ec45bb74dd453fd8c74480927d43a45cc6437ec68e42c00e46428efe9d411819463fc10d1b3e60a6713d3c77a23cbb73d13c7912313c71d06c3bc112c23a83587a3a74ed0638948af4375eeb7f37341bcb3727e7be366fe84f365f007835877dcc35018723334360813247f56c323885a73235086e320dc10c31dd4704318c9d6730e02416305fae1b2ff5e1442fb05cb02f9c5e5c2f8e8f4d2f002eca2dcc36392cf219f22cacef0c2c3b72f42c0a27d92b0e83a82ab7cd08295a325f28f93be027a0ef7f269fb67f253563fe2459756a238cba0c
  | 8, 2 => 0x6f19e5346ea337256d1c516d6cb5f6c46cb26bb96ca0d72b6c84b6206bbda42a6b6b37b66952dbf6690dd35a6802048267fe6b8d67db7a366764cc5166e91b7c66de800066a48b2d663a3ff7646e28316432ac736346a56262f1635a623b324261b53a8e615360ba6148c04460fd3b1f60dd09a26069e45f6034a2615f3622025eeadc2a5ea9b2d95e4f28b75dd0b3515d939d255d1aa7b05ce9d39f5c9b13dc5c7785ed5c1ffd945c099a345bbf867e5b9905c75aed17a95a3daf80595888665903bea35892feb0575d5f3b559bd6785533e30554fffadf549d42cf52f0ccb051f16b0a50cabd51505e21d74e9130f54e2bbaba4d9e35834ce1deb94cb10b1a
  | 8, 3 => 0x8d99866e8d4481ca8cb46a808c737fd38be0b38a8bc86cbb8bb8986c8b8403d48afc93f58ae71d6e8a33dd78893a99918879300c88485bfb87fa127587db361187766dfb86a2fee986676df9863a468f860e11c384d8724e82d603f3827b0df2825e11d281a61263816367b680dc6fe9804c5aa37ecdb9587ec85d407e798a957e4f550c7d43eb207ce874927c2945ad7bec75477bae35bc7afb30307ae686c479ebdca87964e4db78fcbddf77c71e6a77aabff177974a1f76a176777644adbc75d970d37569ba0e754a03a075033a5c74fed94174c30bd372ace9057259957e724c04e87216c93c7203962c71d28de971774990706a7b096fcd5ef96f3bfb83
  | 8, 4 => 0xb1c31e02b1a04c49b119547cb0f4c0c9b070bd62af7dae82adbc9a2ead91e280ad6bfae3ad049abfacf8079cac898aceabb70c28a9d812f1a8a2737ca87a6be5a85f0cc9a840b80da70cbe18a6ce54d5a6a53011a6450f20a5cf2b97a525d304a2ade2fba1e5e695a1a33618a0c242fba0bce93ea05d83d29fd4a8919ef686a89dc5bf5b9d914bd69ce6e84e9c96a1ba9c94bc229c0fa9ed9b9bd1129b7bace89ab0d7649a14dea99840216398147f2097e33e7c974577479715f80b96be7f7a965df89c9559afdf94d4f65d949e503e933170ce92c354ad922695eb91f21f2191c4aa4691a6a90d8f9e6cfd8f8507eb8f4d25cb8e7a213f8e68d3328dc528b1
  | 8, 5 => 0xd8c45aa9d7e8132ad7a9a9e7d7855a6cd7808523d7570834d5c7ff2dd584caa1d41957c3d2ce0addd2af468dd247a5cbd22cdd31d19d980dd171f5cad0a2edf1d0998ab2d01bf624cfd1dbbacf51a8c9cd90563ccc20cb57caf033bbca61fb61ca1d13afc98f21d2c9420fd4c8efd432c752dc9ec6eaddb1c5d0f67dc5b04b6fc52446c0c4f21481c4099fa5c39ea9bfc2cd7433c2a1d1f0c29b8d0fc1d2ca17c14bd24ac03061c1beb87532be74db80bd8fbf92bd50a77dbcead9b8bc8a2178bc47c54ebbd44f38b931e5ebb923b10db8d56787b812f2dcb7dd4a99b72b7cfbb700d2a3b5462c80b53c767bb511577eb4d56c28b41e11fcb26cfd99b249320f
  | 8, 6 => 0xffc2b8deff51aabafea2cd51fe99ab4bfcfc2069fb6d237dfb4a6e9cfb0b694ffa6a76e4f82e31b0f81de6cef7da1facf7b72e55f6e84759f4a3e523f37d2702f376e221f33846a4f2b5c4adf2b164faf27c3805f1f54038f1383044eeae9e4eee2bfc8fedfa156bedd6a083edc62ecaed32607aec619020ebb69fa1eb0ad2a5ea6107fdea36af04ea102889e98930bce8ee47eee7aa4091e6b45b88e6557e46e4e58491e3743585e27ba15be1f4a98ee19e2eb7e1864986df7a0c49df3e3115df0a03c4ddf97ec1dcfed4a5dcf157d8dc77dcd8dad5f514da0e4098da0210d3d96a8236d955c0f7d9321f3b
  | 9, 0 => 0xfc19eb1bf7629b8ceef68c10e76204e2e6675ac6e5e062f9e1e5382cdb956352d5895178c6b92d9ec17b78fdb686afd0b0754439a17d05419c2bdace91b0e21c8649cb3d8591cbce82654400812fa48b7ed2402f7a30672770706f8b64559dca6106611b56dc861b12c08d3e
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000ffff0000fff0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa3333333333333333ffff555500555555ff000000ff000000f0f0f0f000000000cccccccccccccccc
  | 0, 1 => 0xff00ff00ff00ff00cccccccc333333330000ffff0000ffffffff0000ff000000ff00ffff00000000ffff0000ffff000000dddddd00ddddddffffffff00000000
  | 0, 2 => 0xff00ff33ff00ff33cccc3333cccc3333ff00000000ffffff33330000333300001111111111111111ff222222ff22222200000000ffffffffffff00000000ffff
  | 0, 3 => 0xeeeeeeeeeeeeeeee00ffffff00ffffffcccceeeecceeeeee0000ffff00ffffff00ffff0000ffff00ccccffffccccffffffbbaaaaffaaaaaaff330000ff000000
  | 0, 4 => 0xff00cc00ff00cc00eeee1111eeee1111ff00ff00ff00000000ff00ff00ff00ffff000033ff000033f0f0f0f0f0fff0ffff00ff0000ff00fff0f0fefef0f0fefe
  | 0, 5 => 0xffaaaaaaffaaaaaaf0fcf0fcf0fcf0fcff0000ffff000000cc33cc33cc33cc335555555555555555f0f0f0f0f0f0ffffffff111111111111f0f0f0f0f3f3f3f3
  | 0, 6 => 0xee11ee11ee11ee11aaaaeeeeaaaaeeeeccccccffccccccffff00ff00ff00ffffffeeeeeeffeeeeeeccccffffcccccccceeeeeeee11111111ff003333ff003333
  | 0, 7 => 0xffff0000333300003333f0f0f0f0ffffffffffee0000ffee00000000aaaa2222aaaacccceeeecccceeeeffff0000ffff00ff00ccffff00ffffff
  | 0, 8 => 0xcccc0000cccc0000eeeeee00eeeeee00ff00aa00ff00aa002222222222222222f0f0f0f0fefefefecc000000cc00000000ff000000ff0000ffff000000000000
  | 0, 9 => 0xffccffccffccffccffeeffeeffeeffeeee00ee00ee00ee00ffffffffffaaaaaaffaaaaaa00000000ffffffffffff0000eeeeeeeeeeeeaaaaff00ff55ff00ff55
  | 0, 10 => 0xffff0000ffcc0000ff00ff00cc00cc00ff00ffffff000000ffff0000cccc0000ff00ff00ff00cc00ffffccccff00cc00cc00cc00cc00cc00ffffcccccccccccc
  | 0, 11 => 0xcc880000cc88000000ff00ff00ff0000ffccccccffccccccffffffffff00ff00ff00ff0000000000eeaaeeaaeeaaeeaaffaa0000ffaa0000ff00ffffff00ffff
  | 0, 12 => 0xffff0000ffaa0000ffffaaaaffaaaaaa0000ffff00000000ffccffffffccffff0000aaaa00aaaaaa3333000000000000cccccc00cccccc00ffeeccccffeecccc
  | 0, 13 => 0x333300000000ffffaaaaffffaaaaffffcc00cc00cc00ffffccccff000000ffaa8888ffaa8888ffffffffffccccccffaaeeaaffaaeeaaeeee0000eeee0000
  | 0, 14 => 0xeeeeeeeeeeaaeeaaffffeeeeeeeeeeeeff00ffffff00ff00ffffccccffffcccc8888cccc8888cccc0000ffcc0000ffcc00ff00ff00ffffffddccddccddccddcc
  | 0, 15 => 0x1111000011111111555511115555f0f0f0f0fff0fff00000eeee0000eeeeeeeeaaaaeeeeaaaa00ffccff00ffccffeeeeeeeeaaaaaaaaffffaaaaeeeeaaaa
  | 1, 0 => 0xffff00ccffff00cc00ff00cc00ff00cc00005555000055550000000000ff00ffff00ffeeff00ffeeffffaaaaaaaaaaaa00ffcccc00ffccccffff00ffffff00ff
  | 1, 1 => 0xffffffffccccccccaaeeaaeeaaeeaaee00ff55ff00ff55ffeeaaeeeeeeaaeeeecccccccc000000000000000033333333ccddddddccddddddff00ffccff00ffcc
  | 1, 2 => 0xffffcc00ffffcc00ffffaaaaffeeaaaaffffffff0000ffffff00cc00ff000000ffffff00ffffff00f0f0f0f0fffff0f0ffffff00ff00ff00ff00ee00ff00ee00
  | 1, 3 => 0xccffff00ccffffffff0000ffffff00f0f0fcfcf0f0fcfcffffffffff00000000ff00aa00ff00aaaaaaaaaaeeeeeeeeffffffffffffccccaaffaaaaaaaaaaaa
  | 1, 4 => 0xcccc0000cccc000055551111555500cc00cc00cc00ccf0f0f0f0f0f0f0ff1155115511551155ff00ffffff00ffcccccccccccccc0000ffffffffffccffcc
  | 1, 5 => 0xffffccccffccccccffffffff00cc00ccffeeff00ffeeff003333330033333300ffffcccc0000000000ffaaaa00ffaaaacc00cc00ff00cc00ff11ff11ff00ff00
  | 1, 6 => 0xff000000ff0000ffffff00ff00ffff00ff00ff00ff33ffff0000ffee00000011001100110011f0f0f0f0fffffcfc00ff000000ff00ff3333333333330000
  | 1, 7 => 0xffff3333fffff0f0f0f0f0fff0f0ffff0000eeee000000ff00ee00ff00eeff00aaaaff00aaaaffffff000000000000ff33ff00ff33ffffff0055ffff0055
  | 1, 8 => 0x55ffff0055ffff0f0f0f0f030303030000ffff0055ffff0000ccccffffffffcccc0000cc0000000f0f0f0f000f000ff0fcf0f0f0fcf0f00055555500555555
  | 1, 9 => 0xffffeeeeffffeeee000000ff00ff00ff00aaaaaa00aaaaaaff00000000000000ff00ff11ff00ff11ffffeeaaeeaaeeaaffffffccffffffcc0000ffee0000ffee
  | 1, 10 => 0xffaa0000ffaaff000000ff00cc00eeaaaaaaeeaaaaaa0011ffff0011ffffffeeaaaaffeeaaaaf0f0f0f0fcfcfcfcffaaffaaffaaffaaffff0011ffff0011
  | 1, 11 => 0xf030f030f030f03aaaaaaaaffaaaaaa0055115500551155ffffffff0000cccc0000ffff0000ff005555555511111111cccccccccc00cc00ffff0000ffff0055
  | 1, 12 => 0xffffeeeeffaaeeaacccccccc0000ccccf0f0f0f0f3f3ffffddddccccddddccccffffffffcc000000ff00ccccff00cccccc88cc88cc88cc88ffffffff0000ff00
  | 1, 13 => 0xf0f0f0f0f3fff3ffcc00ffffcc00ffff00ff000000000000ccddccddccddccddeeeeeeaaeeeeeeaaf0f0f0f0f1f1f1f1ffffeeeeaaaaaaaaffffffffcc00cc00
  | 1, 14 => 0xffffff00ff000000ffccccccccccccccffff00ffffff0000ffffeeeeffeeeeeeffffffffffcc0000ccccffccccccffccffffffffeeeeeeeeeeeeeeee00000000
  | 1, 15 => 0xaaaaffffaaaafffff0f0fcfc00000000ccffccccccffcccc0000ffff0000ccccffffffff0000eeee0000111111111111ffffffffcccc0000cc00cccccc00cccc
  | 2, 0 => 0x5511551155115511ffffffffffffff00f0fcf0fc000000000000555500555555ff333333ff000000ff000000ff00ffffff111111ff111111ffcc0000ffcc0000
  | 2, 1 => 0xddddddddccccccccffff0000ffff0033eeeeeeeeaaaaeeeef0f0f0f0f0ffffffcccc8888cccc8888eeeeaaaaeeaaaaaaf0f0f0f0f0f3f0f3000000ff000000ff
  | 2, 2 => 0xccccccccccffccff00000000ff33ff33f0f0f0f0fffffff0ff33ff00ff00ff00ff00ff00ff00ff55ffccffcccccccccc0f0f03030f0f0303ff00ff00ff00aa00
  | 2, 3 => 0xcc00cc00ff00ff1155555511555555ff005555ff005555ccccddddccccdddd0000333333333333ffffff00ffccff00ffffaaaaeeaaaaaaffffffff00ff0000
  | 2, 4 => 0xffaaaaaaaaaaaaaaccffccffccffccff0000ffff0000ffccffff1111ffff0000000033330000ffffccccccccffccffccffff0000ffff3333ff00ff33ff00ffff
  | 2, 5 => 0xff330000ff33aaeeaaaaaaeeaaaaccccffff000000000000000011111111ff33ff33ff00ff00bbbbaaaaaaaaaaaa000000ff00000000ffffffffff00ffff
  | 2, 6 => 0xffffffccff00ff000f0f0f0f00000f0ff0f0f0f0f3f3f0f0eeeeffffeeeeffff0000000000ffffff0033003300330033ffffffff00ff00ff00ff00ff00000000
  | 2, 7 => 0xccccccccccccffff00cc000000cc0000ffffffcc00000000ccccffff0000fffff0f0f0f0fff0f0f000000000ffff33330055005500550055ffff0000ffffcccc
  | 2, 8 => 0x11111100111111000000330000003355551111555511113322332233223322ffee0000ff000000ffaacc88ffaacc88f0f0f0f0f0f0f3f30011555500115555
  | 2, 9 => 0xff00cc00ff000000ffffff00ff0000f0f0f0f0fffcfffcffffffccccccccccffffcc0000000000f0f0f0f0f0f0f5f500cc00ccffffffff3333333333003300
  | 2, 10 => 0xff00ff00ff00cc00ff00ff00ff00aaff00ffff0000ffff000033ff000033ff0000ffff0033ffff3333222233332222f0f0f0f0f0f5f0f5ffff0000cc000000
  | 2, 11 => 0x5555ffffff00cccccc000000ffff0000ffaaffffffff00cc0000ffffffccffccffccffaaaa00ffaaaa00000000ff0000ffff00ff003300ff0033
  | 2, 12 => 0xffffffffffaa00003300330033003300ffffffff0055005500000000ff00ff00ffffffffee00ee00aaffaaffaaffaaffffffffffaaaaaaaaffffff00ffff0000
  | 2, 13 => 0xffffffffffffaaaaffffffffffffeeeeccffccff000000003333333300000000aaff0000aaff0000aa00ff00aa00ff0000000000ffff0000ffffffffffaaffaa
  | 2, 14 => 0xcc00ff00cc00ff00ffffaaaaff00aa00000000003333000000000000ccccccccffffffffffeeffee00000000ffffccccffffccccffff0000ffffffaaffffffaa
  | 2, 15 => 0xffffffff333300000000000000003333ffeeffeeeeeeeeee00000000ff000000ff00ff00ff33ff3300550000005500001111111100000000ffffaaaacccc8888
  | 3, 0 => 0xffffffffffffcc00aaaaaaffaaaaaaff1111000011110000ffffffccffffcccc00ee00ee00ee00ee00ffffff00000000aaaaaaaabbbbbbbbffffffffeeaaeeaa
  | 3, 1 => 0xffffffff00003333ff33ff00ff33ff00ffffffffaaaaffffaaaabbbbaaaabbbbffffffff000000ffffeeffeeff00ff0000000000eeeeeeeeffffffffccccffff
  | 3, 2 => 0xccffccffccccccccffaaffaaffaa0000aaaaffaaaaaaffaa0000000000ff00000000005500000055ffffffffff00aa00aaaaaaaaaaffaaffbbaabbaabbaabbaa
  | 3, 3 => 0xffffff000000000033ff33ffffaaffaaffaaaaaaffccffcc00000000ffaaffffffaaffffffffffffeeee0000ffffee00ffffee00aaffaaaaaaffaaaa
  | 3, 4 => 0xffaaffaaeeaaeeaaffaaffaacc88cc88ffff000000ff0000ccff0000ccff0000ffffeeaaffffeeaaffeeffaaffeeffaaffffffffffffffccffffffeeffffffee
  | 3, 5 => 0xbbbbaaaabbbbaaaa0000ff000000000000ff00ff00cc00ccffffffffffccff00ff00ff00ffffff00ffccff00ffccff00ccccccccffffccccff00ff00ffccffcc
  | 3, 6 => 0x3333ffffffffffccffffff00ffffffffeeeeaaaa00000000000000ffffccffccff00ff00ffffeeeeffff00000000000000550055ff00ff000000ff00
  | 3, 7 => 0xffffffff00005555ffff3333ffff000000000000ffccffccffffffff33003300ffffffffff00cc00aaaaaaaaaaaaffffffffffffffffffaaffffff00ffffcc00
  | 3, 8 => 0x3300000033000011001100110011000000000000330033ffff00ff00000000ffff3300ffff3300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x30000a1b08a84004060001541e060b01422a0801018341350406430060228202e060b015414120301022a0a0a81800055040280c0404a82004060a04d414120300022a10078180a045078181c0506a8301606000154100a0300012a08038180a045
  | 5, 0, 1 => 0x40a404060028281e280701541027030580aa08078184c005010183e1a08a82006020300142025030000aa0a030380a245040182c0512282046060001541421110000aa020307c28115050840c05022820042000015410060f8683ca08078183a1c5
  | 5, 0, 2 => 0x503c0c3100282060060d0154102f0381800a08030b00a0d5040305c0002a8401e060f8014102d030000aa0803818002b5040280c2c15a8200e060f801410020307c34a080603c0c1d50803c540002a82804060701541821030000aa08010182c055
  | 5, 0, 3 => 0x10818000506a82030060001541012030001aa3910818000550403c0c1615a8200c05020e14100a030dc00a08010183436504008401f00282004060f8d540e060001422a0a030b00a115050840c1f002840680600015410330101834a08010183e325
  | 5, 0, 4 => 0x200406000ed420060001448a080381800055040600c0502282024060203541006000ac36a08010183e3a5
  | 6, 0, 0 => 0x251001e06248018100a2401800056040280c1f001058100a0307c8e416040080c4600015810450307c000d6040281e2a000ad814060211048116040080c00220358140f2187c00116050bc0c0021045810020300056416200d00c00028fd81030030000a3e6010f40005068458103c178080c006
  | 6, 0, 1 => 0x307c002406845810572b01800056041540c00028358100a140000a246050b80005120458105429818000560503c420600015810520101800056040080c00028718100a078880a046040bc0c00288358100a0300056416041000c1f0007981050278080c056051380c4d000458980a258080c006
  | 6, 0, 2 => 0x40285e0f1e80180406000147c116041801e062f81580c00158901a1160501800052f0458104001018b4006051740c51028458b80a2d88800056040183e1a12035814062d00048116041641e060004d8100623814483e604028b0060004d8100a010f43e006050bc043d000458100c030000a1e6
  | 6, 0, 3 => 0x403c0c1f0d0358140f03168001160403c0c1f3406981067078180a04604150040600015810660501800516040080c1a028f981002030ac08146040080c000299581e060f91c1a116040281e28000158140f170000a116041900406000158100c0781800636040080c00029898140f0307cc2116
  | 6, 0, 4 => 0x2e02c0c00028358100a07818e0136040080c00029bd8106e01018d0006041b4040600015810060f8003c0d60603c0c05020458100f1e814080d6040289006028118100a0307c08416040183e68000798106c0101800056040bcd602030018d4400101800056041a41e06000358100203010880d6
  | 6, 0, 5 => 0x41e01e06000358100203068002b6040080c5a000358100c07818ee006041d8a002030018107501018000563a03c7a4702845810020307c340060403c0c1f3983581006000ac3c0d604028b006001118100c178080c006041600c00029c98100a030ac08416051607a000284589440030000a716
  | 6, 0, 6 => 0x403c0c68001fd8100f03000fc0d60503c0c1f0a045810020301408656078183e0406845810331e0080c0060503cfa1f000458100f0307c347c6040281e28028118100a078f4f6006040280c00098918100a0311c262460401800053d035810020301408626040280c7900105894400301408246
  | 6, 0, 7 => 0x41981e060003581488030000a11604030b0060001581087030000a866041641e06002158145b0307c008460781856040684581083030000a0d604208b0060003581060078188e056040bcb2060010981074030000a81640018000520845814020300026116041500406028118103c030000a246
  | 6, 0, 8 => 0x50080c002204591e780503c0c8b60424404060f80181090030000a0d60417404060d0158142503014081164790004060f8018100600238480d604028b0060211181406000151a116041b8b206000918105803230000d60503c508b02a298103c0781800056040281e064480181006000150c0d6
  | 6, 0, 9 => 0x4028b0062d001810962b83c0c006050080c8b02a2992a0f0307c00656042500c0002835810580307c000d6041600c1f238358100a3a8180a046051140c1f0004581050010183e0060424c04060004d8100a03010262460403c5400028358140f4907c001160403c0c00470358100a0108800056
  | 6, 0, 10 => 0x403d3a0015835938400300084056040280c1f0026d8107607818000d6041a44e0600035814020300134116040180005208358105803000560d64c9000406000158100a0300130246050bc0c00288458944013818000560421c0c0002905810270311c0a3e64b8080c00028458105907818b4006
  | 6, 0, 11 => 0x40281ea400015810021e8000a0d60402804060028d8100a5101800056040280c0002a058b80a2d81800136040300c00028918100f0307d420d650030b606000158944027818a2056040f01e06028118100c03134000560401800051227d8108203000480d6040287a000287993c02030000a116
  | 6, 0, 12 => 0x403c0c8c0003581e060d0154e116041005e060007989840178080c006040281e060029981059030000aa56051a41e0600045814020301088116041b8b20f030118140f0307c34116040285e06001058102f22818000d60403c0c0002a7d91e402e8080c056498087a00028458143d0281048116
  | 6, 0, 13 => 0x5018002b0f045810060d0000a1e6040180a042083581058030ac080d6040280c0002aa98100a178087a006478280c8b02905810740101800136040183e471203581406002a40a11604140ba02030158100a5401800136040e41e060f801814060f8003c116041600c1f02035894402981800056
  | 6, 0, 14 => 0x40080c47028f995c0a030000a41604028682a000158100a030000a5e64e2ac040600015810ad010183e006040281e060fab181087030005624600020141203001404060f8001a116041981445030018100a1381800136042ac0406028118100a010a000056010183e68000458103907818002b6
  | 6, 0, 15 => 0x41504a06000158800600014483f60415c1e060f8018100a0313400b36040300c05020918140f590000a11601018002b068458100f0307c8e0d6040180005588358f00a07818001161783c0c00068458100a078183eb06040080c1f0d035810af078188e056050080c5a0004581002030000a3e6
  | 6, 1, 0 => 0x401800055b0358100c078180a046040280c7b001058102f030003c0d6041d01e060b01593840078183e0060503c0c003f0458105707818002b61c96c0c0002a118000a1081800055040296a06000158108207818080d60424c0c000286d8103c27818a2056042d01e060f80181058031e4000d6
  | 6, 1, 1 => 0x479000c0002879810060f810480d6040bcb206001458b606000141a846041d01e3d238158109303000561e6251001e060004d8102f0101834006040301e2200015814271e8000a116050180005430458cc0a078180011604028b03d000158100f0307c34b763a0087a000284581e7d000141a116
  | 6, 1, 2 => 0x4e2e804060001581091030000a1e6040080c05020f9804060001428116040185604120358100a03014085e60402976060001580008050480c045042e80406028118100a0300056b961a018000506845810592b018000560513c7a51028459700f030000a11605018008e120458100a0307c28246
  | 6, 1, 3 => 0x40080c0002afd8140f150000a116040281ebe0001591e0a078181c056041400c0002879810bd01018000560402804060004d8100a010188e1360503c0c0047045932540781916056570280c001589181e063d8001a116010180005208458100a0307c00bc62510004060281181490030000a116
  | 6, 1, 4 => 0x5018000520845814580300056116041a4b20f030018140f0001584116228180005068458100c13818000560402982000290581e92000141a11604028b0060f869810063c800480d62e16c0c1f000358103c0101800056040280406448018b20f0307c00116040280c0021301814580307c00116
  | 6, 1, 5 => 0x403c0c1f003218100a1a018002b60403c0c1f0031d8100c27818a20562e030b606028118140f000158c116479005e02030018106e3383c0c0060403c0c0002b158e80f0311c56116041600c1a02a9d81e06000141ac460402868060f8018800f03014083f6051a44e0600045810af0781986056
  | 6, 1, 6 => 0x40080c0002b398100a07a483e006010180a040a0458100a0300082cd64e3300c00028359385b030000a0d6041d00c00158798100a658183e0064e1000c0028815810ca0503c0c006040f01e060004d810c901018002b6042445e02030018100600015360d60503c0c1f508458100a078182c056
  | 6, 1, 7 => 0x409c0c00158358108205018001e607b480005068458100a0b8183e006043448a060003580008078182c0550402804060204d8106606018005160409c0c1f00035810d0078183e0060403c0c1f190358105501018000566783c0c68000458102f2c018000d6050bc8a060004581050178080c006
  | 6, 1, 8 => 0x42080406000358100a0307c342460403c04060f8698140f1e80026116030000a1e0684581040010183e476000281e060701551e580322c0a0d6050180a04208458100a0b818002b6050183e47120458100a2a81800056041600c1f002dd8100f0307c00d460434c780f03001932401281800056
  | 6, 1, 9 => 0x40280c000286d8b206001440a1160403c0c1f6c835810d807818000560424c043d000158100a1e814082460503c0c1f2384589440030000a5e601018340002845810740311c0a8660401834051229d8100f0307c00d76053580c00028458104001019aa006041600c0015add8104f03144560d6
  | 6, 1, 10 => 0x403c0c1f7083581058031ec000d60403c0c0015b6d8142f030003c116041981e060007181006000799a0d67003c0c00029958100a00015be246251001e062d0018140f03001bc116040281e06003759b80f03000560d60403c0c1f0036d8140f03001b4116050087a05020458100a078183e1a6
  | 6, 1, 11 => 0x50183e04120458100a078183ee46040080c1f00035810020307c8e0d6178080c00068458100c0781800136000200c000286d410af0101800056040280c001587981006001440ac767190004060001581421030000a846041e01406000918102f03000480d60403c401f00035810e2030000a0d6
  | 6, 1, 12 => 0x401800055c8358100a07ac800056040080c0015835810740311c0a416041e0140f030018102f07818000d60410004060f8118100203354000d6040bc1e06340018104e1e0189a006040280c003f0918100a07b9400056041641e060f97d810692c89c0c006041640c0002905926020307c00116
  | 6, 1, 13 => 0x4208145803001810e70503c0c0064783c0ce60283595c0600014480d6041b97a0f030018100f030686c0d64e1005e0f0300188002030000a3f604198140600091810750307c000d60403004060281181e06000d81a116478191605120359260203000561160501856041204593840010183e006
  | 6, 1, 14 => 0x40080c1f001f18100a07ba8000565703c0c0002835810e907818000d62c018000506845932ab078188e056040301e06001118100a138f400056040280c0002a19810660503c0c006041d1040f0311d91e570781916056041d0043d000158100f3e8000a0d6741000406000158106e1e03c0c006
  | 6, 1, 15 => 0x40300c00288ad814060001536116041640c1f000918100a010183e146040d00c000283581058010183e0060403c0ceb00035810020307c080d6040289e3d288158100a150000a246040280c2b02079810b8078180005604018f6001203581e9d000141a116040280c0028b018100a2c01918006
  | 6, 2, 0 => 0x4028b0060f91d810740311c56246078f43e000684585e590781800116040281e060fbb18100a1281800136040281e2a000158e8020307c00116041d81406000918100f031ec000d6041600406000ad81002030ac080d6251004a0602811810780503c0c046040bc1e06020358100f030580a3e6
  | 6, 2, 1 => 0x40281eef000158100a2c018002b6040281e0002b098100f490000a0d6041641e066a8018e80203000561161c818000512045814d122818001160503c7a5a000458100203001dc0560002004060f851410960503c0c0060509c0c1f0004581006000143ced6041641e060f91d8100a2c0183e006
  | 6, 2, 2 => 0x1c83c0c00028458102f0781800c762c0180a040684581017030000a0d6041000c00028798100c0781808446040280c0502219810660503c0c046040bcb206000799e6400781800056040080c7900035810760503c0c4760403c0c1f79035814270300056116040284e06003759e20f033c0000d6
  | 6, 2, 3 => 0x7c9000406000158103307818000d6040cc1e063400181064033e00a0d60403c0c0015871810f70101800056041981845030018b8660516c0c006042e01e0602811810f6078180a0d6438180005120458144f03144561160433c0c6800091810f5030000a416043d0140f030018100f0307c001c6
  | 6, 2, 4 => 0x4028b0060f8118100f690000a0d605018001e668458100a078a80a0462b83c0c00028458100c07818b4006041600c001b0358100f0307c740d64383c0c00028458100f7f0000a0d6040280cfd02a9592a0f030000afc60403c0c00600359f60f0307c000d60503c0c1f6c8458100a0781800fa6
  | 6, 2, 5 => 0x402a0202030018100a078f4001360401800050f035810508003c0c056041d8140f03011810d103134000d6040280c05021058100a2c0185604604018d000028798104503014080d6050bc0c00120458100f03001fe7c604018002466835810663383c0c0060503c0c1f7084581059078183e046
  | 6, 2, 6 => 0x50bc1e06000458100a010183e1a60403c0c00668358140203354001160402a0a000289192a58030000a6560405c0c05020358104003014081e60424d040203001810820501808246040281e06004118cc0c07818001164981800050f045814020307c8e1160402a0606000158100a8101800056
  | 6, 2, 7 => 0x4400b006000158100c030000aa56040080c1f004218100a010f40a04604028b0063c8018100a030020e246040080c1a02a9d80c05020901a116051f40005120458140203001bc1160501800055c845810584e8000a0d6041e0a8020300193840030000a1e6040080c1a00015a0c0c2d81800056
  | 6, 2, 8 => 0x40940c1f340018104f033e00a0d6041e01402030018102f01018000d604018003612035810542e83c0c0561e03c0c1f000458100f0307e160d6040180051028718102f01018d0006040280c00159c58100c0781a14006040281f090001580008010183e1a50403c0c1a029f1810020300057086
  | 6, 2, 9 => 0x50d00c00028458140f033ac001160403c0c7700035814020307c081160402a0606028118110e07818000560410004063d80181058030000a1e6040180a040f0358100f03434000d6041005e02030118100a07c30000567890004060f801814063d80048116040940c1f000359262f0101800116
  | 6, 2, 10 => 0x3a01800050f0458140f031ec001160781800056384591e020322c0a0d6050080c2b0204599202030000a116040080c1a028118142f07818081160524800051204591e4001018000560403c0c001b0358102503000560d6040280406001f981074138188e2b6040281e068784d93840178080c006
  | 6, 2, 11 => 0x42e0040600015810500101800056041400406238158100a8903c0c136040288a060030189440078a800056040281e220f801810820509c0c00604274000512035932ab01018000560403c00058883581066050080c006041d104020300192a060001448656200940c00028fd81110030000a0d6
  | 6, 2, 12 => 0x402a2806028118102f2c81800246041006602030018102f2c0080c00604030ac06000158102f01018080d6041641e060fb8581417030000a1160402a2606000158140f030380a8a6042200c001583589440030000a41604208144f0314584e06000141a1160503cfa05020458100a07888002b6
  | 6, 2, 13 => 0x40080c1f230018e82f0101800116050cc1e06000458109301018560460516c440002a11814d200014481161796404060004589440078183ea16041000406003018b006000156e11604028042a000158140f8a8000a1160419c1e060f80189e06288141a1160516c0c050221181002031ec000d6
  | 6, 2, 14 => 0x41d00406238ad81039030000a246040281e3d2d001a300a030000aed60403c0c4900035894100781800056040281e060fc5d81076050080c0060781800056b8458140f03001801160603c0c1f000458100f1e87c000d60501800051245991e40010180a046040285e58030018100a240183e006
  | 6, 2, 15 => 0x252ac0406000158105803014080d647828b00645815814d10313400116051140c050204581050010180a046040280c000f301810f6010180a0d60503d240502045811190503c0c0060781800056d8458100a13818002b6040bc04060031d8100a4801800136042440406028118107401018002b6
  | 6, 3, 0 => 0x40280c0009905a0c401281800056040080c00600358100a078a03e0060433c04063400181057030000a2460402a3a06000158100a078183f1c6040cc040600035894400307c00246040cc04063400181002030000b1b60446804060001592a0f0301408656040e41e060001581406000143c116
  | 6, 3, 1 => 0x501a44510284593840030000a2460448404060001589440078183e4760402a40060001581006000143d086040080c1f02851810ad0101800056040280c050247d81054010183e006040280c050226d8100a01018011e601018000506845810e93a03c0c476040080c1f0019580406340000a116
  | 6, 3, 2 => 0x403c0c0002c95811240781800136041d004061581181002030000b236042d01e06000158100a29818002b6041641e063d8018100a2c018f6006041981806000918102f2c83c0c046040281e060f8d58100f0311c563e60415c1e06000158105401018002b6041505e0f030018100a078a0002b6
  | 6, 3, 3 => 0x40080c0002ca58100a03000884169402c0c00028358143d0001482116050940c1f0004581e060004c1a11604198180f030018106703000a20560449c1e06000358b8ba0101800056040284e061581181002030019a0d60503c0c1f858458100600014e20d6040280d2615a958100a2e818842b6
  | 6, 3, 4 => 0x5008fa00028458b8392d81800056041d02e0623815810390788800056040bc0406004218140f030006c1160601800510284581112078183e0d6252e804060001581082050080c0460503c0c77000458112b030000a0d60403c0c1a098358100a0781a54046040e41e060281181406028103c116
  | 6, 3, 5 => 0x503c0cf0004b181057078180a046040ccb20f030018100a03001304163a0188e05120458100a030000abc60420c0c1f00035810542e8080c05604200b0060001589440078183e0462c818000512045810e90501800246040281e060d0d98b002030000a116040f00c1f0009180406028101a116
  | 6, 3, 6 => 0x401800051231d8b8572d81800056040300c000290593840078180a046040280c00971058100f110000a0d60781800440684581458030000a116040300c00210158103c078183e4760433cb20f030018100a01430000566e1600c000283581058030000ad76041641e060030181002034b400056
  | 6, 3, 7 => 0x42400c1f000358100a030108841604344b206268018100a031445732698818000598035810660603c0c04607819160506a2981402031ec00116050f43e00120458100a1a01800056050bc0406020458100600014492f6041508a060001581002030006c0d6041600c0002b6d8140f4e8000a116
  | 6, 3, 8 => 0x50092400028458b8660616c0c006041b88a06340019e20a033c0002460403c0c0002b2181e060001438116040080c1f0d0158100f030000ac76053300c0002ccd8100f034d0007c6040292400028918112b03014080d60516c0c0002ccd81e06002681a116043d0180f0300181006000ac3c416
  | 6, 3, 9 => 0x40080c0002bb58113701018000560409c0c00028358140f000166c116042ac04060f801810d007818000560403c0c0051835810060f800820d6040093a00028358100a170000a416040299606000158140f03124001164a8080c00029958101701018000560503c7a1f238458100a07cd400056
  | 6, 3, 10 => 0x2e16c0c05020358100a0300048c06040300c1f0009181e06021101a1169c0080c00028458100f03000386362c83c0c0502045810e90503c0c046051600c05020458103c078183e04604018002b208358100c0307c9a006040282e0600015810402e818840562003c5400028fd8100a0316800416
  | 6, 3, 11 => 0x40286806028118100a32019f0056041600c00098358dc0f031a000116050080c006004581006000143c656040284a2a0001581058030000ab76040281f15000158100a22818013960403c0c0002b518105727818a20566e0180005120358143301018001160401800051235d810671783c0c006
  | 6, 3, 12 => 0x40080d3c000158100a2c018003666e03c0c00028358100f0301408c760403c5000028358100a0781800c06040301e060f8018100c078183e4760503e76000284581402690000a1160401800051236d8100c030005624607818000506ce981002030c800056041500c00028798100c0781801046
  | 6, 3, 13 => 0x403c0e060001581018078180a0460401a4c05528358140600014e2116041740c420283581074010180a146040281e92028118200f030000a3f60414c0c00028358800f030000b336040e40406000158100f030000adb6010180005840458113d010180005607818b400068458140f1e87c08116
  | 6, 3, 14 => 0x43a41427030018105803000880d604164b006000158100a078183f3f6041b8b206001458100a0b8180a0462c0f4000506845810020307c003e6040280c1f001798100f100000a0d6043a4e80203001810ba010183e006040285c00158918100a033f40b3e60409c0c050203581402030019a116
  | 6, 3, 15 => 0x251005e0f030018100203000563e612818000506845810580301408b76040281e0600501810570101800056040280c00159798e8270311c0a11604028b09d0001581054178080c006041d0b006238158100a2e818a22b60424c0406003018185b030000a846040bc04060019589440010183e006
  | 6, 4, 0 => 0x449c0406000358800f0307c003f6041d40c00028358100f0301408d76478281e28458158100a0781808c06040180013120358100c078183e046050880005120458112b0c0180a0460450c1e060f8018114201018000560401c0c0002c218100a07d0400056040080c35000158102f2c8080c046
  | 6, 4, 1 => 0x424c0e060001581002030000b466440180005068458100a1e8000a4160403c0c00098358100f0311c260d60403c0c00a28358140f110000a1162e030b6060f8018107418018000560403c0c050236d8100c07818560462e0284206000158100a078183f4460419818020300191e540101916056
  | 6, 4, 2 => 0x498080c05020458100a078183f4861e8000a2406845810bd010183e006041600406000158100203014080d6040ccb20203001894401a01800056040281e060051d8105803010880d6052400c1f000458100c03000a205604018a2059903581002030000a7c62e16c0c0002b6d8100c078183ec36
  | 6, 4, 3 => 0x42ac0c00028798103c1783c0c006040281f4a000158e802030000a1163a0080c47028458108003000564164e100040602811810740101800c0605018000512525810e9050080c006040f004060f8018944007818f6006041005e0600109810590101800c060434c1e06000358100600110480d6
  | 6, 4, 4 => 0x40287a1f00091810170311c0a3e6040c00406000158980a2583c0c00605018002b208458114b0101800056040180005120718105803168000d6041d004060d01581427030000a116200080c0002a29a300a030000b306041d40c05020358140f0300146116051200c0002845814060f80082116
  | 6, 4, 5 => 0x40bc0c00210358140f140000a116788280406780018100a078f43e476050bc1e3d000458100a180180005604028049200015810a2030000a0d6040284a06158118100f030000a1c60503e9a00028458114c01018000560403c0c004d035814021e87c00116040281e060a04d8100f03010260d6
  | 6, 4, 6 => 0x41b80c68000918109701018002b60514c0c00028458104e03134000d60402c0406000158100a078000b366042ac5e020300181e060f8681a1167d83c0c000283581e06238147c1160403c0c68002158a802030000a11604018084412035810590301408246040301e060fb6581058010180a046
  | 6, 4, 7 => 0x40281f510001589440030000a1e60401800050f0f98102e00014480d6042e80c0002879814270301408116045400406000158103c07818f600604028b0060281181e3d028101a116040280c0002d3d81406930154a116051740c42028458e8020301408116040280c0002d3981067178080c006
  | 6, 4, 8 => 0x403c5c00028358100a0313401396040080c0002d518100c1783c0c0060403c0c1f308358100600014bc0d6041740c5102835810062d000480d66e0080c00028358100f030000b536040281e060fd4981002030000ad76832e80406000158100c010183e006040288a060004d814029d8000a116
  | 6, 4, 9 => 0x403c0c1a15a9d8b85b030000a1c60410004060004d81002030000b0860503c5005020458140f1e9ec001160401c040600015814060004c481160403c0c5a000358100a078f43e046040280c0002d5d8100a030000b5660455404060001588002030000b3360403c0c050207181002030000adb6
  | 6, 4, 10 => 0x41644e06000159324007819420560433c780f0300189440178080c00694028160600015810581e8000a0d6040280e06000158102f01018003e6040283006028118140f03000261160503c0c4709845810cf5e83c0c006042e85e0203001810331e03c0c006040280c004710581075030000adb6
  | 6, 4, 11 => 0x433d2006340018102fad0080c0060413cb206288158100a03000261e6040080c0002d6580c0002878821160402804060230181025030000a0d605018a205990458100600016b00d6040940c680001589440128183e006040080c0002bf18100a07818341361e03c0c000284591eab0101800056
  | 6, 4, 12 => 0x78a80005068458100a07819c8136ae0280c00029058100203000260d6050401e06000158100f0307c280d6371641e06000458100c07818f6006000200e0600015400080c0180a04504028440002891814d30781800116050180044120458115b0101800056042ec0c0002835800080501858055
  | 6, 4, 13 => 0x402804060051d81088030000a0d6042e01e060f80181075030000ab76040280c0015a19894402c01800056041600c1f0d035814060026848116040281e22000158100a07ba83e0062c0183e0006845810020301409086042081406001059b80a2c01800056050191605122298100a0307c00866
  | 6, 4, 14 => 0x40080c0015851818060001448116040f40005120358100a030014624647ae804060001581060178080c006050f400050f04581006000151a0d6000401e06000154105413818000560503c0c04098458b808050b800056041b81e060031d81067030000a246030000a41068458b006000ac1a116
  | 6, 4, 15 => 0x45780406000158100a078a83e0060403c0c0002d758102503014080d6
  | 7, 0, 0 => 0x20e802030000ac00041d004062381581406005880a2408b821740a030000a24750020140f0307c00e0807818000509835c10ba078080c0002b820c0590781800057b0820144f031440ae9c040285e0203001c1160050180005123820144f031440a1170503c0c000284514e080503c0c0002d7dc100f0307c002406bbc4100a010183e007
  | 7, 0, 1 => 0x4208140f030008ee08051381e060f811c940a200180005123800100a1381800056251001e02030000ae000603c0c000284580008078f4000506b020140600014483e70403c0406000147ce00040281e060028d80008051200c0002b000100a0307c004160403c0c00158901ae080503c0c0002979ec6080503c0c0002b82014250307c00057
  | 7, 0, 2 => 0xb2820140f030000ae950403c0c1f00035c140f03000c20508b821560a078180a047041600c00288141ae0a078183e6800045c000805018002b20b0219e0a480183e007041d0140f0300026ea0040281e06000adc100a1281800051fb8201e06000141b6470424da202030000ae08053440c0502091c10060d0000a2406b820dc0a078183e047
  | 7, 0, 3 => 0x940201458030000ae080503c0c00028f9c100a078188e051f382014020307c00137042441406001440af06040301e0600015c1e060011c0a0d08b800b80a2d8180a04604028a802030000ae08052b41e060f801c94080503c540002b970100a030000a4170503c0c00b101422e08050080c0002995c140f0307c000d08b800140f0301088116
  | 7, 0, 4 => 0x40280c000281082e99040281e060f801c10cf3a0080c0002b928100a030000a4170403c0c1a028354ee082d818000512035c1074050080c050238009440030000a246041b8b006000141ae08498301e0600015c140f03000560d08b8201e060d0000a0d7370288a060001422e950403c0c0015835c1e06000141aa708b820140f0307c340d7
  | 7, 0, 5 => 0x281e062d00022c99040281e06000adc0008078188e051f302014060011c56247041b814060001536f310503c0c0002a11c00082a0080c0002b0201e0600016cc0d72e0301e5b030000ae00040080c00029958000f0307c000d08b021260a07818084470433c1427030000ae0805018000512211d1e080503c0c0009b800100a078a000056
  | 7, 0, 6 => 0x2e03c0c000283422e080503c0c0002a11c00083a0080c0502302126ba0101800057b4020b20f030000ae08050080c7b00015ece080503c0c0002b8201e0600014e60d70003c0c001583422c08050bc040602811c100f66018000506b800100a29818000563a0281e3d0001422e0a078180a0408a29c94080503c0c1f50b800100f0307c340d6
  | 7, 0, 7 => 0x419da20f030000ae0a030000a2420845c94402783c0c0002b821260f0307c000d7041d15602030000ae08200080c0021015c10820503c0c000238201406005ac0a2470002014270301408c082c83c0c0002ce5c100f030000b6a06b821260a078183e61707818000506846d2e8f04028040602811c00080501a4c0552b000100a2e81884056
  | 7, 0, 8 => 0x40280406003fc0ae083a344040600015c100a078180a041f38281e0600014281170424c1e06000ac1ae0f030000a0406845c10ba0503c0c05023970100a0307c002472503c0c000283422e08498281e062d001c10ab0509c0c0002b822c00a078180a047040280c0002905dae0837029a24503001c100a078080c0009b970100a0307c9a007
  | 7, 0, 9 => 0x41600c00458141af6f04028040600015c140f030000a4108b970100a030005624704029a227030000af6e040281e060f801c100f030680a0406b820140f03002d605704028c00f030000ae08078183e0006addd1e4007818000506b9281440078180a047040280d6d0001448e08078180005b6035c000a12818000508b0200c0028814480d7
  | 7, 0, 10 => 0x830201425030000ae0837018000512035c1171050180005123820143c07818000570002014060004c48c084883c0c0002835c100a078183e00b4b8201e06000ac1ab77040281e06000157ee5c040281e060f91dc100a20018000520bd84100a0781800137045c01402030000ae4a040280c1f00091c100a5e83c0c0002b820140f0300026117
  | 7, 0, 11 => 0x128800f0301408c0a2e8080c0002845c100a030000a1e20b821260a1281800057040286602030000ae082803c0c0002835c100a2c01800f802b8201406000ac08247040281e3d0001448e000402a4e02030018940805018002b1238201e0602812cc0d7040289ed1031440ae08050bc960f03001c100a078180005b93820e80c0781800057
  | 7, 0, 12 => 0x4e02804060001422e0801018004202835c104e07818000506b800100a078180013600020140f0311c26c0867828040600015ec208050080c050239b814d107818001170503c043d0001422e08050080c0002b01c100a010180a0408bca0100a07818000574e02014060001448e080796c0c0502035c94080503c0c1f23bdcc100a0781800057
  | 7, 0, 13 => 0x4324140f0300056e08051600c1f00035c1097050180005123820140f110000a84747820180f030000ae00040280c5102cc9938080503c0c0002bda0100a030000a247050080c0002846e8e0a03498000512045c00081e03c0c0002b020dc0a2c83c0c00704324140f0307c00e080603c0c0002871de208678281e06003820140f0301408847
  | 7, 0, 14 => 0x40f09e0f030000ae083702804060f801c1074078183e0006b8201427030000a3e7040289c020307c00e080503c0c0002b39c000a1e8000a2408b0281e0602810281170503c0c1f2680022e082c018004702835c100a01018005115b8201e062d0000a0d7000200c000287882c083a0080c00028f9c100a2783c0c0009b970145b030000a847
  | 7, 0, 15 => 0x402880060f80048e0807818017702835c1040078080c1f003822ec0a078180005700020dc590781800c080503c0c0002dd5c10ab050080c0002b8280c0002890236470503c0c1f0009022e0805018000520835c100a2c018002b06b8281e06930000a1170002014d30781800c00040280c002209181058030000a0d53b8201e0602812d80d7
  | 7, 1, 0 => 0x2e020140f030ac08e08054001e06000adc109e0503c0c0002b8201e06002840a0d7040281e060004ef2e08050300c0002891c11780503c0c0002b820180f010180005700020b0060f8001ac0803001160512035c140f03000562408b8281e0600014261172e020140f0307c08e08678281e060004dc107407818002b06b820dc0a1783c0c007
  | 7, 1, 1 => 0x41b81e06028101ae00040281e060204d8100a078180005bd3820140f034d0000570503d240002846d2e00042ac040600015810820503c0c0006b8201e06003980a0d7000200c00029041ac00041600c001583591e08078183e0006ba701093010180005704028800f0307c8eea00415c1e0600015c94080503c0c1f023a80100f030000a0d7
  | 7, 1, 2 => 0x2018060001448c08498281e3d00015c104e1e03c0c1f0038201e060f8001a6570503c0c1a0001422f61040281e0600215d1e0807818002b06b820140c07818000570503c0c0002846f8e4a040281e0615811c100a078183e003fb820e80a12818000570402af60f030000ae0805018000512229c144f078f4000508b9701058030000a0d7
  | 7, 1, 3 => 0x40288a06000150ae08050183e0012035c00080501808441230201e020307c000d70503c0c0002d9822e00042081e06000358100a6883c0c0009b82014060f9a0002470403c04060f9a000e00040285e06001098100a078180005453820140f03000561e7041600c00028101af61041b8140600091c94082c018000506ba70100a078180a047
  | 7, 1, 4 => 0x251001e25030000ae08030000a2406a9dc10ba050080c0002b820140f030000b7e7478201425030000ae080503c0c05024e5c0008051380c4d003020140f03001fe85700020180f030000ac08055f41e060f801d320807818000506b822c00a0101800057040f1a20f030000ae08030008e0512035c100a2c018000520bda0100a078180a047
  | 7, 1, 5 => 0x40280c00028910cf610403c0c1f00035c100a078180005583820140f0307c8e0d704029a2020301408e08078183e0006845c100203068000506b82014900307c00057000281e3d0281022c4a05100040600015c10af0503c0c0002b820140f030000aac7040280406000147ce0805018002b12035c106e0503c0c7b0038201e0203000560d7
  | 7, 1, 6 => 0x20145d031440ac00042e80406000159260a07818002b08b800100a031680024600022c002030000ac4a4a8281e0600015c106e689641e06003d84100a07818b400704028800f0307c08e00040183e00120358100a07818b40008ba811e0a0781916057040309e0f030000ae00040285c00028918140f030140811b23a4c140f0307c00117
  | 7, 1, 7 => 0x503c0c0002a1422e080503c0c00b14e5c14400781800051fb82014060f8000a417001288002030000ac080503c0c0002a19c104001018005102ba7010740101800057000200406000147cc08050301e0602811c000803000562406b000100a030000a5e60501800510289022e080503c5400028fdc106e0503c0c007fb97010390781800057
  | 7, 1, 8 => 0x74028800f030000ae080503c0c0502229cb80a0616c0c0002b9b8140600014481170402804060001508e0807818340002addc10402c018000506b8201e060f801fe0d7040280cfd0001482e000403c0c1f238358100266018000506b9601e06000141a117041d8140f0307c00e5c04018000512035ed0083383c0c0002b820b602030000a0d7
  | 7, 1, 9 => 0xb0820dc0a0781808e084b8284e0600015c00400781800051fb000100c078180a0460403c0c0002836d2e5c0415c1e0600015c100a030000a14123a651e0a07819160570413c1e060f8001ae08030000a0412035c100f034b4000506b928100600014480d70402804060011c56e0a078180a04b3045c10740503c7a0002b970100a078183ed97
  | 7, 1, 10 => 0x40281e060001666e002e030b606000158100a2c03c0c1f003820140f0301408b07040281e060f8101ae4a0403c0c0002835efe080503c0c0002b928100f031a0000570413c1e06000ac1ae080503c0c05022b1c140203000840508b820140f030000b2c7051381e060001422ee00403c0c0002835c10408003c0c0002b8219e0a2703c0c007
  | 7, 1, 11 => 0x503c0c5a0001422e08079140c0002835c100a07818560406b821920f030000a0d7c0020140f030000ae08370288a0602811d1e9507818000506b97010660603c0c00704031a20f030000ae08053441e0600215cb808050080c1f003800100a12818000560420014060001482e08648281e0630815c1e060f8000a0d08b8219e0f0307c000d7
  | 7, 1, 12 => 0x41001e06000143ce4a0402804060f801c10820503c0c00123820145803068000572e02014020300056e0837029a20600091cb808050bc1e060039d0140f0307c00117b78201425030000ae080503c0c00c0815c100a1792c040600383c0c0002834223f7041b81406000143ce0801018005102835c100f0307c340506b820145807818002b7
  | 7, 1, 13 => 0x2502014020300056e0f030000a2406845c9408050bc1e060038001080030000a416041b80406000141ae08b8828040600015c0008050080c0009b1d0140f0300056117041d014690781800e080503c0c0077015c00080503c0c1f0a302014060f800498377882014060001448e000403c0c1f020358100a010180005c13a541e06000141a657
  | 7, 1, 14 => 0x280c000290422c8f0503c0c1f00045c100a03014081412382014582d81800057040280c1f7800048ea00503c0c0002845cb808078180a0406b822000f030000a0d70503c0c005081422e0820018000512035c100a01018002b023820140f010f400057000201e06158101ac08678281e0685815c100a07818f20006b823080a0781800057
  | 7, 1, 15 => 0x40281e06000ac7ee08370281e060fc2dd2a0f030000a0d08b820140f0307c01857040280c000284c48e4a0403c0c0502035efe080503c0c05023da0100a010180005704029a20f0316800e00045c40406000158000805018000546b0200c0002878480d7370281e060281022e08050180a0412105c100a078183e001fb821a20f0307c000d7
  | 7, 2, 0 => 0x424c14060001482f87040281e0600015c000a010f4000508b020140f0301408417041d01512078180ae080503c500002a29c100a07818018602b800100a128180a0460425c1402030000ae00040287a00028919f20a2003c0c0002b8201402030000b397041b8142f0101800f614a83c0c0002835c000807818f20006b0201e06190000a0d7
  | 7, 2, 1 => 0x410004060011c0ae4a04028680600015f100807818000506ba64140f030000a1170402880020307c00e0a030008e0512045c0008051140c1f003170100a07818f6007050080c0002846c8e080781a780002835c140f010183e0008b821000a03000562470403c0c00028781ae00040280406001119d0080503c0c0015b820802f078080c007
  | 7, 2, 2 => 0x41641e06001440ae08400281e06000adc100a060080c0002b820145803000a2057050080c0002846f8e00040285e060014591e083c0281e0600382014401783c0c007478281e0600016d2e000425c0406000158106e054400c0002b82004060022c0a0d704029a225030000ae0805018340002891c140f01018002b08b8201e020306800057
  | 7, 2, 3 => 0x403c0c68000141ae0a07818000553845de2080503c0c0502382014d307818000570403c0c006c8141ae00050183e001204593808050080c05023820144f078f4000570424d040a0781800e080603c0c0002a11cb808051140c0002b820140f490000b697041b814d10781808e95040281e060f801c94080503c0c7b003820e80a030000a867
  | 7, 2, 4 => 0x41d0dc0f0311c0ae0a078183e0008e25c100a078183e008438001406000ac48116040281e060d0154ee4a040288a0600015d260f030000a0d08b82014060001660417041b81458030000ae08271641e0600015c1078051501e060038201402030000a8a7040280406000ac3ce000410004060f8018100a07818340002ba54100a07818002b7
  | 7, 2, 5 => 0x7818000506adc22e08050080c1f34001c1093050183e00123820140f03000570870503cb6060001508f61041b8140203001c102f078080c0006b8280c000289023697000281e060f91c22c080781800e102835c100ac503c0c1f003820b0060f8000a0d72e0280c000289022e000403004060001581074052400c0002b820800f03014080d7
  | 7, 2, 6 => 0x43440c00288141ae08498280c0015891c144f078183e0008b8280c0002810481170424c1e020300056e080503c0c2b02091e0c080503c0c1f003800100f030680aa76250280c000289022e0801018004702835cb8080603c0c1f003822c00a12818000570002014690781800c08050080c1f00035c0008050080c04223000100a078183e1a6
  | 7, 2, 7 => 0x40280c00028910ae08498281e060f91dcb8080603c0c0015b820e80a3489c0c0074782880060001448e08050080c0015835c940a200940c0002ba3c800f0101800057041d014060001482e08200080c0002811c100a030000b6c123820142f07818000d70002014060f8003cc0801018000506a9dc00080503c7a05023020b20f03000be057
  | 7, 2, 8 => 0x2e0201406000143ce08050bc0c0021015c0008010183e0006b0201e06000141a7c7678281e060f80022e08488280c0002891c1091078080c0002b80010020307cd0006000201406000ac3cc08051001e063d801c144f07818002b08b820b00b030000a0d783020140f0300056ef1051001e060f801c1058030000a2406b970100f030000adb7
  | 7, 2, 9 => 0x50080c002881422e00041e0140f0300192a0a0781800051fb800102f07818000d604028b0060022c0ae08050183e00124c1c1050050180005123820140600014489b7478281e06458141ae0a079140c0002845c1050078080c0002bb24140f030000a117040281e060d01408e000402804062d0018106e2a03c0c0002bbe4100a07818002b7
  | 7, 2, 10 => 0x281e060f81022c08401000c0002891c1458030000a0d08b820144e030000a2474caac140f030000ae95041600c0002835cb80801018000506b820140f0300056b77250201406000143ce8f040280c0002905c1074410281e06003800100203000560d6001288025030000ac6a040281e0600015d38080603c0c0002b820b00f030000a0d7
  | 7, 2, 11 => 0x402804060001666e004783c0c8b028358107407818340506b800140f030ac08116250200406000141ae080307c000512035c100a07818018c02be2c100a0781800057042e0140f030000ae080503c0c0002a6dc10500503c0c4702b9b81402030000a1173a03c0c000283422f68040301e0600015c00080503c0c003f302014d12b01800057
  | 7, 2, 12 => 0x4c820e80f0311c0ae080503c0c7b00035c100a01018000520b829a20f0307c00117001600c000283422c08050180a04b6091c1074050183e001238281e060281023697000201406000150cc0004198140f03001810802003c0c0002b970140f0301408117054001e060001422e08050080c0002851c100a031680005123820040600014080d7
  | 7, 2, 13 => 0x40281e270300056e082c83c0c0023815c100a2c018004702b8208002030000a1e74783c0c000283422e080503c0cec00015c940a078180a0408b8201459078183e00700021700f030000ac083a0280c0015891c000805018008e1235a0106e0503c0c007041d01e020300056e5c040285e0203001c100f0307c8e0506b821260a078183e047
  | 7, 2, 14 => 0x40281e06028110ae99040281e0650815ec20805018000520b800100a480180005625020142f0101800e0805018000520845c100a22818000506ba3c1440078180a0470002004060001428c5c040281e063b801c100a2c018000553b820158e0781800057041b8140f0300272e08498281e0615811c100f030000a0d1fbe34100f030000a0d7
  | 7, 2, 15 => 0x4208140f0101800e0840018000512035c100f03134000506b820e80a078188e2b7000201e063d8001ac8f040280c1f00091c000801018000520b128100a128183e007740201e06000141ae0807819e40002835c140f030000a1e08b820dc0a688080c0070424cb006000141ae082c03c0c0502035d4008050180005123970100c03000a2057
  | 7, 3, 0 => 0x478201406000ac48e08050bc1e060f801c9408050940c0015bc60100a030000a417000201494030000ac080583c0c0002835c00082c83c0c1f003000100a2c0183e006788201402030000ae08499b8040600015c106e050180a04123821220a078180a04700020140f150000ac08051000c0002879c100a07818000559b820144f07818a22b7
  | 7, 3, 1 => 0x40281e060001636e00040280c00029058111a0503c0c0002b800100a2c018002b6000208a06000141ac9c040284a0600015d40080503c0c0002b820140f03003220570501800051203422e080503c0c00c8015c1058030000a0d5bb820a00a078180a047078080c000283422e9504018000512035f1e080503c0c0002b821260a07818f2007
  | 7, 3, 2 => 0x20e80f0311c56c08578301e0600015cb8082c83c0c0002b970100a2c01800057040289c0f0301408e08050080c0502051c100a010183ef0003820140f030000b9370403c0d340f8001ae99041501e0600015c00083b0281e06003128100a88018000570002014691381800d92040288a0600015c108007818000506b8208002030000a0d7
  | 7, 3, 3 => 0x40289e060001482e08078183e0502035d32080501800051238201454078183e007040080c00028781ae08030000a2406c21d2a0807818000506b9701074078188e0570503cb6060001514e0807818000506b5dc140f031a0000508b8219e0a4801800057000208006000143cc0a0781800d902845c10cf0503c0c6800380010820501800246
  | 7, 3, 4 => 0x503c0c007081422e08aa83c0c0002835c1059078180005023820140f030000b9470002014021e8000ac08051600c0002811de2080503c0c0009b8201e06000141adb7040280406000ac48e00030000a2406845894082c83c0c0002b822420a0781800057250201458030000ae08050080c000284dc100a078183e050a382014ad0781800057
  | 7, 3, 5 => 0x219e0f031a000c080501800050f035c100f030000a0d8438201e06006540a0d704028802f0101800f61040280c1f00091c0008050bc8a06003170100f030000a1c7041001e06000156ee08051200c0002a15c0008010180a040a302014060f80048117050bc1e020300022e4a041d01e0623815c100a2a03c0c0015b820158e078180a047
  | 7, 3, 6 => 0xb0820140f0307c8ee083a1600c0002835c100a1a01800051fb82014020306800057040281e060f91c22e0849818000512035c14d103000a20508b8201e0602810480d704208144f0781800e085c3441e0600015c1e06003fc0a0d08b82804060011c0a117041d0140f030ac08e08649d01e0623815c100a07818000591ba64100a0781800057
  | 7, 3, 7 => 0x41b81427030000ae00050080c1f000458100600014480d5bb8001006000143c0d6041b81448030000ae00041005e0203001894080503c0c490038201e06000141afc7041d0dc02030000ae4f07818000506845c0008050180a0420b418100f030000a0d70002014060f91c48ca0040281e0602811c100a2c818005102b820140f036400a047
  | 7, 3, 8 => 0x280406000ac22c00040080c1a000158145807818000508b92810540781800057000285e0f0300022c5c040280c0002891c140f03014080d08b820159607818000574a8201e06028101aea02e028b60600015c10d12c83c0c1f003a3c100a07818560472e0201406268000aef90403c0c0002835c109307818000506ba3c100a2e83c0c057
  | 7, 3, 9 => 0x40285e06001440ae0a01018000508da5c100a68818000520b9701402030000a11700020b206001440ac8f041600c0002835cb80f2d818000506b82014402c01800057041b8144f031440ae08cc8281e060f801c100a2713c0c5102b8201406006600a41726020142f0781800e080503c0c1f003fdc100a0365c000512382014060001449697
  | 7, 3, 10 => 0x41600c0002834cae4a2003c0c0028815c10cf050183e00123820c858030000a0d704028680f030000ae084982804060f801c11700503c0c1f003820e80a138183e007041d0800f0311c0ae08030000a2498035c0008410281e06023020144f03000562470403c0c00858141af6e040281e0600015ede080503c0c1f003820142f01018000d7
  | 7, 3, 11 => 0x40281e06000d81ae08050cc1e060f801dc0080503c0c0002b821260a01018002b70432414060001448e0a01018000502045c100a078080c2b023821260a1783c0c007cd020140f0307c00e00078180a04068458000a079f4000508b020e80a13818002b72502804060001422e00040285e0600079814060f8000a2408ba64100a078180a047
  | 7, 3, 12 => 0x46701e06000141ae0a078183e4702845c10cf0503c0c1f0038219e0a078183e477350201402030000ae9c04030040600015c105801018000506b800102f01018000d6b0820140f0307c08e080503cb6060004dc100a01018000542b820140f0307c081170466cb006000141ae0807818000598035d1e0a200080c0002b8201402030000b6c7
  | 7, 3, 13 => 0x403c4e06000141ae08051a41e0600015d1e930503c0c8b02b8281e06910000a117040289c0f033840ae0a078180005088fdda20f030000a0d08b820140f0307c3405704324140f030000ae083a018000512035d1e950503c0c0002b821220a01018000570002126020307c00c00040280c1f020918100ace83c0c0002b800145b030000a846
  | 7, 3, 14 => 0x40282e0f030000ae00479000406000158105907818000506b820140f030000b9e704028b006000141ae082c018000506845d40080513c0c5102b800100f030006c0d6041401402030000ae08200080c0002891c100a030000a2476b800109301018002b60002014061581048c4a040280c00029c5f00080503c0c5a003821260f03014080d7
  | 7, 3, 15 => 0x413c1e06288141ae0a07818000508e7dc100a07a74000506b820e80f030000a0d7041d01e06238141ae08053440c1f00091c100a270080c0002ba00140600014481170503c0c4d0001422e000503c0c7b000459d00a07818000508b82014060f8000a1e7b0820b006000141ae5c0424c040600015d2a0a07818000532b970100a0301408247
  | 7, 4, 0 => 0xd0820140f030000ae08010183e0002835c10930503c0ceb003800b80a2d8183e006478200c00028901ae4a0424c040600015c9408050180a041239281025030000a0d74c820e802030000ae08d00281e060f801c102f2c83c040600380010910101800056041641e06003840aef1041b8140f03001c10580781800055bb8201e06028101ab77
  | 7, 4, 1 => 0x41600c007f8141ae004a83c0c00029958100a6883c0c1f23ba80100a07819b205700020b006000141ac4a2003c0c0050815c100a01018b40002ba00140f030000a1179c0281e060001422e00051140c000284580008280080c0002b3c4100f0307c000d7040281e0602812d2e99040284e0600015c000a07a48000508b000100a031e400246
  | 7, 4, 2 => 0x47820ae0f030000ae950503c0c0002845c100ad103c0c7b003820142f2c83c0c007000201e9d000141ac5c040281e2200015c100a2783c0c2b023821a25903000a205704028040602812d8f31040280c0002905c100600014480d32b820e80a010183e0070424c140f031ec00e083c0281e0600015c102f07818000506b82192930101800057
  | 7, 4, 3 => 0x4324140f0301408e083203c0c0002835c1080078180005843820dc0a0781800137041d014060001572e08051381e060004dc104f2c018000506b800100a030000a9b6041d014020300056e0a078183e0502045c100a030000a4152b820140f0345c00057041d0142f0781800f614a8281e0600015c1402030000a1e08b8219e0a078183e047
  | 7, 4, 4 => 0x205e590781800c0a07818000584045c100a2c0180a0406ba80100a0101800057b1820140f0307c00e00041d004060f8018100f0307c001306b801380a6601800056040281e069e0000ae082a03c0c0002835c009c0516c0c0002b020142f010183e00704138780f030000ae08498288a0600015c1002030000a2406b820140f030000a7f7
  | 7, 4, 5 => 0x403c0406000141ae083a0281e0602851c0008053448a060030210e0a030000a247041b814020301408e083a03c0c0502035c100a031a000051238201e02031a0000570466c1e06000141ae00040284e060f8018b8083383c0c0002b823460a078180005704198140f030000ae081c8281e0600015f10080503c0c0002ba3c100a010183e007
  | 7, 4, 6 => 0x2e020e802030000ae0805018008e02891d260a030000a2408ba3c100a01018002b704580140f0307c00e9904028a60600015d260f01018000508b8281e0602810481170503c7a002881422e000503da40002845ac208030000a2406ba3c100a1783c0c007040281e068e0000ae99251001e0600015c00083a0080c0015b0200c00028901a117
  | 7, 4, 7 => 0x40281e06000ae64e08056940c0002891e0c0a07818000508b9281440078183e0074e1001e02030000ae080501b480002891cb8080509c0c0002b820140f0307c003e72e0301e060001422e0849900040600015c100a200180a041238280406000141a117043a4e80a0781800e082003c040602811d2a0801018000506b800100a13818002b6
  | 7, 4, 8 => 0x210e060001448cf90503c0c0002845c100f031ec000506b820140f03000563e725020e802030000ae080515c1e0600015c00080513c0c5115b0001082050080c006041d41e06000141ae08b8829280600015c00081c83c0c0002b0001406000143c116251001e060011c0ae08053441e060f811c100f0307c340006b800105803014080d6
  | 7, 4, 9 => 0x80c000283422c9c051001e0600015c10c93a0080c0002bcc4100a03000562470402a840f030000ae080503c0da400015c100a2c0183e0002ba64100a01018000570403c0c1a000ac1ae0803001fe0512035d1e08078180a0406b928100a13818000572e020144f031440ae085c03c0c0002ce5c105907818000563b820140f030d400057
  | 7, 4, 10 => 0x424c1406000143ce08051a44e0600015c94080513c0c5102b82014020307c001170503c0c008581422e08078180a0406995c100a03000562452b8201e5b0307c000d700128800f0307c00c08689600c0002835c140f030000ab708b82015a70781800057043241427030000ae9c040280c0021015c100ad303c0c0002b82015a50781800057
  | 7, 4, 11 => 0x4324144f031440ae083a0288a0600015c100a1783c0c0008bcc4100a07818002b7040301e06001440ae080503c4a06000adc100a078183e00423800100a030003ccd6c9020140f030000ae08488301e0600015c00082b83c0c0002b02b500f030000a117b082014020307c00e0833028180f03001c104f030000a2406ba3c14540781916057
  | 7, 4, 12 => 0x4028b00b030000ae080503c0c0002d19c1059078180005123820140f030005684704028b0060001448e00040285e060009181058078080c0002b801384007818000560424c0406000141ae08050180a0412035c100f010180a0406ba3c100a2e8080c057045c01e06000141ae083a09c0c0002835ec208050bc1e06003dbc100f030000a0d7
  | 7, 4, 13 => 0x3a0280c000289022e4a04028a60600015c1002030000a0d5bb9d01e02030000a1170402b540f0300056e08688bcb20f03001c9808050bc040600380010660603c0c006000212606000143cc000402804060f91d8000a178080c0008b020dc0c07818000570503c0da90001422e082b93c1e0600015c10740505c0c0002b822240f030000a0d7
  | 7, 4, 14 => 0x23c14064581448c8f040288a0600015c00080501800055cb24c140f03014081170433c1e06000141afac040281e0600015c140f13818000508b820e8400101800057056ac1e060001422f610403c0c0502035c100a5e83c0c1f0038201458078180005700020142f0781800c08078180a0406845c9440078180005023800100a01019aa006
  | 7, 4, 15 => 0x513c1e062881422e08050cc04060f801ce80a078188e0508b8015c0a030000a246041b8144e0781800e08050180005126b5cb80a2d818000506b821260a178080c00707818000506846e8e08050080c0002da5c145907818000508b820143c078183e007040288027030000ae9504028b00600015cb808050080c0002b800100602810480d6
  | 7, 5, 0 => 0x403c0cff028101ae082703c0c1f00035d1e0a030000a2408b82014060001449837250284a060001422e086782804060f801c100a033f40005123800100a079f400056041d0140f030680ae0807818005115835c100a2013c0c5102b928100a0101800057051001e060001514f73040281e060f801c100a0307c8e05123820144f01018002b7
  | 7, 5, 1 => 0x1641e060001422c080503c0c0002b1dc000a2c018000508b021560f030000a0d7041b8140f0316800e0864828040600015c100a078180005d6b800103c078183e006040285e0f0300180ef10503c0c1f00045c100a030000a241fb821a20600014480d704028b0060001610e0a010183e0002845c100a198bc1e06003820dc0f0307c000d7
  | 7, 5, 2 => 0x40281e067e8000ae5c040281e060004dc104f078180a0406b820145d07818002b70002014063d80048c003a03c0c47028459d0080501800051238201e06000141bae700170b606000141ac9c040281e060f801c0008498bc0406003280100c0781800057050bc1e060001422f61040281e063d801c10740501800050f3820140f031ec00117
  | 7, 5, 3 => 0x4028b00f0301408e080503c0c0002e15c0008050bc1e060230201427030000a0d7040285e06000143ce0a01018000512045c100a6883c0c1f70b8201406005880a417b4020140f0307c00e083a0080c0002835d38080503c0c0015b800100a1a01800056040281e06000147ef8d040281e0600015c0008050080c1f0230281e3d0011c0a117
  | 7, 5, 4 => 0x40281e06006bc0ae8f040280c0002879cb808050080c05023820140f2b018002b70503c0c1f0004c22e080503c0c0002e7dc100a03000a2054238001074030000a1e6051501e060001422e080503c0c1f004e5c000807818000563b021265907818000570424c1458030000ae000402804061581180008648080c0002b128100a0781800137
  | 7, 5, 5 => 0x40280c1f0281048e08050bcb20203001c00080503d240002b0201458030000ab770403f6006000141ae95040280c0002891c140f0307c0011b239d0140f0301408117040bc0406000141ae080513c0c5102835c10970503c0c0015b820140f0101800c0704029a2020307c00e000503c7a1f000458106e050940c0002b8212674078188e057
  | 7, 5, 6 => 0x45c01445030000af065d0281e0600015c00080505c0c0002b020140c078183e007b78201445030000ae083a0285e0203001c000813818000506b020140f030000bb17040281e069a07c00e000402804063c80191e0801018000506b801e20a07819e000604029a22f0781800e4a04028040602811c100aa803c0c0002b82126020307c00057
  | 7, 5, 7 => 0x403c0c00028347ce0a07818f60002845c000827818a20506b021740f030000a0d7040280c000289210f610433c140f03001c100f0101800058438200406000141a657040301e060011c0ae95040281e0600015c100f030000b3206bb70140f030000a0d7040281e0600015aee08b003c0c0002835c100f030006c0506b823640a078183e007
  | 7, 5, 8 => 0x988200c00028901ae5c040280c00288adc100a078180a041fb82015550781800057043441e06028101ae080503c0c1f00229c140f1e8000a0408b820140f030000adb7000205e590101800c8f0503c0c0502045c944007818000506b820140f030000b547046cc1e06000141ae08050301e06000ade50082c018000506b8001058030000ab76
  | 7, 5, 9 => 0xb08201406000143ce08051001e060004dc100a07818002b453800100a0781800c0600020180f0307c00cd12c83c0c0002845c100a030000a1e08b8219e0a2281800057040281e060001610e08370280c0002a35c100a07818019502b970100c030000a24747820142f0101800e00041d05e020300181039078180005423800100a1983c0c006
  | 7, 5, 10 => 0x40280406340000ae00040301e06000ad8100a0781a7e0002b821260a030000a247040281e3d001440ae08078940c0002835c100f030000a655bb930100a0781800057041009e02030000ae080503c0daf02811c140f03001fe0508b8289e0600014481178302014060001448e006e03c0c0002835810060001448a506b800100f030000ad76
  | 7, 5, 11 => 0x83020140f030000ae00040288a06028118100f030000aa506b8201e06000141a8474982804060001422e0a078080c0502045ec20801018000506bdc0140f030000a1173a0284e060001422e083a1641e0600015d380805018005102b820e80a2c01800057040080c000283422e000403c0c0002b6da620807818000506bbe4100a030000a247
  | 7, 5, 12 => 0x403c0c00158354ee08db0281e0600015c94080603c0c0002b970100a0781808447b40201406001440ae9c05100040600015c100f030008e2b06bed4100a07818f600704029a20f031ec00e086883c0c0002b1dc00080501800050f3020140f030000bb47041b814450307c00e080503c0c0002bf1c0008053440c4d0030201440010180a047
  | 7, 5, 13 => 0x456c140f030000ae00040080c000283599e0a07818000508b82014270307c000574c8201425030000ae080503c0c0002eddc10930101800058438001002031a0000560402b440f030000ae0805018005102ce5c100c078180005023a54100a078180a047040281e0600016b2e08051d40c0002835c11aa07818000506b820e8020307c00057
  | 7, 5, 14 => 0x4028c858030000ae080503c0c0009835c1406001440a11b23d84100a178080c0070002080020301408c08050bc040600045c108807818000506b928100a078180844747820b20f030000ae00498080c00028458000a03014082408b23c100a2c01800057040281e060001688e080101800ff02835c100f03014080d1f3823700a0781800057
  | 7, 5, 15 => 0x370281e060f80022e08050183e0012105c144e078183e0008b928100a030000a5e7040280d260001482e5c040281e062d001c100a9583c0c05023820180f0300186057830212602030000ae0a07818005115845c00083a818000506b0209e02030000a0d704028b00600014cae080503c0c0502421cb808078183e0006b80138400101800056
  | 7, 6, 0 => 0x2e020180f0301408eae040280c0002891c100a2c0080c0002b820140203014080d7040281e06d48000af280403c0c0002835c9408078183e0006b820159b2c018000570424c14060281048e083a1501e0600015c9408078183e68003820b006003e00a0d72e0201e06000ac1ae0a68818000512045c100a06018005102b820140f0307c012c7
  | 7, 6, 1 => 0x40281e060f80082e0867829a20f03001c0008050180a040f3021a20f030000ad77250201e06000ac1ae083a0280c4702891c105d07818000506b8289e0f030140811783020140f0301408e080503c0c0002d21c0008050940c1f003128100a07818b4007045c41e06000141ae000403c0c00098358100a03000562420b8201459030000a247
  | 7, 6, 2 => 0x500201456030000ae0a078f4000506845c100a2c018000508bb8c100a0101800057000201806001440ac9c0403c0c0002835ce80a01018000508b822bc0a07818000570002014250300056dbb040281e0600015c100a07818002b0a382015ab0781800057040281e06006e80ae0807818002b02035f72080503c0c0002b82014480781800057
  | 7, 6, 3 => 0x4028662f0101800e00041640c000289181074078188e0508b800100a880180005600020b002030000ac00040080c05020358008f050080c8b02b3c4100a0307c002470403c0c0002836e8f6104028b00600015c100a07818004406b970100a12818000570403c0c0002834e4e080503c0c0015905e0c5c0516c0c0002b928800f030000a3f7
  | 7, 6, 4 => 0x403c0c0002ce41af6f0402a200600015c100a030140824983820a00a2783c0c05700020e8062381448c080505c0c00028f9c100a178080c00603970100a030000aa5704029a206000143cf680403c0c0002835c100a1781800051238201e56030000a0d7b0820e80f0311c0afbc040281e0600015cb8930516c0c0002b820140f0301409447
  | 7, 6, 5 => 0x402804066a8000ae0004028b006000158000f1e8000a0d08b23c1402030000a1174783cb606000141ae08056744a0600015de2080503c0c1f003bc4100a078183e47704028ba020300056e003a0080c0002845810660603c0c0002b928800f030000a2474e02014020307c00e08050080c1f23815c109707818000506b8285e02030000a117
  | 7, 6, 6 => 0x4028a8060001448e082a03c040600015c100a078180a04983820145b030000a41707818000506846c8e0805018000512195d3808050080c0015b8201e02030000a6574e020142f0781800e08050080c00028fdc100a2c01800ff02b821a202030000a0d7000284e060001422c000403c0c0022035810520503c0c0002b820140f030000a1c7
  | 7, 6, 7 => 0x40289e58030000ae080503c0c0502521c000a27818a20508b020180f03001b205704028800f0316800e0a07818000508ef5c0008050080c7b0030201e069a0000a0d7740201402030000ae08b81641e0600015c0008050bc0406023020140f1e8008e0570503c0c0002cc822e080501a4c0015891c100a0307c0013123820800f0307c000d7
  | 7, 6, 8 => 0x40281e069300056e5c04018005102835e620a030000a2408b820145407818000570424c1427030000ae000403c0c00028718100a0781834051f3820140f030ac08147053441e060281022e0f03068000506845c100c07818000506b820146407818000570424ce802030000ae083a0280c0502091c140f030000a3e08b8209e590781800057
  | 7, 6, 9 => 0x40180162028901ae08498bc040600015c10930513c0c5102bef0100a078180a0470468c140f0316800e0805018000520cf9c100acd83c0c0002b8280c00028914a1170501800051204508e0807818000506a29c103c078183e0002b82014d1178080c007040281e06021101ae080781800f802835c00080503c7a1f0030201459078180a047
  | 7, 6, 10 => 0xb0820dc0f030001ae8f040289e0f0307dd1e08498080c0002b820140f030000b5274782014060281048e4a040284a0602811c100a078180013c2ba54100a0101800057041b81490030000af310503c0c0002845c106e0503c0c6800382014063d8000a247041b4140f030000ae082c018000520835c140f12818000508b8219e74078188e057
  | 7, 6, 11 => 0x20b20f0301408c087a8280c0002891c100a078183e1a003c60100a030000a2470002014580301408c08df0281e0602811db80807818000506b8201e06001840a0d70403c0c1f340001ae0805018005102905c140f030000aa508b8281e06000142284778820140f0307c08e0004029ec02030158b8740516c0c0002b82014020307c0a047
  | 7, 6, 12 => 0x40281e060d00056e080501800ff02891cb808051580c0002b82b540f030000a1170402804060001610e080503c0c5a00035c0008050cc0406003020ec500503c0c0070503cfa0002846c8f06251001e0600015c10d12c81800051238281e060011c561170403c0c00b10141ae08050bc1e0602811c000807818084406b020140f0300026247
  | 7, 6, 13 => 0x41b814d103000a2e08b80280c0002891c9808050080c0002bc60100a0781800057040281e0602810c4e083703c0c007f835ede08050180005123bcc100a0781800057041d1560f0311c0ae4a499001e0600015c106e05018000520b800106e07818d0006041b88a06000141ae00040280406003018949507818000506b820140f1e8000a047
  | 7, 6, 14 => 0x478281e064581514e0a278080c0002845c000807818b40006b0281e060f80023697830201402030000ae5c0503c0c1f00045c11990503c0c0002b820e8d1078188e0572e0201802030000ae08051501e0602811c100a07818002bb33eec100a1381800057df820140f030000ae08410281e0600145c100a078180a0432b82014d12c01800057
  | 7, 6, 15 => 0x201402030019ac00040280c00029c58106e050bc8a060038219e0a030000a247b08212602030000af61040280c0502091c10402e8080c0002bbe4100a01018000570503c7a000289022e08050940c0002835c109301018000508b82014060281048117041d014270311c0ae0a07818000508dc9c1e06001440a0d08b8001002030000b086
  | 7, 7, 0 => 0x40301e060f8000ae080503c0c1f00215c145d07818000508ba3c1440078183e007041d05e02030000ae08050cc1e0600015c1406000144811ba39b81e06000141a117040180005121041ae000503c0c0009845b34080503c0c0002b8201e060f8001a7c7040281e0602812a4e08e08280c0002891c11c00503c0c0002b928140f0307c00117
  | 7, 7, 1 => 0x40280c000287b04e08370280c1f00091d1e080509c0c0002b820144e0307c0024704244140f0307c00e00040940c000283580008054481e060fb270140f030000a11700020e8270311c0ac0805018005115891c100f030000a1406b8219e0a078188e05747820e802030000ae0a07818002b02045c1058078183e0006b820140f030000ac07
  | 7, 7, 2 => 0x251d0800f030000ae083a03c0c47028f9c100a010180005983821a259078180a047041600c1a000141ae08b824c040600015c140f2b018000508b8201488030000a0d704140140f0307c00e08498281e060004dc10ab050180005123821560f01018000570002804060281022c0807818000520835c105807818002b06b82014060022c0a417
  | 7, 7, 3 => 0x250281e0600016d2e99051001e0600015c100a078180013e1b820180f030000a247041b8140f0307c8ee080503c0cff02811d2e0a07818000508b820e80a2981800057040289c0f0307c00e08051381e060f91dc100a0300330051238281e0600016721170403c0c00770141ae9c040280c0002879c100a078180005e13820140f030ac09667
  | 7, 7, 4 => 0x211006000141ac082c16c0c0002835d1e080503c500002ba701002030000a0d704028ce0f030000ae9e0503c0c0002845c100a01018004215b821260a010180a047045c0140f0301408e08d00281e0600015c00080503c440002b020e80a138180a0470534404060001422e08373441e0600035ede080503c0c05023820ba02030000a0d7
  | 7, 7, 5 => 0x2014900307c00d61041d0040600015c1074050080c0002b820e80a010188e057041d004060001422e00988280c0002cc18000a0781916054536d4100a07818000572e020cc0a0781800e8f04150040600015c1006930000a2406bd9c10590781800057040281e06006600ae08e00281e0602811de20807818000506bd84106e051140c007
  | 7, 7, 6 => 0x403c0c05020501ae08078183ef000035c10930503c0c002238201e060f934000d70433c140f0301408f61040284e0600015c100a030000a242f3820140f030000bc47498281e3d0001422e000402a5606028118100a030008e0520b8201427030000a117000281e060026822c0a0603c0c0002845d1e080514c0c0002b820140f1e8000a0d7
  | 7, 7, 7 => 0x106707818000560403c0d26000141ae000424c0406028118100a078183e0059b9701406001440a117
  | 8, 0, 0 => 0x201e060d0000a0d7040281e5b030000a0d8001281440078180005704028800f03000a20580002015b3078180005700020140f030000a3e700000100a27818a205650170100a078180005800020140f030000b32700022c00a078180005700000100a13818000560023c100a0101800057040281e060d0000a0d8000001074010180005600020142f0101800057041b8140f2281800058
  | 8, 0, 1 => 0x47820140f2b0180005800020140f030008e2b700020140f030000a84700584100a0101800057000201402030000a117000201e5b030000a0d70000094400781800056004c4100a078180005700020140f12818000570002014060001448a570424c140f03000c205878820140f0307c00058040281e060001448418004c4100a030000a24725020140f03001420580002014d1078180a047
  | 8, 0, 2 => 0x47820140f030000a8a800020dc0f030000a0d700022e20a078180005700000100a078180013600128100a078183e00700170100a07818002b7000201e06001440a0d700020144f010180005700170100a078183e007041b8140f030000a0d825020140f030008e0584e020140f0101800058040281e06001440a0d80002015aa07818000572e020140f030008e0584c928100a0781800058
  | 8, 0, 3 => 0x140f1e8000a1160023c140f2d81800057000212e0a078180005700020140f030000b397040281e060022c0a0d804028800f030008e05825020140f030000a048005a0100a078180005700020140f2b0180005700000100a010180a0462e020140f030000a04800270100a078180005725170100a078180005800020140f030005604700128100a07818002b700020145d0781800057
  | 8, 0, 4 => 0x41b8140f030000a24800020140f0307cd000700584106e0503c0c00700000100c078180005604028800f030000a048040281e06000141aa78000201406005880a247040281e060011c0a0d800020140f030000a8a7040289c0f0307c0005800170100a03000a205700020140c0781800057000201e060022c0a0d7000201440078183e007000281e0600014236470002014d10101800057
  | 8, 0, 5 => 0x25020140f030000a0d800000100a07818b400678a3c100a078180005800000100f0307c000d62e020140f030000a0d80424c140f2d818000582e020140f03001b205804029a20f030000b39800020140f03000560d700020dc0a2281800057000201e06000141aa77b402014d10781800058000201e060011c0a0d700020140f03002c405700020140f0307c000d700000100a0781808446
  | 8, 0, 6 => 0x20145d010180005704028800f030000a0d8041d0140f2d818000580424cdc0a078180005800020140f030000a41700000100a128180005600020140f030000a147000201e0600014080d70424c140f03000a205800128100f030000a0d7001b8140f030000a117000201406000144841700170100f030000a0d700000100f03000560d6000281e06001440a117040281e0600014080d8
  | 8, 0, 7 => 0x20140f030005624700020140f030000a1370424c140f030011605825020140f0307c0005800020140f0307c0024700020140f034980005700020140f030140814700020140f0307de000700020140f0307c9a00700020800f030000a0d72e020140f0307c00058000201406930000a247003c4100a078180005700270100a0101800057041b8140f030021605800020dc0a6883c0c007
  | 8, 0, 8 => 0x281e06000142369700170140f030000a11700000140f03000561160424c140f030008e05800020140f030000b66700000140f0307c0011647820dc0a078180005800020145b030000a24700020140f030680005725020140f030000a248000281e060011c0a117041d0dc0a078180005800020140f030000b6472e020140f030000a24800000100a078f40005625020140f030000a3f8
  | 8, 0, 9 => 0x5023c100a078180005800020b00f030000a0d700020140f030000a8572e021260a07818000580023c14400781800057000201406001440a24704028800f030000a24800021260a07818002b7000281e060001408117b0820140f03000a205883170100a078180005800128140f030000a117040281e06001440a118041b8140f010180005800021260a078183e00704028b00f030000a0d8
  | 8, 0, 10 => 0x45c0dc0a0781800058000201e060f8000a0d7b7820dc0a0781800058000201402030008405700020144e078180005704325260a078180005800020140f2d8180a04700020a00a07818000570424c140f030000a048040281e060f8000a0d800020140f030140966725021260a07818000584c820e80a078180005800020dc0a030000a24700021220a078180005783128100a0781800058
  | 8, 0, 11 => 0x23c100a078183e00700280100a07818000570424c14400781800058000201e0600014480d74a820140f030000a0d82e020e80a07818000580002014060022c0a2470433cdc0a078180005800020e80a07818002b700020140f03014096c700020e80a078183e00700020140f0316800057041b8144f0781800058040289c4f0781800058040281e0600014480d84ca3c100a0781800058
  | 8, 0, 12 => 0x2523c100a078180005800020140f010183e007b0820140f030008e0580000010820503c0c006040289cd10781800058040281e060011c0a1182e23c100a0781800058000281e06000141a11750020144f078180005804324e80a078180005800254100f030000a0d704029a20f03000a20580023c100a07818002b700020dc0a078180a04725020e80a078180005800000100a030000a416
  | 8, 0, 13 => 0x20145b010180005700000100a030005624600021260f030000a0d725020140f0101800058041d014400781800058040281e060f8000a248040281e06000141ab7800000100a0307c0024600584100a078183e00700020140f0307c001172e020140f010180005800020140f01018002b7000001e06000141a1160424c140f030000a0d800264100a07818000570002014060011c0a247
  | 8, 0, 14 => 0xb7928100a0781800058000281e060f8000a117041d0140f030000a0d8000219e0a078183e0072e020144f078180005800020144f07818002b700020140f030000b69700020144f078183e007000201406000140824700128100a030000a247b0820140f030000a048040281e060001408118000201e06000141ab7700000100a078183e476000201402660180005700170100a030000a247
  | 8, 0, 15 => 0x20800f010180005700000100a0781856046000281e06000144811747820140f030000a0d80424c140f0307c0005800020dc0a010180005700020e80f030000a0d704324144f078180005804029a20f030008e05800000100a078183e046000201458030000a0d725020144f078180005800020140203000a205704028800f010180005800020140f228180005700021920a0781800057
  | 8, 1, 0 => 0x2502014d1078180005804028804f078180005800020140f030000a1e7000201e06000141a6572e02014d10781800058040281e02030000a0d800000100a07818f20060424c140f030000a2480023c100f030000a0d700128100a078180a0470002014d1078183e007000001058030000a0d6040281e06000141a65800170100a078180a0470002015000781800057000201440030000a247
  | 8, 1, 1 => 0x201440078180a04700000100600014480d60024c140f030000a11700584100f030000a0d7040281e06003fc0a0d8000201e06000141a1170424c140f030000b08800020140f031a000057041d0140f0307c00058040281e06000144930800020140600014480d7000201e02030000a0d70002014020300116057b0820140f030000a0d804029a20f030000a048040281e06000141a118
  | 8, 1, 2 => 0x100a1783c0c00600020140f03014080d7040281e020307c0005847820140f030000a24825020140f128180005800000100a010183e0062e020140f030000a848000209e0f030000a0d70002014d103000a2057000201e06003fc0a0d7000201402030008e057041d0140f030000a24847820140f0307c0005883021260a0781800058040289e0f030000a0d800020142f078080c007
  | 8, 1, 3 => 0x23c140f030000a117b0820140f030000a248040281e0600014481180424ce80a078180005800020140f0307c8e05704029a20f03001c2058000201402030000a04700000100f03014080d6000011e0a078191605600128100a010180005704029a20f030000a0d80002014060f8000a247001d0140f030000a11700170100a010180005700000100a01018002b60002014580781800057
  | 8, 1, 4 => 0x201402030000a1e700254100a078180005700021000a0781800057000201440010180005700000100a2281800056000281e02030000a1170433c140f0307c00058b4170100a078180005847821260a078180005800021000a030000a24700020140f031340005700000100a07818f6006003a0100a0781800057040289e0f0307c0005800020140f030000a3f700021a20f030000a0d7
  | 8, 1, 5 => 0x289e0f030000a11700418100a078180005700170100c0781800057000201402030000a0d700021260a030000a24700021260f010180005700020140f0301408247b0821260a07818000580424c140f030000a11800020140f030000b0872e020140c0781800058000001040010180005600000140600014481160424c140f0101800058041d0140f138180005800020140f0307c0a047
  | 8, 1, 6 => 0x40285e0f0101800058041d0140f030000a11800000100a178080c006478201454078180005800000140f0301408116041d0140f010180005800020140600014493070424c144f078180005800020140f030000ab7700170140f2d81800057045c1260a0781800058000001002030000a0d604029a20f030000a248003e4100a078180005747820e80a078180005800000100a030000a1e6
  | 8, 1, 7 => 0x3c4100a078183e0070002014020307c000570023c100a030000a2470424c14d1078180005800128100a1281800057041b8140f030000a85800020144f07818a205700020e80a078188e057000201459078180005700021260a078180a04700020140f138180005700029a20f030000a11747820140f010180005800020e80a030000a24700020e80f0101800057b0820e80a0781800058
  | 8, 1, 8 => 0x201406000144811700020e80a078180a0470424d740a078180005800020140f0307c0013747820144f07818000580002014540781800057000201402030000a247b0820140f01018000580433ce80a0781800058040281e02030000a118000001074078188e056041b8140f03000a205800020142f0781800057000001059078180005600000100a2c01800056041d0144f0781800058
  | 8, 1, 9 => 0x20e80a1381800057005bc100a07818000574782014d1078180005800020140f03001fe05700020144f030000a24700020140f2d8183e00700021a2590781800057b0820144f0781800058040289e0f030000a118000001402030000a1160023c100a078180a04700020140f031ec00057041d014d1078180005804029a2590781800058041d1560a078180005800584100a030000a247
  | 8, 1, 10 => 0x20dc0a078183e00700020144e078183e00700020140f03000a22b7000281e060001423747000001093010180005600000100a0301408246041b8140f030008e058000219e0a078180005704029a20f010180005800584100a078180a04700020140f0301408117041d0140f030000a3e8000201512078180005700021260a010180005700020140f010180a04700022e00a0781800057
  | 8, 1, 11 => 0x40289ed10781800058041b8140f030000a048045c014d1078180005825020dc0a078180005800020e80a01018000572e020dc0a078180005825020140f03000a205800020144f078180a04700000b80a2d818000560002014d1030000a2472e020140f03000a2058
  | 9, 0, 0 => 0x40281e060001448e080503c0c1f00015c000807818000506b020140f030000a0d704028800f030000ae080503c0c0002811c94080503c0c0002b970100a078180005700020140f0300056c00040281e060f8018100a07818004702b820140f0300116057041b8140f030000ae080503c0c0028815c100a0796c0c0002b800100a0101800056
  | 9, 0, 1 => 0x8053441e0600015c00080503c0c05023020144f07818000570002014060001448d61040281e0600015c100a07818000508b820140f010180005747820140f030000ae083a0281e0600015c10930503c0c0002b800140f030000a116
  | 10, 0, 0 => 0x100a0781800056
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc387ffc30c31f00000f0fc0fc1cab288ac828820033cff0a3cf3cfffffff0a3cf3cfffc380ffc30c30000000000000000cc300f5c30c300
  | 0, 1 => 0xfc3f0ffc30ffe0cc300003c73cff00077000003cfffff88ffc38c300fc3f70a0000000fff88fffffc30000c77003c73cfffffff0a0080000
  | 0, 2 => 0xfc3f7ffc30ffffcc377f5c30fffffc3800a3c73cff33c880a3cf000010c77023c73cffff388ffc38c30000000f5ff7fffffff880a0083cff
  | 0, 3 => 0xef388fdc38c30003c7f003cf3cffcc300f5c30c30000077003c73cff03c78003cf3ce0cc377f5c30fffffff88ffc38c300fff88ffc38c300
  | 0, 4 => 0xfc380ffc30c300ef3fffdc38fffffc3f0ffc30c30003c0f003cf001ffc387ffc30c31f00000f0fc7fc1ffc3f00a3c7001f00000f0fc0fc1c
  | 0, 5 => 0xff388ffc38c30000000f0fc0fc1cfc387ffc30c300cff0ff5fffc31f54d77537d77dff00000f0fc0fcfffffff0a3cf3cff00000f0fc7fcff
  | 0, 6 => 0xecf87fdff7c31fab288ac8288200cc307f5c30c31ffc3f0ffc30ffffff388ffc38c300cc377f5c30c300ef388083cf3cfffc3f7ffc30ffff
  | 0, 7 => 0x3cff00077000003cff00000f5ff7ffffff388ffc38c30000000000000000cc300f5c30c300fff88fffffc31f00077003c73cff
  | 0, 8 => 0xcc300f5c30c300ef388fdc38c300fc380ffc30c3002308808008000000000f5ff0ff1ccc300f5c30c30003c08003cf0000fff880a0080000
  | 0, 9 => 0xfc3f0ffc30ffe0ff3f8ffc38ffe0ec380fdc30c300fffffffc38c300ff3880a0080000ffffffffffc300ef388fdc38c300fc3f7ffc30ffff
  | 0, 10 => 0xfff88ffc38c300fc3f0ffc30c300fc3f7ffc30c300fff88ffc38c300fc3f0ffc30c300fff88ffc38c300cc300f5c30c300fff88ffc38c300
  | 0, 11 => 0xcc300f5c30c30003c0f003cf0000fc380ffc30c300fffffffc38ffe0fc3f00a0000000ef388fdc38c300ff388ffc38c300fc3f7ffc30ffff
  | 0, 12 => 0xfff88ffc38c300fff88ffc38c30000077000000000fc3f7ffc30ffff0000000000000033c880a0080000cc300f5c30c300ff388ffc38c300
  | 0, 13 => 0x77000000000fff88fffffc300fff88ffc38c300fff88ffc38c300ff388ffc38c300fffffffc38c300ff388ffc38c300ef388fdc38c300
  | 0, 14 => 0xef388fdc38c300fff88ffc38c300fc3f7ffc30ffe0fff88fffffc30088200a4820820000070000003ce003c0f003cf3cffdc370f7c30ffe0
  | 0, 15 => 0x77000003cff10c77023c73cff00000f5ff0fffc00000000000000ef388fdc38c30003c0f003cf001fef388ac8288200fff88ffc38c300
  | 1, 0 => 0xfff88fffffc30003c08003cf000000077000003cff00000003c7001ffc3f0ffc30ffe0fff88ae828820003c08003cf0000fff8ffffffc31f
  | 1, 1 => 0xfffffffc38c300ab288ac828820003c7f003cf3cffef388fdc38c300cc30000000000000000003c73cffccf77f5ff7fffffc3f0ffc30ffe0
  | 1, 2 => 0xfff88fffffc300fff88ffc38c300fffff0a0083cfffc380ffc30c300ffff8fffffffe000000f5ff7ff1cffff8ffc38ffe0fc380ffc30c300
  | 1, 3 => 0x77000003cfffff88fffffffe000000f0fc0fc1cfffffffc38c30003c08003cf0000ab288fdc38c300ffffffffffc300abe88ac8288200
  | 1, 4 => 0x77003c73cff0000000000000000000f0fc0fc1f10c77023c73cfffc3f7ffc30ffe0cc300f5c30c300fffffffc38ffe0
  | 1, 5 => 0xfff88ffc38c300fffff0a0080000ff3f8ffc38ffe033cf80a3cf3ce0fff880a008000003c08003cf0000cc300f5c30c300fcff7ffc30ffe0
  | 1, 6 => 0x70000003ce003c7f003cf001ffc3f0ffc30fffffff88ffc38c30000c07003c7001f00000f5ff7ff1c03c08003cf001f33cff0a3cf0000
  | 1, 7 => 0x77003c73cff00000f0fc7fc1cfff88ffc38c30003c08003cf0000fc380ffc30c300ffff80a008000003c7f003cf3cfffff8ffffffc31f
  | 1, 8 => 0xc77003c73cfffffff0a00f00e300077003c73cff00000f5ff7ffffcc300f5c30c300fffff0a00f000300000f0fc0fc1c00c77003c73cff
  | 1, 9 => 0xfff88fffffc30000007003c7001f03008000080000fc3800a0000000fc3f7ffc30fffffff88ffc38c300ffff8fffffffe000070000003ce0
  | 1, 10 => 0x70000003ce0fc380ffc30c300ef388fdc38c30000c77003c73cffff388ffc38c30000000f5ff0ff1cff3f8ffc38ffe0fff8ffffffc31f
  | 1, 11 => 0xfffff0f03f03e3ab288fdc38c30000c77003c73cfffffff0a008000000077000003ce054d77023c73cffcc300f5c30c300fff88fffffc31f
  | 1, 12 => 0xfff88ffc38c300cc30000000000000000f0fc7fcffdcf00f7ff7c300fffffffc38c300fc380ffc30c300cc300f5c30c300fffff0a0083ce0
  | 1, 13 => 0xf0fc7fcffcc377f5c30ffff03c08000080000ccf07f5ff7c31fef388fdc38c30000000f0fc7fcfffff88ae8288200fffffffc38c300
  | 1, 14 => 0xffff8ffc38c300fc380ffc30c300fff8ffffffc300fff88ffc38c300fffffffc38c300cc370f5c30ffe0fffffffc38c300ef388080080000
  | 1, 15 => 0xab2ffac828beff00000000000000cff08f5fffc30000077000000000fffff0a008000000077003c73cfffffffffc38c300cc300f5c30c300
  | 2, 0 => 0x54d77537d77dffffffffffffffe00000000000000000077003c73cfffffffffc38c300fc380ffc30fffffcff7ffff7fffffc380ffc30c300
  | 2, 1 => 0xdcf77f7c30c300fff88fffffc31fef388ac828820000000f0fc7fcffcc300f5c30c300ef388fdc38c30000000f0fc7fc1f0000700000001f
  | 2, 2 => 0xcc300f5ff7c31f00000f5ff7ffff00000f5ff7fffcffff8ffc38ffe0fc3f0ffc30fffffc3f0ffc30c300fffff0f03f03e3fc3f0ffc30c300
  | 2, 3 => 0x3c7001f10c77023c73cfffc3f7ffc30ffffcc377f5c30ffff00077003c73cffffff8ffc38ffe0fff88ffc38c300fffff0a3cf0000
  | 2, 4 => 0xff388ae8288200cff0ff5fffc31f00077000003ce0ffffffffffc30000077000003cffcc300f5c30ffe0fff88ffffffffffc3f7ffc30ffff
  | 2, 5 => 0x77000003cffab288ac8288200cc37700000000000000003c73cfffffffffc38ffe0bbe88ae828820000007000000000fffffffc38ffff
  | 2, 6 => 0xffff8ffc38ffe0fffff0a00800e300000f0fc7fc1cef3fffdc38ffff00000003c73cff03c0f003cf001ffffff0a3cf001f03c0f000080000
  | 2, 7 => 0xcc300f5c30ffff00000000000000ffff80a0080000cc377000003cff00000f5ff0ff1c00000f5ff7ffff00c07003c7001ffff88fffffc300
  | 2, 8 => 0xc77003c73cff0000700000001f54d77537d77dff330f80a0083ce0ff388ffc38c300ff388ffc38c30000000f0fc0fcff00c77003c73cff
  | 2, 9 => 0x3c08003cf000003c7f003cf000000000f5ff0fffcffff8ffc38c300fff880a008000000000f0fc0fcff00000f5ff7ffff33cff0a0083ce0
  | 2, 10 => 0x3c0f003cf000003c0f003cf0000fc3f70a0003cff00077000003cff00077003c73cff33c880a3cf000000000f0fc7fc1ffff88ffc38c300
  | 2, 11 => 0x3cffffff8ffc38c30000077000003ce0fffff0a0080000ffff8ffc38ffe0ff388ffc38c30000007000003cff03c0f003cf001f
  | 2, 12 => 0xfffffffc38c300300f00a0003ce0fffff0a3cf001f00000f5c30ffe0fffffffc38c300abe8facbef821ffffffae8288200ffff8fffffc300
  | 2, 13 => 0xffffffffffc300ffffffffffc300cff0f00008000033cff0a0080000abe88acbef8200a82f0ac820bee000000f5ff7c300fffffffc38ffe0
  | 2, 14 => 0xcc370f5c30ffe0fff88ffc38c30000000003c7000000000f5c30c300fffffffc38ffe000000f5ff7c300fff88fffffc300ffff8fffffffe0
  | 2, 15 => 0xfffff0a3cf000000000000003cffff3f8ffc38c30000000f5c30c300fc3f0ffff7ffff00c00003c7000010c77020000000fff88ffc38c300
  | 3, 0 => 0xffffffffffc300ab28fac828821f10c00023c70000ffff8fffffc3000300800008000003c7f000080000ab288acbefbefffffffffc38c300
  | 3, 1 => 0xfffff0a0083cffffff8fffffffe0fffffae828beffab2ffac828befffffff0a008001fff3f8ffc38ffe000000f5c30c300fffffffc38ffff
  | 3, 2 => 0xcff0ff5c38c300ff3f8ffc38c300ab2f8ac828bee000000003c700000000700000001ffffffffc38c300ab288acbef821fbb2f8ae828bee0
  | 3, 3 => 0xf5ff7ffe000000003c73cffff3f8ffc38c300fc3f00a0000000ff3ffffc38fffffffffffc38c300fff88fffffc300abe88acbef8200
  | 3, 4 => 0xff3f8ffc38c300ff3f8ffc38c300fff880a3cf0000cff08f5fffc300fff88fffffc300ff3f8ffc38ffe0ffffffffffffe0ffff8fffffffe0
  | 3, 5 => 0xbbe88aebef82000007000000000003c0f000080000fffffffc38ffe0fc3f0ffff7ffe0fc3f0ffc30ffe0cc300f5ff7c300fc3f0ffc30ffe0
  | 3, 6 => 0x3c73cffffff8fffffffe0fffffffc38c3000000000000001ffc3f0ffc30ffe0fff88fffffc30000000003c7001ffc3f00a0003ce0
  | 3, 7 => 0xfffff0a0083cffffffffffffc30000000f5c30ffe0fffff0a0083ce0fffffffc38c300ab288ac828beffffffffffffffe0ffff8fffffc300
  | 3, 8 => 0x3c08003cf000010070020003ce000000003c7001ffff8f0a0080000ffff8fffffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf000fff104109ff2844f0fc0fc1cab299ac8698625328dd3f34d34b5ffd66c0692695af0000ff1041080f2844c02002010cd722c0cb2cb4a
  | 0, 1 => 0xf03f0ff104ffe0cd722ff14d14a5003ff00000ef7fffc00ff3041080f03ffc00002010ffc00fffff10800df6600eb2eb5afffffc02002010
  | 0, 2 => 0xf03fdff104fff5cd4ddc0cb22435f0000c0cfbcf6f328003f34d108010844133043090f2099ff14d14a5000003fdffdfefffc00c0200cf6f
  | 0, 3 => 0xef7bbeccfbcf6f0ffff00efbef7fcd7bbc0cfbcf6f003ff00cfbef7f0fff000efbef60cd7ffc0cb2ef7ffba99ffb6d96a5f2800ff3041080
  | 0, 4 => 0xf0320ff104dbc0ef444eccfb2010f03f0ff10430800fc0f00efb001ff000dff1041095f2844f0ffbfc1ff03f0c0cfb200ff2bfff0fc0ff7f
  | 0, 5 => 0xfb299ff96d96a5ffc46f0ff2fc1ef000fff1041090c2b2dc0249cb5554d665379679daf2844f0fc0ff7fffc44d33043090f2844fffcdfcbd
  | 0, 6 => 0xe0bb4ec200cf70ab3bbac869cf6fcd72fc0cb2cb5ff03f0ff104ffefff7bbffdffdfefcd7ffc0cb2eb5aef7bbd31041080f00ddff10434b5
  | 0, 7 => 0xcf6f000dd000002435f2844fffffffffff400ffdff1080002992c0498625cd7bbc0cb2cf6fffc00fffff108f0d7ff00cfbef7f
  | 0, 8 => 0xcd400c0cb20000ef7b0eccfbcf60f0290ff10496a0220992c0490425f2844fcffbff7fc0000c000000000fc0000efb0000ffc00c02000000
  | 0, 9 => 0xfd7f2ffdb6ffeaff7fbffdffffefe03b0ec000cf60fffffffb6db6b5fb299c00000000ffffffffff3090ef7bbeccfb8625f03f6ff104fffa
  | 0, 10 => 0xffc00fffb61080f03f0c0000eb40f03ffff1043090ffc00c0eb20000f03f0ff104fbc0fff22ff304dbc0c0320c0000cb40fff22c0eb2cb4a
  | 0, 11 => 0xc9000c082000000fc0f00efb0010fd722ffdb6dbcafffffff304fff0f03f0c00002000eb3b9ec869cf65fb000ff96d1080f03ffff104ffff
  | 0, 12 => 0xffc00ffb6d1080ffe99ffb6d96a5003ff000002010fd7ffffdb6ffff0029900869862532800002000000cd720c0cb2cb40ff722ffdffdbca
  | 0, 13 => 0xdd000002010ffe99fffff96a5fff20c0200cb40fff22ff3041080fb200ff96d9280ffffffffb6fbdafb3b9ff96ddfe5ef400eccfb0000
  | 0, 14 => 0xef7bbec869cf65fffbbecefbcf6ff03ffff104fff0fff22fffffdbca8932280820cb4a003f200000ef6a0fc0f00efbcf7fdd762d3db6fbca
  | 0, 15 => 0x44000002010109661330479daf2844fffc4fffc003bb00000cf6fef699eccfb86250ff2f00efbcb5fef7bbec8698625ffe99ecefb8625
  | 1, 0 => 0xffc02fffff108a0fc0200efb000a0016600000695a0000000cfb000ff03fbff104ffefffe99eca6986250ff2200efbcb4affc0ffffff109f
  | 1, 1 => 0xfffffc0eb2eb5aaf69baccfb862f0fd6f00efb695feb3bbec869cf6fcd722c00000000000003f14d14a5cdf66c0eb2eb5af03f2ff104ffea
  | 1, 2 => 0xfff20fffffdbc0ffe99fffff96a5fffffc0200ef7ff0320ff1041080ffff0fffffffe0f2844ffffffc9cffff0ff304ffe0f03b0ff104dfe0
  | 1, 3 => 0xd7ff00cb2ef7fffc00fffffdfe0f2b66f0fc0ff5efffffff30430900fc0900efb0005ab299accfbcf6ffffffffffffbdaafe99aca698625
  | 1, 4 => 0x32200000cb4a001661310479da0d40200cb2000af2844f0fc0fc1f14c4613796309af03ffff104fffacd722c0cb20000ffffffffb6fffa
  | 1, 5 => 0xfff22fffb6dbcafffffc0eb2201aff7f0ffdffffe0328d03f34d34a0fff22c020000000fe9900efb8625c0320ff104dbc0f0bf4ff304fff0
  | 1, 6 => 0x3f000000ef600ffff00efb201ff03f0ff104ffe5ffc00fffff108000804002000010f2844fffffffde0fc0000efb000f328dd3f34d3090
  | 1, 7 => 0x3ff3f14dfffff2844f0ffbfc1cffc00ecefb00000fc0b00efb000ff0299ff10496a5ffff0c020020000fcdf00efb243fffc06fffff109a
  | 1, 8 => 0x4fff00692ef7f0d7bb0f00d00a1003ff00492ef7f003223fdffdfefcd400c000000000d7bb0003b0003ffc44f0ff2fc1c04d6600692695a
  | 1, 9 => 0xfffbbfffffdfef0000f00cfb001f0b299008698625f0000c00000000f03f4ff104fff0fffb9eca69cf65ffff2fffffffea003fb00000ef6f
  | 1, 10 => 0x3f900000ef65f0000ff104dbc0eb299ec869862500bff00200ef7fff699ffdff96a5f2844f0ff2ff5efb3f9ff96dffe5ffc04fffff1090
  | 1, 11 => 0x3b90f00d03e1ab299bf96d96a504c4600692201afffffc0200eb5a003ff00000ef7054d66533043090cd722c0000cb40ffc00fffff108a
  | 1, 12 => 0xfffbbffb6ddfe5cd722c0000cb4af2844fffcdffffddf22d3fb6dbcafffffc02002010f0322ff104dbcac9320c0820cb40fffffc0200ef70
  | 1, 13 => 0xf2844ffffffcbfc03ffc0000ef7f0fc00002000000cdf26c0eb2cb5aef7b9eccfbcf65f2844f3fc4fc9cfffbbeca698625fffffc0200eb50
  | 1, 14 => 0xffff0ff3043080fd722c0cb2cb4affc0ffffff1090fffbbfffffdfefffffffffb63090cd7f2c0cb2ef6afffffecefbef7fef7bbc00000000
  | 1, 15 => 0xab3ffac869ef7ff2b66c02002010cff22c0efbcb4a003ff00000eb5afffffc0200ef7f00044131043090fffffc0eb22010c0322c0000cb4a
  | 2, 0 => 0x509645330479d0fffffffffffff0ffc46c020020100016600492695af28ddff3043090f0000ff104dfeff0844ff3043090fd400ffdb61080
  | 2, 1 => 0xddf66c0eb2eb5affc00fffff1085ef7bbec869cf6ff2844f0ffbff7fcd600c0cb28200ef699ec8698625f2844f0fc9fc1d0000f00000001f
  | 2, 2 => 0xcd722c0cfbcb4f000003f14ddfe5f2844ffffffffcf2bf0ff304ffe0f03f0ff104ffeafd7f2c0cb2eb4a0d4990f03f00a1f03f0ff104b6a0
  | 2, 3 => 0xd40200cfb000f14d661379679daf0166ff10479dacd766c0cb2eb5a000dd3f14d34b5ffff0fffb6ffe0ffe99eca698625fffffc0efb2010
  | 2, 4 => 0xfb299ec8698625cff2fc0efbcb5f003ff00000ef7affc44fffff3090000dd00000ef7fcd722ffdb6dfeaffc00fffff14a5f03fdff104ffff
  | 2, 5 => 0x3fd00000ef75af699accfb8625cd7ffc0000201000000131041080f2bfdff304fff0bba99aca6986250000f000000010fffffff304ffff
  | 2, 6 => 0xffff2ff304ffe00d7bb000000363f2844fffcdfc9cef7ffeccfbef7f0000000cfbcf6f0280d002490015fffffc0efb201f0fc0f002000010
  | 2, 7 => 0xcd722c0cb2cf6f0d40000cb20000ffff2c02002000cd7ffc0000ef7ff2844fffc4fc9c000003fdff14a504c0600692001affc00fffffdbca
  | 2, 8 => 0x8440020020100000d00000001554c44537963090320d93f14d34a5ff400ff1041080fb320ff96ddbc0f2844f0fc0fc3d0096600200695a
  | 2, 9 => 0xfc0200efb00000ffff00efb2010f2844ffff6fffeffff2c0eb2eb4afff20c02000000f2844f0fc0fd5e0d4023fdffdfef328dd3f30434b0
  | 2, 10 => 0xfc0f00efb001a0fc0f00efb0015f03ffc0000ef7f000df00000243f003ff00049ef7f328993f34d14a5f2844f0fd2fc1effc00c02000000
  | 2, 11 => 0x494affff0c0eb2eb40003ff00000ef75fffffc0eb22010ffff2fffb6ffeafb290ff96d96a00000f00000cf7f0fc0d00efb0015
  | 2, 12 => 0xfffffffb6d3090300d03f10434a0fffffc0692201a000003f104dfe0fffffec200ef70afe9facefb863ffffffeca69a635ffff0fffff3080
  | 2, 13 => 0xffffffffffb6b5ffffffffffffffcff2fc02000010328dd002002010afc00acefb0000a03f0ac000ef60000003fdff1080fffffffb6dfff5
  | 2, 14 => 0xc03f0c0000ef60ffe99ff30496a0000003f14d10800000000cb2cb4affffffffffffff000003fdffdbcafff22fffff1080ffff9fffffffe5
  | 2, 15 => 0xfffffff34d309000000000000425ff7fbeccfbef6f000003f1041080f03f0ff14dffe504c0000692000010844002002010ffe99c0eb28200
  | 3, 0 => 0xfffffffffffbd0ab29fac869863f10800133041080ffff2ffffffbca0f40b00cfb000f0ffff002002010ab299bf96d96a5fffffeca69ef75
  | 3, 1 => 0xfffffc02002435f2bf0ff34dffe0fffffeca69ef7fab2ddac869a635fffffc0200201fff7fbff104ffe0000002ccfbcf6ffffffc0eb2ef7f
  | 3, 2 => 0xcff2fc0eb2cb5afb3f9ff96d3080ab3f9ac869ef650000000cfb00000000600000001afffffff304b6b0ab299accfb862fbb2d9bf96db6a5
  | 3, 3 => 0x3fdffdfe0000003fdff14affb3f9ff96db6a5fd7f2c00002000fb3ffff96dfffffffffecefb2010fffb0fffffdfe0afe99acefb8625
  | 3, 4 => 0xfb3f9ec869ef65fb3f9c0820eb40ffc00c0efb0000cfc00c0efb0000fffb9fffffdfe5ff7f9ffdffffe5fffffffffffffaffffbfffffffef
  | 3, 5 => 0xbba99bfb6d96a5003f00000020000fc0f00eb2001affffffffb6fff0f03f0ffdffffe0fd7f0ffdb6ffe0cd722ffdffdbcaf03f0ffdb6ffea
  | 3, 6 => 0x3f14ddfefffff2fffffffe0fffffecefba6350000000000000ffd7f2ff104ffe0fffbbfffff10800000000492000af03f0c0000ef60
  | 3, 7 => 0xfffffc0200695affcddfffff3090000003fdb6dfeafffffff30434b0fffffff304fbd0ab299ac869cf6ffffffffffffff5ffff0ffffffbc0
  | 3, 8 => 0x28000024900001004013104308000000000490005ffc0fc02000010ffcd0fffff34a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 453 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 453 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 453 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 453 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 166
  | 6 => 2650
  | 7 => 4414
  | 8 => 886
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6d7ea909
  | 5, 0 => 0x6b24c47a689cac1167d599cc67cec6b75ff534725c930bcd5bbabaaf5bb9e9785b2db0585aea0eea59d88f8158b731d3555f4fe45459d1d6510c200d50c56b3c4e4b787d4dc3b24249aa8d6e49316fc246413de44429e83241d9d9533fca0b043f21cab43b08a5173968f542372214343632f66a341cd9e7330ced7531fbd7b531a0e3be2e502f7e2e34c39f2da550bb2d5418032c48d1f82c11661f2b9b48ae2a16e5f929fb499c25e0dc2e24beabe32299ab13222f83ea210c7d971d34ae1e1d2065b41a2ddac51823dcc212f52ede12b77a9e0fc627240edeb9de0ced71a90caa0af60ca629d00a900d4d0915b2ce0748277a0651972805072df503b149e5
  | 5, 1 => 0xcec442f3cd419aeecc44275ec94bc8e4c8c96ce9c72ee432c3427aedc2af65b4c1c1cb1fc0d899e5c0d6420ac08bf613bfd6bb3ebec1b91ebd3264ceb96b7c58b9142c06b84f6250b74e0865b4c164cbb14146b6afb26f91aea52231ae2598adad2c781aaa313f1ba934ddd7a1be101ca18775cf9fa14d2a9ddf94719d4f07409b550b4099b3767095e0aaab94dbd84192e0a8028f69973d8dc13bcb8bf852ec8636a51385d4e25985b8e4ed8536852d852f1b91843b58d1832068aa81542e8e7eb3391a7e9587187ab7676e77e6e17077cae40477411aa8770b8b6b753f514f74c3abee72be3c5c7272ad6c71c93ada718f8e7d7026a9d66efe57fb6e1cbf66
  | 5, 2 => 0xfeeb5f5dfdbf4e70fdbf37a5fd8cc9c7fa3cb9e9fa383312f8cdff31f66937b9f5235458f37602f4f2d8957ef0b10dd1efd136bcef3e6b5aed8ba007eb5c61b7ead618f6ea65667fea4f8be4e8b70533e7b835ace6fdd02ce6c69c68e5d02e1ee51a75ede3b205e3e0a9682ce043d634dec13bb7dda94654dd6e60cedca227f4dc10782ed84f83fdd7c33ee5d38ac6c4d343c171cfbb456b
  | 6, 0 => 0x5892e4205741486054121880536c2b3051dd9140517943304ebf1f004e694b904b3f360048b444a047611410439f6680438431604344a0d0427a6c403e6a9b203e4401103b29d2803ac956c038a9b9f03617ec503574bdf0354958f032dfc02031fd4a2031125ad02ff013e02faa7f602e33b4e02cc8ef102c37b8f02b047a502975300028cf57e028022020268a9160253e478024d4adc0248c40501f0955901e2f1b301df233601d9027701ca426801b75b1701b2f16c018bab2a018436b801603c000141658c010d1cf3010711f000c617f700bf6a5600b9f930009d439a0084a582007d55570076d8fb0069dbc4005a539100413ecf001751a3000e4b80
  | 6, 1 => 0xb62f5d70b28a23b0b1384960b0d3fb50af351010af12bc10aeee6700ad005340aad04bf0a97be8c0a92684f0a84782c0a7f31ce0a7419750a55804b0a3693e80a28b54509feeb7e09f8172b09ef0df109dabd2409b4fa0109afb220099386160976054d094f36f10946e482093fdaab0918cc56091715c8090c8e4908f42f8e08f0e25908b6203a08afdb59087d06d00871501e08621779084f98e108326ac2081fbb6f07e3dd5e07d16ba107b59a0407ac866807a3c38f07947bff07467fef0739fda00722a087071671790706ec31070010d306eabaa906da31e506c4ba1b06b6f09906b470c406a3543f06937863063451f005e8998305ca190c058a5bd5
  | 6, 2 => 0x111ec11511010d5410d87fad10c7628610c18d9a10bd468810ba8fda10b7998d10b3a2fc1088119f10876dec1074b58b106028630ff71e4c0fef53d60fc78b5f0fb9e9fa0fa3701c0fa0f2550f9f78de0f5e11dd0f4669030f1ce75c0f1a235e0eff07f50eeeffa90ee380010ee0729e0edea6660ebf89520eae14c60ead131b0e875d6e0e74b86e0e62281b0e57dcad0e342f6a0e3190a70e2f3fb80e2aad430e0878b80e00c2f20dce2e5e0dbc2e5b0d7e3cad0d21fa320cf389840cf22e660ce130140ca4fbde0c779d1c0c4940b50c1f53730c15420f0c0c0ddf0c03d05c0c0031ee0bd6cb0e0bb7fb720bab21590ba629610b9826820b820aa20b65ed66
  | 6, 3 => 0x17b7c01d17a983b517a83adb1789b3db17864414174075fa171605251715ff24170db20416fe1e3f16ed42b916e14ddd16c76dc616bd833b16b592a916a42123169ddc421690302b16897fd01670a1e91624028815e55bd615e0605415cf120d15a39aed158661271570b6e2152ee472152b4db11526fe001519e02514f7cb2514ca52ab14b09c7a145a9acf144be1ce14133d8d140d129813edfcee13bdca4a1382fbf8136a32521365b56f1362156f1317e8f3130dadbe130611a012ff97e812ed4e1f12c08d3e12ae9a8312a855a2128f894a127482ae12727d3d1264122a11b7e7a211a88f0e11a4450611965202115fddf0113a594611397f41112c5d52
  | 6, 4 => 0x1e6b99df1e39b1d31e2a80a31e145e061dea47381ddd54bf1db922451daff8c81da840761d9bbd081d927d751d70daf51d56629c1d4e5c801cf0da7a1ce376c01cb119951c9ebf061c9b14041c8931bf1c6f2b661c3dc88d1c2741001c22afa31c1d5c081bece6381bc3ec4c1bb834081b7a09a31b5c41721b5b46421b5082691b20f9331ae627411ae18a6d1ac096681abebf701aa577911a939ce91a9318241a74ba6c1a52865d1a4dff8619e3a87019e3550419b307a1199319ec198c1e731986276b192d480f1912b76b1901857f18fb409e18cee6b818ce184918cd0ffa18c394d718a19867188166e418595ba5184406511830480818150f2d17da87c9
  | 6, 5 => 0x25e1792b25de6c0825d91c9c25c3c0ea257444fd2524353324e5087524e111e424a558982475077a246b0ee724622029245c4ef62441304e240171d823e587e523be60f4239e911a238c74ed2387811d234ed85a23262410230f996922da820322c92e6a22c7ab3722bc0f2022b85394227ec12e224634a4221a294c21dd2d3f21835bd5217ebe5d216239b221357eb72106e0aa20f804ba20e0aebb20d2063820cf5da920adffc52095d0032088a8492060bf0d20397cc72008fbec1fe891a61fdc274a1fd6d2d91fafa5b71f9bc7b21f956c0d1f2bbe591f27802a1f23dffe1f0a871e1efa6f8c1eebd8a61ed56a7d1ea1a3e51e9753fd1e83978f1e80f976
  | 6, 6 => 0x2ac434962ab6b6002ab38bbb2a92a3932a805a932a293b452a13841f2a0a21f129def72c29d1724429a5c47629a46754299c97a72992211c298453ef2979dd2d294eba6929108086290efa1c28f7c19328ae0fdf289e0efe28977852288408a528630b4b2860e3fc2852a5cc2835ee512827181228215c892802ed9027f4ff9f27e61d5627e2511a27d1a95927b532ef27b40dc027a1088a279c1a462795d8722787af6c2781998f2772370f27648aa727551e4f274fb3372734bcc0272c7ed72727a17b2711dd7b26fabd2526cdeb5026b195c02690bbb12667639c264c245526456e342634fed22627cab4261e48f126119f2825fc9bbe25e985ea25e6fa76
  | 6, 7 => 0x314cb43c3137f2fd3132dafd312faaf3311f7d8030f86bc830d5725530bbe3323085d2e430761c8f3066fe7f2ff592082fe61cb32f9c5e5c2f2476a82f1dd5df2f1792b62ef6c14b2ef17f992ec007212ebbc3182ea4686a2e8190202e48a35e2e3cb2892e2615862e20f71f2e12a3e12dd58ff22d5b37862d59b5a92d5598522d552ed22d5418032d323eb62cf219f22cd9d98f2cc4ae692cc2b4562cb0629a2c47040e2c27b2bc2c20b7182c18818c2bf3386f2bf104892bd741892bc51bb32bc482f62bb6e9d22bb0a4f12b96415f2b8907572b807e5e2b6de4e22b5aa06b2b593b8b2b570f022b5377d12b3c5d692b34b8ce2b3281502af4dcae2ae7fcce
  | 6, 8 => 0x36c7da0436a042a6369c05d4366f6be4366bc8113668895d365f00783653a6cb364ee4e53628615e360f5d723601051e35fc50c435ecd61a35e3008835ca8c4535c7470235bdaa9a35b9449335aeed1235a81c4f35a20ea9358f3ed7357fc762352d582e35244af2351c24163501872334efb57e34daf43f3463c3ea3453ff05344916953415cb9d3411b149340e63b533f052dc33d1d61e33ae88a933649076332a6f663326baba3326761b33085c6b32ded39932da156932d44dfe32b8271a32a598f03273470d3272f66a324e352e3242ecd4324078a832345cc93221de3132205a99320c12be31f200bf31d388ce31896b78317a75d63161dce2314e4916
  | 6, 9 => 0x3e82e8a33e7f6d323e60cb163e36bb703e3054a93e2337ac3e06ddfe3de19fd33d82d0613d6c27f73d617cb13d4de40b3d416a543d3fc3a73d3c77a23d04c35a3cef37673cdc17443cd3ce9e3cc467f73cb7d79d3c943f223c8ce7be3c5d7b813c1f1fd03c1bcee43c013ed33be699fb3bbeb0bf3ba333483b6e59e93b4ddc323b43993b3b3e98533b1b9bf23ae51c4f3ad38be03a870dac3a7266d93a3f0e1039f1671539f063b139d44fa539c5152739bc61df3989359f396e92e83948a154393c13d23910e61f39058eba38b2357f3891cea23847d927383578bb382f2e343801850837cbc71137bf0844377254d8375eeb7f373c6d6036fcda0d36f18063
  | 6, 10 => 0x43c78b4543c3add0436b0eb1435e63c343467c68433506b943268e254316898642da6db642cda8af42b4047b42b3c37e4295fd18428ae3964273ddb7423b2b3d423a5e974237177e422b132a41fc649e41eee71e41e392ff417a08a3416cd29341664974415b9ddd4158c602414d0ff541404ce6411310ae410f1a50410554664100ff6740d608ff40d1a7dd40c8165240aae9f540a6280340a533d2408d6cce407d095a4074da7a405c64dd40561ffc4030edbd3fd546953fcd8d483fb0cf223fa316f93f6227b63f3de6fa3f3b5a573f2ab8223f25f3e63f25a2de3f1f33583f1c52a63ee66cb13ecf328f3ecf1a133eb916f33e8e692d3e88244c3e871289
  | 6, 11 => 0x48cf2e7148ccb4dc48c18aef488f164e488497414871f51f486bf5774855dcdf48484aa2484652dc48422c9a482e8b53482a578f4823b15748194c2e480ecf674803561347ffb28a47f43d9847d93bae47925461478fb19d4785c95c4764c2c547453ba14728a7ec4722fb91472274a8470de64b46fda78f46f56ba746d2f19546be02f946bb45c646a23935469ff90f469ebc1c469beaeb467ba416465bd89c46303659460fe34045f16ccc45eae64645d4462c459ec19b457bb90f457a23244558a45f45369bc0451af2e445024db044f5d96d44df814c44df7e8a448a06bd44887786448831a64474195c4459c8fa4441a7b4443d83fa44322c5944166247
  | 6, 12 => 0x4f609f1e4f39c54a4f2c88b74f24da4c4f1911894f025a4a4f0111974efd1b394efc15694ef304a94ec50c274e862ad34e84ac6c4e8003dc4e69ffcf4e51a75b4e4ff55c4e4db1ed4e3d54374df36e0a4de91b904de55ed14d9117e24d8480454d846e194d5e8d074d1ae56d4d18b90b4ce1deb94c8e368f4c7513724c59e9694c5562924c51067e4c3e30154c24a23f4c238d734c21fc394c198e064b94337a4b5f59084b5914274b19cd514afa500e4add38504ac974bc4ab64d1c4aa44b884a82685a4a713a1b4a4792074a2b34ac49f41da249df81d249d1ee22499b0b63497295274967342e495c5ad2495154e1493f7bc3493bdd1b491fa97748f6254e
  | 6, 13 => 0x566c6d8d565c6f4656186953560f78d455dc1ded55d7ec52558572d25576e26d557614025552c3ae553a892854fffadf54e36c9054d9683a54d2d53654ab4eb65490352a548cbd055483ce0a5475bf72546aba1e5464e8e3543f34ce53fe676453a27b7c5382921a5379a004535c7b58534a6dd7534a12c7533d852b5337d8d0533098d85306d02752fff3d552f04e9952d0bf6b52b4da27529d4d205276786f527570da523adc79523644a7522444ec51d18db451b3e4ac5199e8f45137a4f8512fd0235109b0a650f60f6d50f3599350e8edfd50d3e61150c1895a50a1c4675083fe01507571245069d97a5059191650571d1550292c265019141350057009
  | 6, 14 => 0x5b6ccda55b6b3f675b57e2415b495c395b44a50f5b0a384d5b07e1e85aeee7285ad1c6605acc2b045ac2d1bb5abf9aca5a66849a5a6457545a5a2fd65a5031a55a456e975a3f8ce05a2f7ce25a2c30fe5a06567e59f83d2e59b1eacb59a72bba599e89c6599b3ae5597ee1af594d59f1594715105934cd515930467a590f59db58f6bbf858f471ee58f0ffd358d973fe58cd3b56589eb2ff58924c7158728bc9587286b6586ec6a8586afdf25859824f581c690457f33c6f57e21e8b57c44fce57c3240c57775f6d575d5f3b5745d24b5735cc3257334021570f2d4d56f6006a56f2dc9f56e60cf556e38f6756c89cc656c36c0056bc765b56b928c75693412a
  | 6, 15 => 0x637e33af634aa97163288a116327ce6c632656756316023962f27b0f62c0d61f62721a9161f04c3061b1dd016167a0ed60fd426760fb2b6860d47cbb60cf65bf608be08a608a77326082d5b7606b9efd606b68a5606371c3605ed4ef603bdcf36024459060241c57601c86a75fbe0c015fa7f8725f66cb3d5f520cb25f3e1d105f22f3245f1924995f0fcee75efae04b5ed049595e8586455e389dc55e218c8a5ddf6fc25dd27e245dd1cf695d9b304f5d826e5a5d6ce3095d3e37635ce0b8b45cba881d5cb30d105c9d040e5c7c1a1b5c6deb235c55a18a5c33fab15c0a048d5bf3723b5bc5a2b45bc4282e5bbfa1575ba5e8645ba3619b5b8bd0005b8280e9
  | 6, 16 => 0x69e6aca869e62a2469df381e69ddf58e69adfa2e699ec564698a2681697f6d35695ace8e6959405069036ff568f8393668f40edc68c60af66881e94168634bb66851b2826846b0b4683256fa6822f053681d7dcb67d9056d67d44f6167cd6e0167b9115867975e28678eeda667801ca6677d11e7677a4f3c677028d8676cbf80675e397867533070674102bd6733d6cb6733c2016731c438671f158c670a93b4670587c466ed6f8666d5ffbc66961267668cb3e8666d0437666617d765ee9ada65b114db654db31e6549aa90652ce6566521410a64e4015364e0dd8864b3f50e64a729b0646897306442a8d3640819ae640379ec63b933f563aecddb63a7a86a
  | 6, 17 => 0x703a5a527020f03a7001e53f6fc046356fa68b7c6f9eb21d6f8197486f7321936f72a9846f3bfb836f3b7bae6f20c69b6f19d3736f16c40e6f04ae7b6ef4ee3f6ea8d27b6e9c791f6e96be556e7de09d6e70d6a06e42bec26e3558c16e244c326dbef8f36da5ba556d6d79b36d6caf0d6d410cca6d20479f6d18c1b86cf8d3756cf772886cef04186cb5259c6caea8b56ca5f6726ca2abea6c99e7766c89230d6c73872e6c5638346c3d6bed6c269eae6c246ea96c11f9406bd362d66bb4a8586b8931386b6608a76b60af096b5b0bd86b4546206b249fd56b236f526b1abf9e6ac0b0126aba15a86a7d495f6a6ebd8b6a5500446a471fca6a1652ff69f8d3d8
  | 6, 18 => 0x77557bb177397d14770b8b6b77047d2176ec76f576c6fb2c76c0196676b79c837691d9b1768d52da76811ba6766fea2a7648f67a76489868762b303e75e6b60375d7b9a575d2203b75c262d275944a74756e1d8f7521d7b4752035ec750d167575033a5c750067d574fe52be74c749bc74b8a4bb7479b2b9746cd4a274668fc17454adaa745418c073fd79fc73eb921e73d07d7b73a5db64738f2c7b73230aad72c8a38a72c23d4072a3c3fd7288328a7252671d724e57897234b86372273fb77224ec7471c5f21a71ba60f871b07df171ac673b7152529b712cf950711780f170fe631470faba6e70f5c9b470d6789270c5a65170b2ac8a708b0ddc705590d1
  | 6, 19 => 0x7e1817b17e0b49af7d6d45b77d43eb207cfa32b27cd997b77cd915777cd48ea07cc6d1347cb30def7ca302407c96d3647c827dd57c819f4a7c7547c67c326e6d7c30bfab7c2dd39b7bf66a3a7bb7a1727b8786c37b8629fc7b75bd2c7b6145b37b6004b67b4722967b387b417b28343b7af3a41d7af0368c7ae686c47ae1ffed7ac748f57aa367c97a9386bf7a8362a87a5a9dc57a47b6747a2c5e467a00813f79eae3787997c8e57987d12d7985360c797723eb792d9ef77921a7ee790db0b478ed5c0c78c32e65789b270a7888943678649338784f663d7812906778044bef77ed44d977d42b0d77c197c877aabff177a648fe77a29e93779bfb177775c950
  | 6, 20 => 0x83a80779836a5b86833e3e53833cf87c832642288324c348830fd130830e36d582ff40d482ee68be82edaa5382e19f2b82b54aa582a6b6f0829f80a6829900b882984aab8282b7168276693b82449551820b898781fb934281e0c4fe81caf5e9819814188196c6b4818b17b18167392481619f4981467b9781449410813aa6498118179b80dcad9580d1fcfe808ebbab80895dac805d0da88022b94c800488bc7ffe7a167fe33de37fc84f5c7fa7b5fb7f7768607f6a8d427f66efd57f53fb907f4f4c377f3f13907f35f2fd7ee3ca9d7ee0d3477ed2ac227ed2402f7ecebd157ecdb9587eaad3ee7ea89b237ea2b6bd7ea0ad737e91e4cc7e907c707e42dbef
  | 6, 21 => 0x8ac47e2b8abfb12d8aa9edff8a1842d689df2855899e465489293ce088edf2b688e8f47c88cb6b6588967c8988941f1488774d3a884db9cd8833cb798833b226882f0ef987cf868587ce880587b429e6879301df878f5598877e90628770c333876f01c38751d234871bac4a8710d161870513cb86fd220d86eb564586db652786d2591786c8c5da86c14d8186bcd8c886bb08a086975448868bf38a861b5434858be2a2856d358c8556c58a853f12f5853aad33851ba1898518bc4284da279384d6ce1a84d44bf884d198ce84a59d6c84800cb5847caaeb847a493f847687cd8474f4bb844476e1840f82428401c23283fd3b5b83b80aab83aa383583a8f895
  | 6, 22 => 0x906086fc905954209039dc0b902fc95b90169f719012e67b8fe1daac8fd28b188fc71f8c8f8507eb8f84c79d8f73e4a08f70b2668f5c031a8f411d858f347c808f32b4038f1eadc18f0322378ef67c6a8ee91cd38ed6772a8eb45de58ea9a2438e8928a98e727b858e6d6f048e41327e8e3adc808e0462e98dfdb80b8dea71ef8de69f7b8dd13ecc8db3f9e68d9dcc358d92fcc38d82747e8d799e6b8d5dcfe48d4481ca8d4147728d3d4d208d313c818d1ac5188cf89bc58ce77a048ce3b9298ce24c348ca398ea8c8738d68c7ead448c5b96938c5b68018c52ea578c1357558c08a37e8be8ff8e8ba86c8e8b8c96128b1c3a0f8b0012c68ae71d6e8ac798a0
  | 6, 23 => 0x95cd45e795c4359c95a5a8269599bf779591715b958bfea4953ef1db951ea9a89512f67094f5f7bb94c05a0094919ed5947d4195946a41799461d3099424775e94230de89414a0819410accb93b8fba393b03ade935d0b2c932d13de931686239315db559312c1da92e41ec792e3deae92cd3ba192bdeb5892aaf2b892704ad7926f152b926e0d9e926488b69262f5a492532d299252d790922ba448922695eb9209a1e092033f7d91f0185091efc31b91eb3c4491bdce2d91a655a9919fb3519153f034913de751913a2a019139fd4391307ec89127ffb691245bf790fcf57290d7cd1490c7760990badabd90a376ff9086ba6b906e6b6a9065eec3906455ac
  | 6, 24 => 0x9c607c6e9c2f33679c06fdb39c0276dc9bf493b19bebb8f49bd298ba9b88becc9b7075679b4233fd9af5a0a09ae01fa49ad57aed9ad43f279ad1ba129ac514d59ab283769ab18c479aaa84a99a7dea0b9a79befc9a6f3c8b9a55fea09a5525419a4fb9bf9a03d60599fb017b99bd301c9986f2f9993e2b319931582a9901bae098f30beb98cb376998c1aaea98a3f6b59897f407985ff11d981b4448980c08ac980a834c97fe904b97e7439097e71df197bd0c1697a15eb2975c9a379753ef6d973f64a897298e9d970f1d81970a96aa96ef033196dc337296cec21e96c8391996ba9b61967e8189967bd0b29601365295f88c6b95f55b4b95db6d1d95d1ccbe
  | 6, 25 => 0xa1641d0da1503f08a13e6b3ca127d3afa125b9fda1231abba114e8eca102be8fa0f09c7aa0c2632ca0b7736fa0add4daa08a9ac7a05db6539fd67d139fcdc2979fc8d55c9fc5181d9fbe52259f98cffc9f83da899f7149109f6b0c919f631a7a9f5c99c49f41f11d9f370a4b9f3466b99f1223a79ee9e5df9ed75ce79ea8dba69e9177e89e6578679e4c67df9e3b732a9e32e8579e1c61dc9e04a05a9dfc3e1d9db490909da823ad9d96e65b9d914bd69d785eb89d73e9e69d574b679d3761509d35b3f59d20b4ec9d144da89d0de8c49d00f4a19cecaa539ce9b44f9ccca0e79cc178b49ca175fc9c87cf809c80be3f9c788d7a9c77765e9c76094d9c613a61
  | 6, 26 => 0xa90fbd40a90cce0da8fe918ea8c7788ba8a2737ca85f0cc9a85d9e4ea81bdaf2a8018a9ca7cfdc99a7b11314a7532766a74e090aa72c2c1aa71fb9cda71b657fa6afeaf1a66ce533a66a142fa6450f20a6408849a637066ba6094531a5ff966aa5d6f048a5ba9642a584d2d1a579fb3ea564b6ffa55aafb7a4d75f6ba4c201d9a4be0123a48fb28ea473535ea45d27d2a44be468a442d92aa4136d8aa3fe4f04a3ab7cdaa39d9252a3769570a3673c37a361e593a33e4f81a3291a09a323fac0a2efb2f3a2ee7c7ea2ab8962a283d4ffa26612a5a263057da231108fa20a388aa1f04a5ca1e6a9fda1c2eefda1ae9cb6a1a0dbe3a19e35fea193dd18a17d0541
  | 6, 27 => 0xaf8cda67af8826d0af6c4a2daf521df6af43f472af3e3ff1af31fde8af1367bcaf0e2cffaee39224aedb0abcaed7f391aed0fb38aeb67b6caea69148ae9c41aaae834ba4ae45edceae21f777adfd00e2adec56bbadce0d44adc6ff21adb6d645ada8ba57ad96acdcad91e280ad89ed01ad7c7d85ad6bfae3ad651c47acf88778ace6f8a6acd7e6c8aca20ca6aca02244ac9c7424ac59dbbdac53689aac44f6d9ac0b98d4abf59e27abddced7abc6d2e2aba6e04aaba120fcab8412efab6f43c4ab61eacfaad9d40baabad7ddaa8ae631aa0e01b2aa0c95ffaa0b199ca9f60e27a9f4fe9ca9f43016a9f077c5a9c345cda990c41aa94c3e8fa94c1890a926227a
  | 6, 28 => 0xb527952ab5249a7fb5153e29b511577eb50dbab6b5096668b505c63cb4da103eb4d380edb4ae7edab49f2f75b49ae40bb4934aefb473ea08b4533f7eb427be63b3fcdb24b3e4b9d8b3d65587b3cd0f58b3c833e7b3a2151bb396ab86b360a92cb358be35b3527954b32219b8b319edefb2ca450eb2b05a90b2ac020cb283fa8ab281c272b26d88e7b2666464b2610353b230144ab21990fcb2131912b1f6f8e1b1a158ceb19e270db198dfe8b1583d1bb151e82cb128fb00b1259e13b0b0ab5ab0aff2ccb0adaa77b08e757eb08c0bfcb088309db071d5e8b067dd1bb05bc36db057c7dcb042c371afe7a3ceafdb3347afd2afeeafc9bb3daf983ce6af9678e6
  | 6, 29 => 0xbad4f98fbad43519babed780babb6e87baba8b76bab3633fba965f5dba8a750dba7832b8ba43f2a1ba24b03aba16f20eb9ffbedbb9f6a4d1b9e7ab7eb9b5f4c3b99964dcb9915ac4b98bb10cb930a4f9b92c1e22b9128242b90d64b7b90c34bab909b4adb8f1576bb8d56787b8a8d8c6b895129db89369a7b87c38a0b8677761b85e64d9b85b6df9b84e991fb80e6a2ab7e5c132b7d5ad4eb7b5fe3bb78630f8b77bc560b74eae18b74ce0cbb7377a41b72cce1ab721db60b6bf6593b6b177a2b694caecb6941b4bb6230687b609dbdbb608765bb5f4e0a9b5f134c3b5e8632db5acede0b5acc809b59f13fdb59b6398b5750dd3b53d090db5388236b527a96a
  | 6, 30 => 0xc0f74d16c0e185c2c0b845f7c0b65b37c0b40cb4c0ae78c2c09bea1bc04dae93c04d6c7bc0364071bffa242ebfdc28dcbf5e9958bf5aa2fabf5a1281bf561c23bf536bdebf36f6f7bf329492bef0eef8bea82e06be92a10fbe7b41a3be74db80be63ec23be2c2542be1e6b6fbe097b14bdf6bcaebdee9fa3bdc349dfbd903445bd8fbf92bd8b9280bd73fe07bd682a3cbd4a31a2bd40c033bd3ed190bd3a7b52bd36eba5bd1a019dbcfe8029bcfc2de8bcf3c3b9bce7d55cbcd66b97bcc2bf57bcc287b6bca352bdbc949231bc1b395ebbde81fcbbbed147bba76273bb756a3cbb70d935bb6ee98fbb531d30bb39690dbb2bca94bb2228f3bae90c89badf5b31
  | 6, 31 => 0xc691d448c67eeb72c6707e15c6439d97c6197009c5e92444c5d5507ec5b909fec5b04b6fc5ae421bc5a8d835c5a66013c5a360b6c57815d0c5458238c540f451c53564cac5284014c5065ce6c4ea44c6c4dbbfd5c4ae76b3c49f788bc48fd38fc476ebdfc46b8772c44d679ac43f6fd8c42e1015c425c4eac3fc8c61c3fc0925c3f81407c37a1f52c379cca4c371ddeec36632d2c3630ebcc33e021dc316fb3ec315aa53c30d3d58c3033f12c2d40030c2cadbb8c29c7fc3c294c77cc286a166c2814bd8c2536a70c24044fac228e20fc215bf4cc1f832c3c1f78f8bc1e20b7cc1c45670c1bfaddec1aa9768c166af9bc1655cb2c151e64cc12634bdc12384b0
  | 6, 32 => 0xccaec764cc67e050cc628bd2cc380905cc10e40dcc0c5d36cbe99f47cbcff6c3cbbed6b0cbacf733cba7f91dcb737697cb6f8039cb6248d8cb4e160fcb492719cb1a18f4cb0fbc41cb05cc37cadfe36ecac1a2d6cac12ecbcaa311feca79720cca5f74b7ca35e543ca0a5435c9d53f06c98d071ac97e03fdc979ab2fc9786f07c96164d7c95c36d2c906ac09c8fc3671c8efd432c8dd1f42c8d772e7c8d66a2ec8c0b9d7c8bcb498c8a96f70c8a09bf7c85f5af4c8576465c845ada2c83fa64cc8164307c80a5232c803c46fc7fffe58c7d3ae86c7c5c49fc798361ec78a0bafc7818577c74e464cc7312116c71e2d89c707c6a1c6e41801c6e050b9c6b20990
  | 6, 33 => 0xd3b46838d3add4b8d382ee9cd3457f81d339a1d3d31e5de0d31640fdd2f6e1e0d2d7df74d2cbe57bd2c8b8cad28edd6cd288988bd27d7500d25ac037d24067a2d21b7c8ad213c5d3d1f0b8c7d1cad0f3d1c528aed18d6c2fd18b8866d167cd8dd155d190d0fb3e41d0c0f984d0bc72add0b8dca1d0a77bffd0a4b0ced0809e21d03c597fd023c270d0061eb1cff6e0c9cfddf140cfd1dbbacfaeff89cfaa0abacf9e481dcf9c7943cf6e1588cf521c4ccf49827ecf37321fcf2905d8cea8c4b0ce8bf93fce29d3d8ce0feb9ece0e60bfcde2c543cdc60ad3cdc572ddcdc54a1ccd90563ccd7439aecd3e6bc7cd142967cd10b12cccf5d102ccdeefe1ccc35601
  | 6, 34 => 0xd98d9dc4d96a8236d95a65a3d955c0f7d9556b04d9534906d94ca6b4d94b2bced93ee05dd8f3cd20d8ea4388d8c91e68d8c3a4a3d85414ccd84d3ae9d8433491d82ba638d8245731d7f8551ed7e515c7d7d3b3efd7c65b49d797804cd784b2f2d7642c82d760a84ad750fd81d73ad7a3d7305a49d7287882d70b0bd7d6f900acd6cb202bd6c573d0d6b75215d6afeb5ed66bba0cd65a2f89d642415fd62c210dd6196039d6114302d6100a0ed60cd9e6d5fe60e4d5f5cf76d5efa87fd57ec8cbd5711411d5549683d5418914d52f0a84d5261d26d51b8948d50c2e72d4ef4c76d4b6f247d49957c7d46b5669d45c813dd454838bd45029a9d44fcd7fd43e5e1f
  | 6, 35 => 0xdf5c2f53df4421a8def24260ded80b8cded0f7c1dece0ffcdeb101b0de957ce8de94aa51de4f2c26de461f1ede384185de28cd6addf41f9addcc13e9dd7efa2bdd789f84dd567004dd55813ddd4cb9bfdd46a903dd41246fdd391dccdd187559dd0a8e2add04e1cfdcf644eedcef36eedced75c6dce976efdcd5d6c3dcc13313dca227f4dc8e6970dc84266fdc70c2f3dc6445c6dc5a5d6fdc3fce37dbfc61a8dbe6b8f9dbb6cc88db9942dcdb706c5ddb58683ddb25ac82db2428cadaf95ebbdaf18fc2daec74a4dae944a7dad5f514daad29cedaa781f7daa77d73da9cc84dda908644da842e16da68d94eda1f7548d9df779fd9bd85d1d9b6c811d9af2ef0
  | 6, 36 => 0xe6bc8857e6b1a58ce631357ae5f7bea1e5f3813ae5cba550e5b50aa9e57f5f75e568da2ae54fb92de5312cefe526b3d0e5119c62e4e1bef0e4b1a081e49dec47e48cd08ee4555c7ae44ea317e4076122e3d0bf3be34e370ee345546ce2fbe456e2c94f74e29c5209e23a10ece22eeb56e1f462a7e1d6293de1b3eb9be19bd5a1e18d376ee17778cee1728dcce160bd5ee15f0146e1566653e14d47cbe13bb611e132dbede10ef034e1090227e0e2d2afe0b6b9b3e0acec7ee0ac7235e08631c6e08460bfe067103ce066609be0644e98e046361ce042cb13e0297845e028b26de0191db4e0008435dfe2306cdfd8e458df9aef11df8646bfdf7fcb52df6aca50
  | 6, 37 => 0xebf70898ebef7fd4ebe26df3ebcf79aeebcaca55eb9f95e3eb77be51eb739a6ceb6ed816eb66a06deb5efadfeb58fee7eb4dbe4deb34a9eceb33e48beb0a3b33eaf67309ead6baa3eac29088ea799c7eea7089b1ea5193c7ea46cf21ea370441ea2803b4ea27d8cbea06b662e9f2adabe9efb04ae9dcc9fbe95601aee94efe9ce92ec692e8f0c5e4e8ee47eee8d74590e8c9b512e8ba4a76e8b87273e89903aee8873acde8856578e864e0f4e857b2e8e8558358e844215ee831b2cee827f0e7e82147b3e80d7631e8072d13e7f982d8e7eb42ece785499ce76cf31fe76739f1e75e2b05e705eacfe6d9941fe6d84471e6cd71ebe6c8eb14e6c6fe6ce6c3b83f
  | 6, 38 => 0xf2cb234bf27be8bcf26c52a8f2498132f2380dfbf219e94ef1d5e545f1d243a8f1c33136f1b54076f1aa1b52f15b02d2f1542a0af1335555f12720daf10ddda5f0f0d2eef0f072d9f0f008e7f0ec1e8bf0bed3acf0b925d1f0b7505df09742a3f07e9ff7f02ba923f016e4eaeff1fa0defee5bebefa795ceef958ea1ef8b4f4eef603714ef558bddef48588def41525eef332cadef1d613aef105688eefe3534eed8a236eecd390eeea37b6eee90d9e5ee8eba2fee7432afee5706e3ee343705ee30cbfcee139236ede138ffedd73e65edd522adedb76e8beda88a96ed7447a8ed374ef1ecf515c8ecd9172becc1c9bdec8ff317ec7bed7bec76a726ec16ce53
  | 6, 39 => 0xf8c2c473f8a324abf8a04a49f89a6d91f8873478f854b362f854595ef8465107f81285eaf8081430f807c3bdf7bab803f7a54eebf79b2d59f797b82df74c7f41f748c1caf7446e5cf73cff85f73aeb3cf71fc3b9f71cc77bf6eecefdf6df6856f6d7df10f6d4fadbf6bc516ff6ae9e50f6ac9e6bf69d7dc6f64be127f609e1faf6033d37f5ff60d3f5dc47bdf5a129a0f59f45bff57eee27f5737ddcf56b8a86f56970d4f5553adaf53e4aa4f50ba564f505a323f4eb8f76f4eb5b46f4b4ff55f4b1cfa7f4b13ab8f4aa8940f446900df4159e0af4020bfef3cb2b8df3abfec2f37d2702f376e221f3732bddf34bf07ff3244cfbf3191107f2e24f2af2cbf847
  | 6, 40 => 0xfde720e7fdc9c412fdbdec46fd9eeffefd9ad4e1fd964e0afd9409b9fd7c6d84fd7ad7b3fd5d30dffd3aa152fd240796fd0b2c12fd067374fd055018fd03ef17fced2b6ffcecfcdffcebf48bfcc581fefcbb39f7fcb14e3bfcae99f0fca57199fca46534fc967743fc917c57fc8e6499fc7cbb18fc78c2f1fc77aef6fc2a566efc03392afbd63464fbac8379fba02c8dfb562f9dfb22a138fb1a15c0fb131273fae316b1fac71814fa952326fa8fdad9fa7fe3acfa79c32cfa71205bfa6a76e4fa4dc61efa3cb9e9fa286f75fa18661df9ec5eb1f9c92619f9c47840f9c20bc0f9b8cb3ef9b53bcdf97d2815f9643cc7f9321af1f921e574f9167f1ef8d41953
  | 6, 41 => 0xfff8393dfff290b7ffe8f89fffe24f5effbd66f8ff88091cff68654eff5b1c5fff5ab438ff4903bbff2e6824ff1521c3fee740cdfede73c2fedc4e82feda1f74fed74f4afea921b7fea807e5fea726bafe7bbd47fe3398c0fe2ec68dfe274126fe05438afdea0e3f
  | 7, 0 => 0x37cca6e0365edab035ea72a035a89b9033b016d030096a102fedb6702fd249802e5144402a7b4b8028d7fe7028c98d202854e56027ffd780278fe4402669c5e025e0bb302340026022ae010022ad7e0021f522b021eb272021b54c5021110a90204f0430200d1f901fc0dbd01eb64a501e75da401a652eb01a60e6b019cecef0197f1fb0191295e018f86ce018816fe017e3d360174dfc40172f9ca016f623b0166ba090146891f012f1f7d0119c1cf0116abad010d96c1010d1cf300dd9d1100dd512700b8c26200973e2200901e9f008230ae007cd496007756e100725b41004db8a6003b0adb002e01eb002111120018d2f7000cf348000938020003cc62
  | 7, 1 => 0x7cf2517076996a9076883d9075e155d074d3830074a6095073978dd07347ee807336962072c5978072370c906eabaa906e967d806e9666506b192b306aa03500695c2d106937863068ce9a40681796e067a71050651b86b064c61470643eeb6061ada350610549a060a0b9f05f6189f05e725fb05d424e605d1cf8e05cc009705bebe8205ae41d005867988055de4cd050c324d04fae78c04ee340504c161ea04bb700f04a5b29b04a2887a0491a092048a7b4904887fe7048691ca04819f12047b7a2504792c5f047666c9045cdda4043f287b042f85480426c4460412892804095927040201b803f9f0e903f4f16d03ccc69703b830ae03a50cbb038c83d9
  | 7, 2 => 0xbbbbb000ba510cf0ba495230ba2e2de0b8e3bd40b5e2e010b59cc1b0b550b380b53ab7e0b4da98a0b3d70130b36a3b20b33509d0adc40020ad929ee0acd14a00ac6a4530ac06ab50a9f7f4c0a9e61f10a88ff030a7f31ce0a7e30000a2da7620a2d097a0a17ba750a03e0a009f7461509e59cf609d2c98509c92f9e09c8a08709bfde5109b40b9809ae89cb09ab728009aa4cde098fad67098e54e70979fbc8096a0ffc096370c10961112e094b3c8b09340814091b133f09075d1a09034d9e09013afc08f3183108ebb1c008e2c15c08dc7c7b08db84e008bbcdfe08b0da38088581a3087569250857763f083c9e250839a6e907eebde507eb8bf307df38b9
  | 7, 3 => 0xf4747dd0f33c4860f1f0a080f1573e00efab75b0ef8f9200ee5fdec0ee1d8550ed851590ec5d2410eba8bab0eb8ce0b0eac24200e8a19140e70cb270e7031970e6ad57f0e68e1d60e5d59090e470fc20e41e5cd0e40cae10e27ff910e1c02d40e14bb830e028f740df79dcd0df1cd4b0de612e50de2d2410dd7307d0db71a910db4e9090db1ca2e0daa3f170d9ca3540d99a68f0d9467da0d8348e00d7ce4110d6e5ce70d6d0fc20d5331ea0d3ac2470d1c783f0cecf4670ce6635f0cd76b2b0c9b94c40c961fdd0c8aecd10c8899900c6122900c5219bc0c316dd30c1ac00f0c17739d0c0ace360c0824ce0bfa77810be854ce0bdc828b0bd9664c0bcdd53e
  | 7, 4 => 0x12e5924d12c171b512c08d3e12af4c4b129e4e87128bbead12787c321276fd6e1267330812585942124cdf22123c890e1228b4f2121d8631121a118d121666ae120be318120964a5120445b512008a1111f7623311d3d6ee11a97df5119d8399119a57a41195f88211855ffa1166a3871152e45311488aa2113f3cb111397f411123093f111b8a54111a13731109129210f6720d10e804f110a3a20710919241108b2438107e8477106f780a105a79f210485d83102e9895101e3666101d4a881016cd9a101199770ffea6310ff3de390feed2e20fe29e060fd255030fd0113e0fade5b40fac6d660fa5640d0f9ec8b90f79a0070f69cedf0f57d5800f4dfdc4
  | 7, 5 => 0x16216d3f1611a6a11609af4b15e293b415dcbece15caff8e15ca007815a986b515a96a7f15a50cdd159cf6ac159afb221593336a157a8c30156aa85115372f0515008eff14cb148714c38a0f14bfc8c214adb57014abd7e514aa437e14a8fff314a12c0914891691147e6fab147aea8d147a9d641473cb0a147314ea1466dccb1466c9011455a1ff144be1ce144772a7143703d214313b4a13f7318b13f4f66613ee6bb113edd49713db0d4113d8c00913c9736a13c1f59a13986b79137d61181379219c13731fc6136d9b321369e6bc135d8dbe135b20631357a6a313573e6e133f9250132cf4f8132913f01320af2c131a54a9130dd0e01302012012ff7211
  | 7, 6 => 0x19ea819d19d7f18719d655b719d4b6d819ce4d1f19cc448a19c8f67619c43f5d1997b5d21995312e1945558b193ff7ee193e208f193b9a5d191a9ddd190f771318f035f918ec486a18e54d8818d5f24d18b7ea3118975c07187f0fd81875ffcf1872a25c1869a8fa18415b6a1838832f181ba84b17fb8c7817f9ad8717cec8da17b37e4f17b2e53617a983b5179c8ab4177dae50177aa4c0176ea95a176286c9176185ea175fab9a175de6621751ca01174f027d174c2c58174947291746445016e2939216e1f1df16d92f2b16ccf2f316aca335169c8a11169a56c71695b40016940f0d16896db3166294c11652c794164d52da1647a67f1643c67216427dd1
  | 7, 7 => 0x1db90d3c1dad5ce21d9a3d391d88c9921d7d22351d7652491d67a0f01d673b481d530ffc1d3bfead1d30243e1d1b886e1d17339c1cf180b61ce6fa091cdaa60c1ccc801c1c94c9621c84e5271c8315721c56e2bf1c4e2e0c1c2bb17b1c2ba4911c272aa41c180a471c10ad941c0b350d1c08ee991c08bb781bfdb1ee1be566f21be3d1621bc09ddd1ba88bb11b8f739a1b7e94571b6d93771b6ae4fa1b665e2b1b5f53341b5d812e1b5b10ab1b4d3f551b48b87e1b42b1e41b37e5c31b199db51b15da0a1b0127a91ad41d7d1ad2c92c1aadbbb81a8afcd71a8a71081a8995ad1a64ae881a4940cf1a431aa41a2f7fdd1a21bb081a0e75c319f498b919f34752
  | 7, 8 => 0x20f34e9520e4566820e1f84e20e0dc8e20de3c4c20d9415820d5982320c086e120b54e0320aafdfe20a01f4c209a93a3209228eb208082cd205a50c12038dafe2014a99a2013f7482012fa6b1ffea4c41fe403611fdc274a1fd032151fcf8acd1f949af51f7face41f7a36b11f5e02d51f4869141f45c32c1f40e53c1f35e28c1f345b301f29e86a1f27802a1ef8b5171ee61cc01ed387b91ecb3a6d1ea11d961e9b5fa41e94db8d1e8cec681e8af98e1e762a731e55d3ed1e54845f1e4b19101e1c997e1e1a25c91e17af971e166e5c1e0de3c01e0b4b711e033a101dfcec651deb71991de19bf01ddbf8b31dd6eff61dd63b081dd4b4591dc421431dbef710
  | 7, 9 => 0x25dfb3b025bd323e2599a14b2580b782257515d425221c5c2517ff282508d0c524eef48924c1518e24a1c2b324776e9c2473ab94246ad11a24642f5524625a5124613f502459756a245559e62450d46f2440c87d2424f4992400757423a70eef239a5deb238cba0c238862232387811d237ca80a237b6cac2357ad6e234a854e2347393923384958230f996922ff0a5d22e8ac3722c4e1f622bf412422b26d01227e3840226cb2e122688f532246ca6e223e60e6222e0da822294b9c220f846521ed551421c90e2a21aa52f9218dadf7217f76ad216e464c216d3cff2167228521664caf2158c68b2149214c2140ef1621306edc212d933921239fe921093ec5
  | 7, 10 => 0x2a80367c2a7cab822a56ead22a40fe1c2a2f03082a2ee33b2a1f0a802a1a794b2a13841f2a03a34e29f52f6329eb184729c4d60729b269c329918163293e1b9e29218d52291e8760290f05d228f93be028e5e43228e13a9228cee89328cc44c128cba02928ba2c7d2890ee84287e06992859783f281a8c0b28156ed628119de9280bb66b2809f6b727f9867627f0bdf227e299a227c2deae27c1683127b6f75f27ae538527a8a4f32785b6bb2784be9e277b3b6a27621c94274fb337271f568d2717e75d2711dd7b26da4a5a26c428f626bf70bf26a6a57d269aed7126964aaa26798bc72673da602660b2cc2639988f2633d83b25fe187625f0e0c325e930cf
  | 7, 11 => 0x2da28b362d83ceaf2d8348ff2d81be072d7b937c2d7b92f42d6b837e2d68379a2d5a60a52d449e7f2d40bd452d33c4152d22a2db2cfb754b2cfb673c2cf67a572ce332562cc277712cb663102c9e63792c981e982c89608d2c8816de2c870d4c2c8390072c6aa36c2c5e431c2c3919f92c166f692c0a27d92c0941f22bf097842be4680c2bd5adf22bb6a8c32bb2222c2bae8d522b9408102b8c8a472b8ad0c92b7c1d292b6c6a2e2b67c05e2b5df07a2b5c5b432b583fd72b4c1d462b48ca822b43488e2b3046b52b2aacc32b1e25272b0bd7662b0355bf2b01c59c2aff0b952afb56f02ae763372ae43e1f2ac9fa4c2ac7c0912ab5fad52a9eb2512a8b07b2
  | 7, 12 => 0x313c442c31201fce310e84c03102e63230c89a0330be0b7c30bbabb530ae44dc309005fd305fae1b304f7ce23047756930255caf300ea1212ffbe7302ff68eb92ff5e1442fe708432fd0c8bf2fcd65642fb820b72fb6dc102fb05cb02f9c5e5c2f7df1852f76f9c02f7111842f70014d2f6eea742f611e1c2f5adf362f4e4ade2f4659d62f3483ed2f30afdf2f2811732f2072392f13e79c2f002eca2efba7f32eea91c92ee471a82ee1ef002edb52ca2ed41e632ecbd1172ec476072eb912152ea581d62e98fee72e8e0a552e8a52352e66bd7d2e5d899a2e5d63c32e3e02242e3cdcbb2e24486c2e0377962deeb6572dd5a4392dc524ba2dbd6d4e2db9a3e6
  | 7, 13 => 0x346e9969346b773e346750873453adeb344a3a1c344142bd343b04d734385c183422d848342174ef3405e04433fda96533dbc63733d3f18133d1d61e33cd127d33c0695633a7a599338bb35b338a1ca733779558336c0eee336bb9673369bb94335bbf943347cfe333452c1f3342d1cd331a3d1c331764143305828b3303042432f958ef32e78b8c32b8465432b493be32adf21a32a89e8a328e134e327cabc2327887f832505b3a324ccbe43236039632345cc932286bf4322534b832124e3d320dc10c31f200bf31f1902b31dd470431babfa631b81b71318fd21e318c9d6731885ed4318816903179babf317521eb3164f1d9315d93263145ae57313f133d
  | 7, 14 => 0x384c3fa23844ebbb381f0518381ce424381b22b53801850837fd3be737e3304c37e246fb37cf1c4e37cb860237c7ccd337c48859377cbafd377aa12b37765d703775fbf9376d1d163766ad2a3763eca23760fa85374a7c493741b5a3373af0e33716298136faa3d636f42ac036f0edd136d7a2e736c5ced436c0e5cb36b024ae3695c0743689e37e3668c219366673c736625d11365f0078365d9158363bfdcc3637b24a363264dd362b9cfc362a76d935ea576235e7875f35c9734a358dd70f357379ca35624f75356234cc3556bd4b3541be1f353832b63527b7fa351c6f1d351b7355350e191f34fccb1234d0c36334cf09bc34c84b4334c12bc034a896ad
  | 7, 15 => 0x3b6993dd3b6903c93b68ee3d3b62aa1d3b60a3883b5984673b49612c3b2b436d3b22fe0d3b150c093b1055fd3ae65d413ad828633ad13ce83ac6040b3ac1db6c3aac2f743a924ce23a8f370c3a89dedd3a7d09593a74ed063a494ac33a418e603a3408bc3a0bfe5a3a08d1ba3a07ce3b39fc44a439f1096239ea827b39e912ea39cc732239c8bd8439c76a32399f533d398d58a4398c2f4a397a8b3039710e093945cef1393afded393a0e1939261e35392223fc391f1e0a39191199390f9fd5390e199738fe1df738f82eeb38d7d57738cc36d338b091da38aabfe838a7fd9a38a41823389afb5b388fc9393889b9ba3880bbec3868ecf2386771293856141b
  | 7, 16 => 0x3f2faa393ed0fbd93ecdbc803ebd7bc93ebc161a3eaa72463e9ff3e53e9754723e7371593e72b1d13e60a6713e56c63a3e437ed93e3e98ce3e22cbef3e04381d3dfc3ca43df818c53da17aa63d88c68e3d873d4e3d72c6ca3d6a6b743d682b863d5f126d3d5af74f3d345abf3d2983be3d1b3eba3d1667973d0d50c93ce343e93cdd77423cbb73d13cb7d79d3cabd8163ca712fe3c81919b3c7912313c748b5a3c60176d3c5e0d4b3c4d0dea3c4920a63c47e6d73c3d6ca63c2c030d3c2235d83c1d7e633c154d753c0abe833bf12e2e3bf01a9d3bde747f3bd9abbc3bd5c9eb3bc567933bb95f9d3baaf4b93b96337a3b90129a3b8382913b7ad45e3b6e8753
  | 7, 17 => 0x434de121434be0354348f90a4346ae0f433cf0e043232af7431ab5dd4312c746431065df43039ace42f6db3d42e7382a42e6426342d92d1c42d2222542c00e4642bb876f42b270d042a5fd3442a43d2a428bad50427d426c427a5af14273ddb7426b710c426b269d4257b44c42438838423f0161420f75d841f8df2341f43c5c41ebaa4e41e4d9174175ff7f416052ce4150c31741411c104136793c4130d2b640f07cc540e5456540d08fa340bf880940b0216240909ca74080547d40688b2a4061b8be4034da11402952d640181785401335a1400846ed3fffb4653feadf753fdeb2863fd19d463fc490b63fb5b3a53f9c45c83f8096a63f5b75e03f4436e8
  | 7, 18 => 0x46a68bd746a13a40466958c34664bce2465e481c465dd38d4652a3a0462562704622791b46026c8b45fdc87f45f5439545eee5d845e8f96445e1c22145be16fb45bb74dd458e6db9458a7e884564f9a44563be0945532115454909f9454353a2453fd8c7452ac1f54522c7b9450b60f1450744814501f8b644f94d4544f94a0444e8a4bf44deeeba44d53ef244ca91d244c5deed44bcdad944b8f56244b3cfbd44b0895944a0ec94448380964481eb894480927d4477e467446093e54456494644503df4445004654443d5e44441d96743f4005843d8584b43bb403e43b96ab843b2b6f3439d0f5543978cbe4388c9fa4375dac443675434435cf6d6435b19b9
  | 7, 19 => 0x4a08b7af4a06aadb49fc9cc249e7015949cad64f49a72e48497dea174971837a496eee0849568259494c87bf492cb7e54926b4df49179598490e26d748e5964248d45e2a48d0511048caae6248c6739048c6294c48c0f85d48bc718648a89444489f55074877dfc64872ea8a48716d114859ee0a482b184d482a578f48161c62480fd7814800546647fb7b3247e0291047ce41d147bc02b247b8106147b5b95547b56b1b47b0086447ae3f8947a8db3e47a50440478b528c477483654764c2c5474259be473c94f947398098473020504723751047141f1e47066f4846fb998146fb81d546f4c16a46eb1c9846e1e20046dc8edc46d8be1646c30df046b7a8a0
  | 7, 20 => 0x4d8e30d04d4b567b4d3237d14d26ea144d197e894cfc96c34cf270744ce1deb94cd14fad4cd09dc64cc656484cc485d94cc3d7c94cb667cd4ca5291d4ca4ab114c96fd504c8a4cc94c6ac8a14c69242f4c68960e4c6024044c5dae8a4c5607624c49b7504c43c0724c2c99b74bf103904bea3d8d4bd18b054bc49ad24bb9cae44baf728f4ba3be234b90a9444b8b6cd94b8944854b84193b4b770bf74b76c7774b6743674b4399284b3714294b30f50c4b2eba714b2a2b384b1e5cb94afb51b24ad2fcad4abda1e74abd67124aab18494aa44b884aa3620b4a87881b4a7ecf724a7bbf584a67217d4a4792074a40014f4a3210154a2fd6ff4a29c2c94a0b31b2
  | 7, 21 => 0x52444a2f523e054e5222b15252064a1951efcdd751eb997f51e644d951debd5951d0521c51cc898151c42b9451b4966a5186531051769629516419625150ae8c5148299a5140324f513ecbbc5132a92b5128e938510ee44e510537f450feeb2550df6f1150b9708350864b9d50662d5c50604feb503f13b25026bfcd501997585012135b500d646e4fd2da004fcc47304fcb6fe34fa47d774f6bf41c4f6b87394f44cd924f31d25e4f0a70174f05974b4f036c444ed4eb854ec6ac204eb74dc54eb1c3c84ea5c1954ea186c94e9566fb4e9346a74e7408034e48c8144e2bbaba4e2a30304e1753bf4de0d0164dda53ab4dc49f5c4dbd98f64da80f924da47d14
  | 7, 22 => 0x558c61335552c3ae554c07d2554790235533e30554fa738154f617f054f48cf854e8301854dfd7a654d5d59c54cafd8d54c6beff54bf9f7c54bd50fa54b7398854948cc05492f44954828233548015ae547d0fbc5463bde35456c1be5453ada25444d281543caefb543a9730542a28855413d08053fc1d2153fae5cf53e31a3d53d736e353d1747753bc301e53bbd6e853ac17e4538960a453819329537914675376a2805373c2d4536f4e6b5369d4e453520f63534c76df534121fe5332fbee53266d205318b0d8531093b753101e4252f5ff4052e7ced452b3077a52ac65d652a693de52a2f67152a211fc527261b3526fec72526d9931526c07b65244edb1
  | 7, 23 => 0x591013525903bea358f60b2758e1661658d94e2758c3576258b8e90158924c715888323d5876b3cf585114425850ef32582b675f582390ff5812d4b6580a67a6580660625800eb10580040f757fbd6f457f6a6f457f33c6f57e94cf757cdfde557c14786579f1e63578be936577c7683576eb621576cb25c5768b03557558e4f574f1fe0574e1bd7574d834a573941f75714b5c85709f23356e6403c56e50ffc56dc861b56d42e4b56a752de5694bcc1569290b2568d55f05689351f5678ff185659df4c5654cbc5565452375638058f562653d256241e9d56200ef15616d4005603c3b355d5082055cdcf1955bd998555bc0b8755b754a455b32ce155a41e01
  | 7, 24 => 0x5c95478d5c91a2d65c8a6c6a5c8510f25c7785ed5c73a2445c72ff165c65437c5c4d5cd05c453bba5c401e005c1f50235c13c1315c0772015bee8e595bd0e3475bb688295bb2a0455bafff2f5baf00195ba454cd5b8e86565b6fb8c25b67da115b3c499f5b1ef98c5b1a724b5b1422c45b0b5c275b0a384d5ad1c6605ab967925a92abfa5a8d0c0d5a881ec55a78d1ff5a7081345a6f5f935a6ad8bc5a5da5535a5826f85a57b2e65a496dec5a42eafc5a4097f95a012c3959fd541d59ef7d1e59c7d75859bf8bee59b6410c59ab6d24599c8a80598ab6705982d0c859721a24596f84b2595e213d59529ad359421d91593ca6445934fc7959347af759110401
  | 7, 25 => 0x6066a9586041c18060415af56034a26160281a45601d8ed9601b90dc5ffc78025fc8ba1e5fadf6175f9fcb195f8ef0f35f84f7045f7453f95f7108105f5cae945f388b565f37574a5f27f9ea5f2099fe5f14036f5f0beed05f0adc7f5f05a9ef5eff9d7e5efcb9b35ef7d2fc5edab84d5ecf6f955eb484945e8d33745e71258d5e702ca55e618c805e542e455e53fbc75e214bdb5e20ff2b5e07bcde5dece5a45de3f6995ddb341e5dc987855dae0b875da195915d939d255d7c5d7e5d76d3135d5f876e5d5d06d95d56f4865d53a8fb5d47866a5d3dfeb75d32ce7b5d1a15335d13a3b45d01a6b45cf77a515cd5855a5cbe2ecc5cba1b305caae9675c9e1a86
  | 7, 26 => 0x6437a15e6432ac73643018b1641888276413d3b0640685f663f5112263f2e36163c7411e63c5f98563bbd00263bab5c863af123363a920e4639cfd9663774f15636bd2c7636a6b8e635c3e1b6352a60d633836846307cc9262d4e5cc6290831d627b4b206270831c626e2fdb62606f0862598f296252b31c6251becc6246ea3a623b32426226443c61f8c03661f0648161e2454461c74a75617a25746176fa6a6174733b616f1395615d516c61589c746148c0446140104c613f6266613b7c69612e839f611dcffb61146e096106611b60eef9b060ec5f6b60d219f960cf035f60be7b1a60b7c8cd60ac585f60a625336092bb596073bc85606d431d60671916
  | 7, 27 => 0x67abc77967a7a902678b8133678a8b6967889d7a6770b51a67578c32674c222667351f5867233b396722fd62670c1aaa670c1a5866fa0d3d66ee9af666e20aed66d0a77e66c78c2566ae821766aa2d50669ea43a669424ac6689c512667d6d6d6677288c667246e6665d7c056652757e663d89de6633c86f6613566965d16b5a65cb0e2265959ae06574da28656a776c65636d60655b81a7655566c16552342d654adf61653f4619652742e06516361e650ec9e764f677ac64ee4d4a64e3c09c64d834a164cb943764bde7a464bdd36464b9931164b309b964b0a992648dbd5f6484a6916479eded6479db2e646e28316460629364559dca6452889c644e38eb
  | 7, 28 => 0x6b26fde86b2308676b0e4e9f6b06a1006af912b26aedd0666aea14116ae8a9b56ad799b66ad5cf626acde8aa6acc0aee6abefd6f6abc15a36aa2bf446a9e297d6a786d536a6595396a6087ce6a535d496a527db26a4f3f046a483def6a3497026a2b09cd6a26f87669ff26ee69fc936f69fb3e0169ee0b4569e1c16b69d1f9b569c5bc4869bee43069ada85869a78be569a489126994ff18696f6e93696d61c4695eb7e76952dbf6694cb414694c810f693d3cee6935c9d0692f84ef692850b66918c760690cfa7569094c836901ef8968f8393668e3c6c268cd77f76868d2de6866d2e86854509b6851b28268298c096802048267e42d4a67cda57167b2cb1d
  | 7, 29 => 0x6f19636d6f17c5df6f155e5d6eeb7bbd6ee752566ee6d7d06eb38c0f6eac7c036eaa68916e9628ca6e90285f6e6f4c7c6e5a76f66e551ade6e45c0866e32d9356e22c39a6e1864946e10f92c6e0485906dfedefb6df11bfa6deae0596ddc12aa6dd158ec6dd0a27e6dcd7ad66dc9f9686daaa11b6da667d26d9bf7006d9acd116d95480c6d6b16f76d6abd4f6d2a7b336d1dd8686d11f74e6d032a9a6cf8d3756cdb13d16cd487db6cc2f9956cbf49fb6cbec5766cb5f6c46ca39cd96c9239806c8649cb6c7e2fe26c32c4036c157f536c1025116bee20406beb265a6bd179f16bb83ea06bb095d96baf96c36bab92546b8f1d006b75bf796b66cf496b4bdacd
  | 7, 30 => 0x7288328a728474867272a77a7259957e724e2a4372321c0d721e199a720127aa71f38b2c71ea986671cb064e719721cd718deda1717f7c15717e00a3717509e5716fd06a7155bb7d714c4bdb7140a6f671326d6f7119fd3970dd42ec70ce705070cc62d870b85f77709352037092a9fa7083057070706f8b706315a47040e15c7033c74e7033c0767028b0ef702319b2701f06f7701cd6d570130724700548d26ffbde7c6fe639b06fe3f7116fe073e56fdcd8446fb37cfa6faf419a6fae8cc16fab59276fa496ec6f95df086f8b17d96f803cef6f7f0daa6f7aa6206f711b5a6f4c68746f41c2626f309a4d6f256cf66f21a2976f2130a86f1c84886f19c89a
  | 7, 31 => 0x76624703765db41976585c797656d3c77656022b764fc1d57606159875ece11575e6107775c5be8975a291bd759e89ab759190217581ee767565333775587f25754d9147754589b575319e5875313c80752b597775295eab7522b09975185e437516ccc875033a5c74f0e52b74d00bd674cd766474b2d501748ca523747a71d8746a3c037450ef8874441e9e7430af5b7416e1c1740a7e0b73f37a0b73de5b8373ba837073b68f6373a9b78e7398d0327397fe4c73768f1473725661736e5fdd736d50b3735edcc27355b0037350eeef733a05b473186c61730b142472fb1ac972f7717d72f472fc72e9dae872c45c6a72a9e31a72a7132d72a57a9c729380cf
  | 7, 32 => 0x7aee67107aed31057aad4ae47aab74147aab06097aa62b617aa1c15f7a8b7fc97a8a0fa67a7621467a6d1b007a38dd6a7a3456937a3067277a2ad24d7a03803c79ffbd9879f8e0e979e2a90679d9274379cd5b9979bf7ada79a61acb798e9702798d1dcc79730d07796df86e796ba5ab7966323a7964e4db795913ca79433e6d78ff3cbd78e9001678d6e85378d4bbd878cd75ec78a4ec66789fd840789cbeaf7899935f7892f1bb7890c02d78806d2d787806e5785d87997852492c7834682e7805edaa77d68fcc77d155bf77c5ad5377719d08776948fa7760b80c775487bb774cb8d07714fef87702467f76e194e676cc204876c5cbc3768ae20a76764b4b
  | 7, 33 => 0x7ea2db207e8f54877e6ea0617e6da9707e582ae57e51168d7e3b38e57e0915247e04413e7dfced737df590d07de221a57dce74ce7dcd40a07dcc218d7dc9be347daf4bd27da6fe7c7d9c8daa7d7918c27d68a7097d5276997d50b9747d4f35df7d4e56337d451b327d3b417d7d3a74a07d3652297d2bc6647d0998bb7cd915777cd4d8b97cc3dba17cbfe0a57cb472f17ca6b1f67c9d54187c9641c67c93bb497c92f8e07c9131877c6229167c4695f57c1eee3a7c1700ae7c037f277bfd5fe57bf9fdba7bcf57037bc249377baf7dec7b9e4d777b6802e47b5d56737b5a24847b5917e07b58cf9c7b54be157b3d91387b2ec2737b1919e97afbd9547af0368c
  | 7, 34 => 0x82654400825fcfdc825e11d282598afb82583cec82542d6c82455df6823ab28f8238deb282332030821eb04481fa4d1681fa021781e6238981c8142881bc3cdd81b93e5b819885df8197b877818b0f52817e974d813eefd8812fa48b8129338e8115dd00810a13e080ccf98280c88dbb808ebbab8070d5e780667980805a51cf8058fbdd804c5aa3804a49018037d49c802985e9801bd956801895427fe61f367fe1767f7fd609037fd255657fcda6057fb3206c7f9664af7f8a06e27f7fdb947f7258457f31a4c37f24ecfe7f1ab87a7f19d5737f09503b7ef646b87ed2402f7ecdb9587ec85d407ec0ff3c7ebe86437ebd10f47ebbd1767ebaa8bd7eb097bf
  | 7, 35 => 0x85f1c4f685ed95d685e90f9185e7d68b85e2fb9685e17faa85bd867085b7187b85b6d0dd85a745778591cbce8581456985500bec85482468853f12f5853363298526004e851a5edd8518f4ed8514a9da8502ffe184f30d5084ecc10684e6681484bca99984b5fb7a84b1232f84a195dd849b2ea08490848c8461b3fb8457b1728450fc58843c4614843553bc840e590a8408167e8401c23283efe2e083cea40983c3da6383c1c26e83b886c1839c616c839183dd835ab1d783579a74833d806b8338e7138334d3658329571a831f9f4183195a60831739e3831446b882fb090282e19f2b82e09d8482d603f382c8abd682a372d3829f80a68276871b826e3af0
  | 7, 36 => 0x894d1fbe894b2f6889447cf78934b598891cfb2f8900634588ffd36788e8cea588c7131088be0fca88bb8f3588b2315788b1146f88ad4cdd88a60ec68897aaeb88938865889367f888824c3d88707ae188686456885e1e438857cb9588571e828833630a88321e5488286705881cb72888002bd387fa127587f02b3287d7267687d0a9ef87be15d087b49071879bccd5877c97eb877233b2876ffc1a8759a694873d1db0872f6ba3872939d687125c2387107cb3870e878b870d887586ed0eb286d2b22286cb20d886b58f4486a2d501869cafc88694c4d1868cb118868abf988689ed01865e2054865befc18649cb3d863d0050861697d985f9c5c885f75bc6
  | 7, 37 => 0x8cd2fb978cc5031e8cbd243c8cb93a978cb46a808ca095208c9e98a88c9949928c9869eb8c818bf68c5a88e68c4e88de8c4781078c2e0d578c2378838c1651298c1057b58bfdf68f8bf7e0df8bf143b58bec93fc8bd119398bcfedad8bc86cbb8baa704f8b92772a8b87ea7a8b86a2a18b75944a8b6adb628b3d8b9f8b34b8878b086a868af7f5d88aea1e068ae55efa8add3a7f8aade18e8aa6c20b8aa273da8aa029168a88e7678a85cb618a7f225a8a7d19c78a68d4b68a687a3d8a64324b8a5e25da8a05e4438a02514489fd248a89f3e5b089f01e6889ec591389e8a2e789e33fb089d5295489cf5ccf89cb70e989bd57ec89b5fb05899a7c838976929a
  | 7, 38 => 0x90abc17d90a2a188908b96519074be7a9072f24190714580906c1d3a906090f0905c79f49050e587904c5d22904c211e903c449e90207edb900b292b8fd8638a8fd69fad8fc1cb848fbff93f8fa753848f8ea10d8f86faa38f7e4a658f72eeef8f6f8f168f5e119a8f575dd58f516bbd8f4561108f328c758f1a88988f07a9408edd89158ec044658ebbdce08eb037968eaf3de08e95a76a8e949c868e8feb318e8be2818e8344468e7933f28e756fa98e6dbc118e68d3328e6158fe8e2137568e1599e68e11732b8e1017ee8e0b415e8df692128de83fc48db5daf88d7ff93d8d6947e88d672c388d52ccc88d4032648d3535b78d105a4b8ce099228cdcce4b
  | 7, 39 => 0x94b148bd94ae846594a29630949e503e948e0d4b94659f3f9460167a9458481c943353b2942bf056940eefb493ea82b793d2f30f93b03ade93adcbf9937d6b8d93689b96935c6bd19347bc85933e17159339d7509333e12093311a7b932d13de93182f78931094a892fba07e92de7b0592d7701592aaaa8292a9857a92a21277928a28be927de337927996949274a8b19272fd93926d44799258e7a1924bb59d922695eb91fae3c091efc31b91dde3c991d5b0e891d56d0291c6c4bb91be8a2f91b0e21c919fb35191815088917eb403917bedc69175a8e5914abf97914581b091426e28912ff3b6911fefbc9117580391039db290e93cf290d7cd1490b16332
  | 7, 40 => 0x98402163982b56f798242683981dd2579801f9c797ea7d4f97d1409997c32a3d97aa19a797a78e0e979e3d38979558689794f8269761daab975b95ca9756c6029741f9a697417b969735468997341aa3971508b0970afc1896d9738296cec7eb96b625ee96b3be43969f1558969b6ec69698ce3d9696ac23968d47c296715b52964c58c29645cc7e964156e496333bf8960fdfd4960c66c79602c64495fbeded95f55b4b95cf63ae95b06f8495a5dfdb9598663a9581dc13956683d49564e8ab955daf4a952b1e9995298dfd951d6c8c9516d1ff95154084950e306e95005d0c94f418e794f2ed8394f03bc494d571f994d4f65d94d01aec94cbea2094b69224
  | 7, 41 => 0x9bff74149bfcc0739bfbd3a19bf8bb349bf277de9bc9c8fc9b89cc529b891da29b7bace89b5e10549b4a8fef9b3fcb0b9b3070669b2b262a9b20fff49b0acd3d9aed05bb9acac5069ac5c8499abd8c139aa979c59a9a33259a8a4ce89a7db0719a7833039a6f8cdf9a6f16b49a27d6219a21855f9a1f96d199fba19499f7437799ee7faf99cab83799bdee96999f5c179997a21899828314997f220d99726d0c996d02a59961daa89952b6ab993a5c3d9936d7de99158c85990d283c990619d99904f02e98ecf6a098ea1f6598df675298dafee198d7789298c88a6e98b9f936989f72fb98923e4e988e29ff9880e1c0987c1feb987354ee9870839b9859e2c4
  | 7, 42 => 0x9ed82d609ec23ae29eb181b49e9208229e86a88f9e819c1c9e6c35719e5a1e239e561f909e5260c29e5196829e4f2a8d9e4edd599e4b26359e473d1d9e3b732a9e15b6669e10ae989ded93189de028d19dd62f5a9dd13af89dc831f09dbb74b09db0a5ff9d8cc8c09d7ca1f69d71ebdf9d524c359d4a6a179d4957cc9d402c7d9d375ddc9d2829629d045f129d01b6ab9cf5aa299ce12fcc9ce0ef8f9cce58c69ccc7b109cc820cb9cc6b84c9cae454e9c8f609a9c7a9dc09c79e36a9c7033a29c5cd7309c56b9d69c534a499c5121dd9c50dfdd9c3e0a9c9c395c149c383d0d9c2bdace9c2aeb349c223ffa9c1925de9c1778e69c0fa9ed9c06fdb39c039acf
  | 7, 43 => 0xa31d52f6a31051e4a2edb34da2d02564a2c71f92a2c31652a2ba84fba2ade2fba2aa1c24a28ce2fda28abf68a2820dfea27a472ea2735b25a25adf5ca249653ba23d4feda2016fd1a1edc846a1e5e695a1c86e9ea1c0cf5fa19e1ee8a196b781a193dd18a18c9ec6a1896263a1840223a17d0541a16bc44ea1675423a1498f86a127d839a11dee6ba103a4e8a0ef6c7ea0e9d39ca0daab3fa0c50c0fa08d2f67a089e1d3a076e69fa0635f45a06349bea05bed0da04cb7c8a04c11a0a0438b889ffd7b009ff2605d9fe5a4729fd68b769fbe52259fbc48a09fb4c5a49f7cea259f75379b9f5ac9349f5484539f4ceaa99f4863d29f00d3759ef686a89edce269
  | 7, 44 => 0xa60decc0a60bd340a604b3bda5fe32b6a5e68165a5e16f52a5e12feea5cae408a5c10af0a5b58c37a5b1062ea5981a90a58c3e21a5835951a57b3ebea558fc83a5413162a51768a9a509e1dca509a7d6a5055b05a4fef5d4a4efdc20a4eaa245a4dcd29da4d2ea1ea4ce1ea4a4cdc196a4c33f4fa4a9211aa4a6c997a4a51228a4a21b03a49ab449a4998e45a490fd2aa47fa0d1a473b87aa4663402a45dc519a4552c46a436e97aa42f44f3a42b3694a4211015a41c5f7ea4068a3aa4046e05a403caeba40374c2a3f8b5c7a3f81bbba3f621ffa3f17a17a3d2c68fa3d2a0b9a3ca413aa3bc0ff5a378601ba34ed3e5a342254da33bf427a3351828a32ff4d9
  | 7, 45 => 0xaa00c500a9f4fe9ca9eddce3a9e8e980a9cdbfdca9c84854a9be6924a998f03fa9773f94a95faeb1a95f46e3a95566d5a94eb81aa94774daa941880ba9413dbca9352f37a91f97ffa901642fa8cb3f70a8bea389a8b8c5efa8a51760a8a43dd9a8a10265a8909d1fa87c6476a85d37faa8542dd5a8499113a840b80da834ddbba831d6c6a82be9dba81e3786a801cd8ea7f02770a7e9a27da7bc898ca79ea991a7908a27a78c3045a78bd41ba789ba0da76f4f48a75be841a758ee27a7452456a73d9c15a735dd33a72ddf5fa7038d6ea6e9db54a6d8204ea6bef538a6a3ffd3a69e49f0a67f3188a661d261a6481916a6443ba2a631fe85a6150b95a60ee697
  | 7, 46 => 0xae0a9214ae05ef4dadfc7bb9ade9306aade59ef6ade1c792adcc8ce0adbe9f2fadbc9a2eadb81357adb401bfad5938baad58d572ad2cf727ad292e06ad1539f1acf88778acc8b775acb03bcbaca7e99cac92a1a2ac6c445eac5d6ddaac427ba6ac3bc6d4ac294ba4ac1c9e3aac17a346ac116756ac07da8cabfc6a4babf6fd48abf6549babd482ecabce29baabbd0511aba8d15dab89b44cab837336ab605dcdab5c8004ab34915fab21c2c4ab162a4bab0b63e7aaefb794aad9ad73aad34cebaad0e0a1aac65ef3aaba29f1aaadb336aaa0331eaa8807e8aa76de3faa6055e9aa4ef0abaa4d8bccaa3db88baa37883daa275cfdaa20deedaa202d7baa0726c7
  | 7, 47 => 0xb1555517b150d5b2b150bd10b14c383fb1302636b128c9f6b114c8a6b1128f85b112330fb10b53dfb0f194a3b0dfcdc5b0dcd364b0cbfc68b0c5e3bdb0bdfe59b0b4a620b0adaa77b07fdb42b07cb9c8b0754439b0733236b072a258b0704e66b067f670b066cafcb04694c6b03cbe0db02b3d8ab02abe4fb01483d6aff870ceafca700cafb66f87afb639ceafa50ce3afa2759baf8bbb2aaf89162daf80ad8faf72d31baf72030caf6ce166af683dd1af22513caee6ef2aaedbfcd1aed22343aed1c137aec2c03aaebf0656aebc8085aebb1cc7aea69148ae9c08c7ae9881d5ae95694eae85a98bae7c1981ae77e2bcae6ecbb2ae3fb63dae3defc9ae2aed0e
  | 7, 48 => 0xb4d7dc3db4d56c28b4d54b79b4c77e7bb4b1471eb4a5a8d2b49cc3fab49b07e2b484a335b47fc135b47b286bb46ee289b46b94adb455c2f0b446c4a8b44508c3b407c33bb405500eb3ef0400b3c23862b3a6205bb391be5ab36b630bb3680c33b35f0873b3540cafb34114bdb33c8ad1b32f324bb31db753b313b14cb306fae8b2f6e630b2f51a70b2bbd1eeb2bb1ba5b2a6d0ecb29df739b29ade9fb29a0349b27addd8b27112c5b268f937b2666464b265ad48b25d0781b254918db253e2c2b214cb30b2142571b21417a0b20606adb1faac55b1eb3974b1d31fe1b1bed1c0b1bcbe73b1bb4d05b1b67992b1af5a9fb1aa589ab18b32c2b164d406b15abf1a
  | 7, 49 => 0xb8a95c0bb8a12762b89bb41fb88f76abb887dd84b870a687b86ef757b869a364b85b3496b8514d21b847fd38b83f217eb81e906eb81957dab81570d2b81377ceb7f40649b7eef5cfb7e5449fb7d69645b7c75479b7c1d506b7a1d600b79db295b786ace5b7818866b7654213b74ac1deb74367beb7406d62b73e32bfb7314b7cb722ae07b6c240dcb6b5fe79b6923b8db686afd0b67ed7eab6731478b643c306b6422ebeb60367a3b5f5dd86b5f21cd9b5e2b24cb5dba223b5cd14f7b5c18144b5a45397b582866eb57e104fb55e1826b5561afbb54e934db5462c80b53c767bb5294889b526c203b51be048b51a72b7b5122fd9b511577eb4fe48f0b4dd6947
  | 7, 50 => 0xbc819cbdbc7e354abc7dbdc2bc59fae5bc47c54ebc431250bc37cfd0bc29645cbc251dd0bc1cb8a8bc0129e4bbfb478bbbaca018bbaaa97abb9bbf5abb92832cbb81b1b6bb5d4e4fbb2a2e80bb02114abafbcc69bad3e395bacf3ac2bacb737abab77486baa719bcbaa3d86fba9f06d0ba97df0fba97d4a2ba7d12efba76a6bfba5c4cf0ba5a4547ba49024aba409954ba3b5ba8ba381ee7ba271f1cba243861ba119a68b9f0e8a0b9e3c030b9c84f69b9bfcdc2b9ad9150b9ad4b75b9a9d14db99d538fb98e77f9b9843894b977e06cb96ea04ab9643592b931e5ebb91362d5b907802cb8f17fa7b8e89321b8d56787b8bed246b8ba2541b8ac05b8b8aa0e55
  | 7, 51 => 0xc0355850c031dfcec021e8aac0151dc7c002265abff7e77bbfe92dd9bfe22524bfdf4cbebfdde08abfdad112bfdab974bfd999aebfaabf5cbfa47a7bbf9ec203bf985983bf931bdebf91fcd0bf8ea9bbbf8ac758bf52d4efbf407240bf3ed69bbf330f34bf1e748fbf16b6cbbf01f58cbef0eef8bee785d4beb61885bea38046bea2a709be9ea988be9e740bbe927808be8de401be838e0dbe72d990be6feb27be68cc5abe3827b1be373a06be35f871be2d8987be22e022be08d566be080dd6bdfbf387bde8b11abdcb8e9ebdc4a723bdbbb06dbd890cfabd7f35b8bd758a18bd6eae78bd658d28bd53a6eabd19dbc6bd14d8e2bcdd7163bcd43141bc949231
  | 7, 52 => 0xc3d4f0e3c3cb0629c3c988c7c3b673a9c3aebdd5c39ea9bfc37a6326c360d2d1c3608e1ac3601b2ac3593849c328f589c311a8d9c2f77cdac2e57232c2d1953dc2caba9cc2ba1e26c2b905cfc29b8d0fc29ae810c293e771c293cee5c25f28e0c2512639c2459a3ec2377d54c1f48217c1f114cdc1ef612cc1ec0e17c1e82bb4c1e13735c1ca3310c1c45149c1b0394bc17fbf43c17e5ea4c17b78fdc15b55c4c15b09bfc15153bac12f15a6c12634bdc11705a3c10ef7e0c10848d4c0fbd3edc0f6ee96c0ea4967c0e0d8f5c0de5671c0b24df2c0ae78c2c0a2710ec09330a1c09005aac08ec2adc08ce24dc08229a9c0755a5bc05884a0c04e6e1ec04a4783
  | 7, 53 => 0xc7c68ff2c7bf2d42c7bb5f8cc76fec33c75a5bfdc73e129ac731e226c728004ec70fa502c70163bec6f4501dc6eaddb1c6e7a5fec6d6940ac6cb1a83c6b92d9ec6b0c3dec6af3317c68a046dc673bb4cc63509d3c63280e4c63273fcc6315a44c630288fc62450a5c623252dc618fccac60178b7c5f25461c5e9be36c5d7c782c5a36867c588a1d2c57e1f2dc55bcc56c546c32ac541a952c5333de4c529fe4fc52758adc51b5d63c5166a2bc5111f49c4ff6fdbc4f42a4dc4e2ebb0c4e0b1ccc4dc58fec4ca9bf2c4a3ff62c4a385e4c49030a6c48ed7bec48cf1c7c476ffddc474859cc43dd40cc428939ec40b0c5fc40a4a29c4099fa5c40859e5c3e42ffd
  | 7, 54 => 0xcb3e099ecb3cb917cb20c785cb1d9a19cb1448c4cb0f85e7cb04396fcafdf48ecaf6be9fcaf0e0b6caf033bbcae15587cab89dadcab30cafca9c7d49ca9aec82ca84c866ca8074f8ca7f71bdca76f1d8ca756fb3ca733f71ca286a6dca1d13afca176545c9f58117c9ece70fc9eaa4ecc9d23524c9a5e978c9a19455c99c2fbcc994a066c986c06fc97d24d2c95c36d2c9591932c9557c50c94ec4e5c945e896c93f43d3c92fa582c906ac09c8f6ddc9c8dd303cc8c211cec8adab77c8a9f2b5c8a64462c894cb0ec883cf71c878ab32c8735efbc85ca28dc85bcb40c839b02dc8370333c830c9f0c82761e2c826a927c81ed4bcc814f69dc800414ac7ce836d
  | 7, 55 => 0xcf39cf7acf0c30bacedbed26cec38d22cebc2c68ceb99083ceb6af2fce9a7c83ce98efeece919f41ce8e1549ce7ae336ce3b01e1ce2ad36cce283e87ce1d0d64ce190d57ce1862abce08427ace031eb0cde52b74cdabf6d1cdaa01bdcda31571cd9c868acd9b2520cd863c5fcd78c085cd788e1dcd6420b2cd23c266cd1289ebccfe125cccdeefe1ccc411c1ccbf7fcfcca65d58cc9964e2cc91dbb5cc8c889ccc84d5d5cc5dec10cc4ded72cc4b592acc4416e4cc43b551cc1f207ccc1b8a70cc0997becc00b008cbeaee52cbe1d482cbd25794cbcada2bcbbfa908cbb340b7cbb17e0acba28611cb9c181ccb83cb03cb81bdc9cb742f19cb638b01cb5ba59e
  | 7, 56 => 0xd23510d2d226a9bfd212992dd208b600d2048ff7d1fd953ed1f18951d1efe4d1d1e93b11d1e2f630d1dce080d1dc45c2d1b0f51fd195a51fd18ecedcd17c6e06d171f5cad16d6ef3d161562fd15b0d68d1146f3ed0f9f2e2d0f2f841d0ef471ed0ea0e85d0e31fefd0e18a6dd0e16f9fd0d6cd9bd0b55726d0b0b45fd07fdb22d07b544bd0708f40d0653eb8d05e0090d05d6a24d052781dd04e647cd04732aed03ff5b3d03b5af9d031c7e1d02b021ad029320bd0039a84d001fc15d001889acffd9413cffcf14dcfed54d7cfe750e5cfe03210cfdb403ecfd7ac76cfd1dbbacfb833f9cfa6b7bacf9efa22cf7f7c24cf665d0acf4b55adcf41084ecf405070
  | 7, 57 => 0xd5eaecb1d5e3aca6d5b82351d5a3ff11d5961099d58d49c9d5895178d580116bd579259ad55ded1cd55db243d55074b9d54da247d50539c3d4fea7d4d4fae6a4d4e25106d4ce6cc9d4c288b6d4a54406d4a41c8ed49fc618d4906a39d4851ae1d4841eafd4661a5cd45dc73cd44242f1d4230abcd41957c3d406ff51d40581fcd3fd26e2d3eba6f6d3e8aab8d3da75dad3d41499d3d30a50d3cf607ed3b95bf3d3a5e260d3a0052cd39f5047d39c1a95d38a7237d37aa97dd366aeb8d360143fd3553dc1d34b5174d3290918d3213ecdd3004de7d2ffbaf0d2f559ecd2dd3f7ed2d0ec99d2c9b7a9d2c40fb8d2af468dd29c2471d2807b66d2759d43d2628685
  | 7, 58 => 0xd96a8236d949a687d93ff6bfd93ec440d93c2e24d93953cbd9295b97d924a01fd92316b6d911d691d8f77473d8e63accd8e0a01fd8d68af3d8cfbc24d8ba2634d8ac6f52d8921dced88c95ecd883ff46d872c94fd86d72a6d863709cd85e8dd1d859dfb0d859a852d857eedbd8388492d7f6b1c1d7eff9fcd7d40d9bd7add915d7a10402d79c2651d782b7f3d782a14fd7808523d71f5b7dd7197a57d6fe8a1bd6e85a5bd6e5a20cd6dc05ecd6cb2ff1d6cabd22d6b7be1ed6b47235d6b3fea9d6b2884dd6b15a88d691229fd6909c2bd68b1405d689d924d6779cccd67451f6d6449028d63c924fd631f0eed631d547d62c210dd628bf0cd60c267ad5ff822b
  | 7, 59 => 0xdd1501eedccfcc5adccf8cb2dcb94776dcb4d7d3dcaf456cdca44cc8dca2e79bdc856c7fdc82eb1edc6447f8dc5e8053dc54d2f2dc4894e5dc3fce37dc31bf37dc0b0e4ddbfc2e24dbf226d6dbd0450fdbc891e1dbb90d6cdba31cbbdb9caec6db999280db9802a6db956352db8b9f7ddb8adf7cdb706c5ddb6e715edb41f86edb3b3e66db2ba185db21bf05db15e5c9db11ae0cdaf90547daf3300fdac78dccdabc1b82dab835f9daa79e62da577377da477606da457786da43b421da3f54eada2a0d2cda22ac1dda164b2fda163881da10c62ada0210d3d9f2f735d9edacc9d9eb3274d9e3e1b6d9d45d49d9c6c325d9be417ed9ada9f1d99c389ad982ac50
  | 7, 60 => 0xe0b4a357e0acec7ee0a4b4dce0979465e092022ae0854a5fe07e4888e07a342fe0698749e067103ce05e2a2fe05e00cee05d32a4e0572030e028e34fe016ab79e003a00de0009a16dff4779edfe7e78fdfd9b0c7df8012cedf7a0c49df758572df708fb3df664b97df48147bdf4421a8df3c388adefb8dd9decf1f06dec423ccdea1f402de7ec2d7de6f094ade6e3a2cde576c52de55833cde556e8cde4f8b32de2f31b3de2bfd43de2a66acde18f955de074922ddea7748ddce32f9ddc20f4edda3ac1bdd963e89dd958ef5dd930406dd9186e7dd86d309dd7865abdd73fdd4dd623998dd5fb860dd41246fdd3dc9a8dd31a83ddd2bb02add26f947dd184f82
  | 7, 61 => 0xe4a2731ee489b9d6e47a0d7be46c23afe4684281e44b4095e44a7808e4413e8be41dfd4be40da0f8e407e467e3f9646ce3f805dae3efa998e3e2a3b9e3cf4fb9e3c48f05e3b9bcf2e3b83127e3b4a102e39f9b71e36adcf2e353f475e33c8db1e33987bfe2fd379ae2f5f096e2ec6fd2e2e6a088e2c3c4f7e2b335ebe2a064ade29344efe28fd3d8e27fd46ce23ca2aae23c41eee235df7ee2358c6ae230aa29e2222272e21e5bb5e20a3d3be1fb8feee1f7c368e1f6afaee1f60ebbe1f4a98ee1edc763e1e9bb66e1e919b7e1e5382ce1dd772ae1d770a5e1b03c9ce193e349e18ede65e1804940e1212b4be116ff16e115585be10e2bdbe0df2955e0b95eeb
  | 7, 62 => 0xe9600924e95aafa8e9549395e94d38a1e936d034e91a19d4e90b18a9e9029794e8f0c5e4e8e8ea4be8e136c9e8d74ab6e8d2b2eee8b864e7e85a3efce8590283e8371f55e8363173e80916a5e7f97f71e7df5d32e7dcf56be79e89a1e76204e2e7522da3e750c3efe7491934e72a038ae725ec3ae6bf8b4be6b45b88e6b31ef7e6ada6d3e6a1bc0be698d9d7e68d375ae6801eb7e6754e92e6675ac6e6642874e65a54c5e630e7b8e6253e57e6229f87e60b97e3e5f65cfee5f5dd18e5eaa11fe5e723c9e5e6778fe5e062f9e5bb8b17e5a8ecd3e57a97d0e545ad22e5454b6ae5377614e516574fe51135f4e4f29e09e4ea1fdbe4d65b44e4d3d87ce4a5dab0
  | 7, 63 => 0xed278ff1ed1faf0ced1e0483ecbd1fefec97ac21ec755780ec723eccec6aaeceec65f118ec5a1977ec5380bdec4f88d4ec3f6151ec3d8c1bec19fe2cebf2e67eebee8e06ebc62532ebbd6d80ebb69fa1eb8ee988eb8b7626eb72d8faeb5115c9eb4dbe4deb4d4423eb3c68e6eb37a202eb31b163eb27e494eb07534ceb0302d7eb0048d4eaf3c6b9eae3f575eada1031ead3a903eac2e4e3eac24ab0eab31e45eab21be9eaab065cea9bc47aea99603eea95d79aea9483b1ea88a087ea83176bea6ce7adea5c8126ea58e57cea49b8a0ea36af04ea0e5c00ea079da0e9e027bfe9cc3792e9c2c3dfe9c09950e9b67bd8e9aed31ce997a16ce983a793e975df95
  | 7, 64 => 0xf0f072d9f0eb3883f0dee76af0d7c3a4f0ce5c8af0b3cae2f0ace191f09f2992f0926938f083c278f077f399f070d554f057ae7bf03b8f6ef03b2628f034e0bff00c5c9ef0020e40effc07cfefd71aa0efa8d76eefa398e1ef92e4c5ef91a3adef8b4f4eef5a2402ef4ab44aef2c747bef0d4631ef00d238eef68c10eef43aa4eee5a4e1eedde8f0eed01c90eec8132aeebb5b51eeae9e4eeeacca88ee8c8905ee7c0b8aee74e4eeee6a6e1aee5c431cee5619e6ee4c2b18ee392d76ee3293f5ee323decee139236ee0b19d9ee05914bedf1a0f6edec4de4ede984bdede6cd2feddbf5cdedd6a083edc62ecaedbf2526ed457075ed3908f4ed37748ded32607a
  | 7, 65 => 0xf4aa8d17f4aa3459f4a3e523f4a01c68f49e97e9f48ae2fdf477043af4346af6f4310ef5f42e6a19f42884eef41fa9b7f410a070f40e0cd4f40c33d3f403f5b8f401de23f3ddb378f3d524b2f3b80d82f39d1250f385ea3ef3758363f3450288f3411e94f32bc0e6f32aa034f31fe4f5f31f3b66f308299af2fec1a3f2e2dac2f2c938c7f2c2fdf9f2bfcea7f2b5c4adf29ed7f7f293db99f28d64a9f28ce93df2827188f2813b95f278679af26dd267f267c4f5f23749f0f2367628f22a4136f21ef25ff20f4c3af1fa8d85f1f6a3fef1f54038f1ddaa81f1d998caf1d243a8f1c57a6ef1a16cbcf19e87bdf18fe2a0f1639062f10f2b1ff1054cf1f101f0c3
  | 7, 66 => 0xf828041af81d1880f81179def801259cf7fb39cbf7f92512f7f2aa13f7e35e31f7d6bc27f7b10e16f7a47cc1f799c449f7985592f797b82df79617f7f7701f2df7665b2cf7629b8cf75a206cf7515a99f725f4c5f71fafe4f71e3164f7152613f7010e6df6faa078f6eaf944f6e3f85bf6b7b1b2f6b31f61f6b0fc09f6ab6834f6997081f6906b1ff687c4f4f675e53cf6745e25f6642105f65c7ceaf64bca9df647036cf641b1f8f6207bb7f616889ff60fbdf0f5e41badf5bc21c1f5afcc77f59fddd4f59e82f0f5840428f57c9fc2f557a31af54c1924f50efe67f4ebf8fff4e68e14f4cd4226f4c55ecdf4c3e448f4bfb29af4bf6271f4bac4f9f4b7c1b7
  | 7, 67 => 0xfbea167bfbe6f336fbc9f6b6fbc7dae5fbbbf280fba053fefb8c26b4fb868664fb7c0f13fb631eaefb45d941fb4085f0fb2014c7fb195c31fb0daff5fae48c1ffade0480fad54fdffacc2ed9fac80cb2fac6d6d3fac37b8dfab3b4effa90ed54fa8aa873fa856876fa7d57ecfa2eaf32fa25eb9afa23474cfa22157efa1492b1fa0ca7bcfa02dc9cf9b57a17f9b53bcdf97d778cf97b95c0f976eb07f9718777f95f3747f943b3d0f938a25af923c410f91fb24cf91d7fc7f91b6819f902b6f4f9019dcdf8f55435f8e4ae88f8d788bff8d714b1f8d34998f8c3fd19f8be9a6cf8b04b99f8b0438ef8a98b75f89c8cd8f88ebb96f88e71b8f855edcdf85090f2
  | 7, 68 => 0xfffebaf2ffd1be59ffd15cc2ffc1edcfffad4f0affa4cd63ff9f0b03ff9e8201ff693835ff3d6dcbff34c234ff2d0b25ff1f078cfef86276fede73c2fed187e6febc5d73fea80b5dfe9cebe8fe8c9997fe6c2fdefe6b9d17fe53e248fe45af64fe1344a7fdec6777fde3eac0fdd6409dfdcb56e5fdb55db9fda3cd63fda3ca59fd82b236fd823488fd7d3ac7fd66e094fd41a6a7fd417e8cfd3b68dcfd3ace1efd2f646afd28d519fd1128f4fd023889fcfeb7c4fcf80229fcd75dd8fccd712ffcc91f81fcc0fd93fcb581e5fc9ebf41fc9afe1afc8cd0d8fc86716bfc817548fc7e6097fc586f03fc272e5ffc19eb1bfbff49fafbfd3349
  | 8, 0 => 0x117f8575111d105310f09dc510d21cca107fec2310333ffc10032d080ff3de390fa167560f2c21390ec4e3590eb8ce0b0eaa8def0e74b86e0e6f364f0db4e9090ce4034d0cc835e60b6c7c7b0b1fa5300acdb5370ab8c1990ab47d0c0a8682e50a7f31ce0a76f77f09d4320a09d2df6609c074d00931741d089e561108743952083a517307fe429307d98e720787f53e074643240739549106ea94d20697c630065255c9061ada35050e399904eb14c404b12887045c266a043e32af0419bb5603f4f16d03bd77c403990875039086ce038b837e0354f1a0032db16d02e41be102ba284d0254648e022beda2016e6ba10131438600aa4bb90086b7850012e7ca
  | 8, 1 => 0x260e09592448920123bbeb80239092922387811d23758aa423317c97230a1e7522b6f3d82295353b2215779e21a4c6a721535a5b2083415920640ac42023f5f41f88973d1f45f88c1f2e6b4f1f019f701ecf60e01e762a731e6170631e151ad01de052241dd63b081daff8c81cd106f31c4e11bd1c040c071be5dabe1b665e2b1b5222fe1b2d93c11b0674a31a8610321a816d6b19d4539019ce4d1f1908cf1f18c72253188ce574185ece55182f2deb1749472916e3d3db16d3935a16146e5d15ec437c1534440d152c7417151c1d8c150ec2aa14e01fcb14b69fc9147d4bac146ba58e1455233413655972131f7df112b5b6bc122c844c1207bc3f11e4b934
  | 8, 2 => 0x3979907a388d7388386ffe98383b2726382cfc2837f559d337c9c3fb37c2c53c36eebd8f367e2d8c3668652d3597f577359595c535489a2a353b2792347bbf6833e1b7943392d31f334698a13229bb8f32276d6f316f6e0031461a10311f7d803083d80330833624302e58b22fdc50ef2fafa8e02f3483ed2f16662e2ee7105b2eb006fc2e6398882e42e6322d8a75fe2d77520b2d33f9752d0d46bd2d0a40cb2cb759942c3f529e2c0645762bf4ef9d2bda88122bce530d2b777c1a2aafe2612a8e0ef62a3002a72a2e7ee62a2246d82986f63b297d23b629767f7728f9a02128c867cf288b4b63282627982817c8872792c85a2732f2a42649f7a9262de707
  | 8, 3 => 0x482904174820d57c48097d0047f781f847a6f9a947748365473799a047242b2046d2f19546b295b0469e2a3b4691b69f465dff8146572a774629280f4609b0a345b7ac42456958aa4561b8ea448962ae446e740b4425aaaf43f4005843d1633f438f8170432ff05342c1b1d9425f2ac441cbf2d741b5516f41ab531841a6311240a4db71405975404034da114017bc7840171a6d40108e773fe011bb3f7bcc053f72752a3f6f3bfc3f57ed133f54bd343dd5d5d53da1af303d8e844e3d11d7a03cfb59403cf1cf703c9e07e53c93b7053c88bab03c532a943bfafa423bdcb0373ba9610e3b0050263adfe42b3a7958593a547b843a2aa19239b9740939b8e48e
  | 8, 4 => 0x57a7e989579ddafa57558e4f573dc8ce56d86808567d201a565ba5dd5659529c561ca42055db874255cd868b55360c50552a852755222a25551e629654e57e97548576945459f7e25362eec65277639751f6229451bf642851b779945182bcc0516f2ac7514e06205136fe93511df13c510537f450b2e07b4ff0798d4f8f778e4f52fcd24edc839a4e95a9bd4e92dc5a4e740afd4e7341864ded082e4dd2bac44dceb5854d73fffa4d5d3ce54d5aa7734d16b6164d0962354cd14fad4bfb90ec4bec0dd14be1c9b54b97dca04b770bf74b7151294b41f4464affd8894a01d25f49ea2e4849a27765498cddff48ec4b3348be5f6648a7cd49488997e3486da4f4
  | 8, 5 => 0x6794da4f6759829e6707e96a65602ca6652bc9b764b7f46264b5df4c64af2ede64a38238647e74c4646bfa526413d3b063fddfdd63b0c5166399af82630c536962eb56e96264520261f6d27b613f626661333fd560d1580f60b8149060a9e83760a332d4607d5c41607177b65fdc9bbc5fbc9cb25f9bb89a5f9ab9845f7a3fc15f6f3a435ee842765e5a5d9e5df04c6d5dde7a765dd0ddaa5d92aea65d49daa85d3e543e5d3dfeb75d285faf5d18de3b5cb83a9f5c52e66b5b96f8ba5aac02b65a8553de5a6b723f5a6b63795a624b4d5a5e76ae5a3d661c5a018edd59ec566d59a30e0f5967a1315935cc6458e62cec58e0a96458b6b6f858a90a65589c7b36
  | 8, 6 => 0x79bb382479942a16796e0521791712e2790417ae77fa2e81778435dd775d16b177047d2176917042766bfb757609d305759704627582db38755b89d57521ca987500ffc174c6474174b81c4374193d4e73b2ed3b7388183c738270077296cfd071a66edb7192213d7187b06b7176150570ecac9b70c7e10670ab036670855e68701cf62b6fd1b8bc6f1a31866ed989d16eb4dbaa6deae0596daa9d9b6d591b2f6d1b3e5a6c4220756c3d6bed6bf5ffd26b8a0c046b69641c6b3e00636b37db916b0314376a9de1476a780c2c6a62e1f769bd24c56937f48969167c386901ef896865949968597328681bd21c681a276d6811789567de9ccc67a8b2e9679571d2
  | 8, 7 => 0x8a786a838a4c0e6f89f2990089c516a289790a52896cfed48900634588a1b4e588436add87fc56a687730584872939d6870513cb8649cb3d8645446685e6068185d609e585c9ebd585c0d3a98560cba685420d498527401084f8c50f847d8627846ad76e8466218a83ffa38083df29bd83c1c26e835e11b082b4482a81f8872181d80f638166f3aa81442d79813c9c5980ab68478024707a7fe919507fe3fef07fbb106e7f7a16fb7f1f868a7e99044f7e91e4cc7e0b9a187dd934ea7dce62717d7ee0797d68a89f7cf7e8ac7ceaf6287ce1451c7ca2dc937c854cca7c7eab267c4941047bd049db7bc249377b5d56737a97eedd7a6dfe717a63fc677a53ab27
  | 8, 8 => 0x9d76da419d2f2cc09d0e3bc09cfd7a789cc6b84c9c32e4659c2bdace9baf65979b62afc39b474f359b20fff49af766289ad42e429a279d929a18b1df99d4fac3999c28ef99028b6a98c4a86e9885f15497cade5a974650c596c3298096953ee59675e229962178ce958a83f09561625094fa4fe794f2c3df94af5773948e5af3947504949437da8993e7949793c8e8e993894ce8933fa71492e6c5f892db3fb99244fcf89211a0f591fbd15991be052b90cc528d8ffdc2928f9601818f35b2b08ee158488e3e17e68e0dc23d8dc2da5e8da911578d5d918f8cf552d48cca7e958ca592208c8b35178c4386c88bbc635a8b6c703c8b46b88b8b3a584b8aa148af
  | 8, 9 => 0xb20dfb53b1917528b0bf5402b02e3511aff69d0caee6ef2aaebf0656ae2341a8ae12d086adec450ead654d41ad362381ad2cf727ad1e29afad1063e5ac7acadcac656233ac17a346ab8ee0b2ab757b7bab64a9ecab295580ab07e8e5a991ac02a96a2274a8db958ba8c88c08a890cb93a840e5b1a7f78d4da7c2fbaca727ad92a7167c76a6a63e66a66eabf9a6660099a5a19c53a52541ada4a6f237a45dc519a41ffa6aa3403dbea33fa120a31a4d9aa2f8ec46a27d0eeaa263057da1b6e9d2a12ea253a113b3fda0b3da36a06808d4a05bb48ea048909ba024cf9d9ffe9ec49fe78d0c9f875fc69f74d70d9f0bfbd39ed85f909eb181b49e40400b9e0b503c
  | 8, 10 => 0xc5ce18f1c50964ebc4d36ed5c4cc9260c47bbf15c4776e72c44c7708c3c999f5c39ed563c39033e6c38b5d92c346d39ec31dcb29c2e4561dc14197e7c1417107c0514c3bbf6b07b4bee9174fbee785d4beb30845be9e2f70be838e0dbdee6d33bd9a7622bd677566bc951576bc46ee01bb868077bb35860dbb24246abb1d04e7ba59828cba2f7d93ba017761b96c4a99b941d466b91cf89eb9127b6eb8ee932ab866e1d6b7f37ca6b7890a8bb6f5c38eb6e29f9bb6a540e7b686afd0b67b7658b5bed94cb5a232fdb59f567bb5467885b42c17e7b409c199b3f56587b3d702d4b38f9d3cb351a39eb31c75bfb2d2a895b2c6616eb2b3fc0eb294f320b24c59d3
  | 8, 11 => 0xda85ff2ada457786da2ac12ed9f1bf8ed8ae4221d890fd71d8105caed7b780c1d755e435d6fe3960d6e11357d6aeffcbd62807fed5ceaf9bd5c899ebd566e6acd54d1745d4a2c0a5d449238fd4195d03d406a786d3d30a50d3a0fd88d36b358fd2b0e20ed2041c16d1e411f9d1d0e4dfd18ecedcd1509890d10024afd0ac72aed0708f40cfe750e5cfe46598cfb3b4a2cf8e3f7ccf87d187cee9adf9cedbed26cec95c87cdd8cf8acdccf3f0cd62a01fcd0e3977cce29734cc9964e2cc9528e9cc138f5bcbec4a2acbde021acb8c978ecb3f2cf9cad21e93ca9c7d49ca5f74b7c9dccc86c88f3f4fc8478375c79a7740c7916cc1c696104dc67d9e7dc5dade93
  | 8, 12 => 0xf0269217f01a6f86efe909f5efa7ec47ef508a3ceecfaee0ee9ed7b0ee75cb34edf40bceed7b2118ed30ad92ecf4294becbe6c59eb4dbe4deb3c7d5aeaeeebd2ea849342ea479fabe9a74482e99680b0e9784f08e9317c5ce8f8fe7ee88a3dc0e84bfcf3e7d23e51e7cd5c9de68a9263e67efe5ae649d77ce6291259e62198e9e60a1520e5e062f9e5bf2ef5e58e05efe4a5b683e448ec0fe3dfa8a3e370b5f6e31f66aae2bad871e2a929a4e2413ca7e1c61fb0e183165ee112b2b2e0f9ff72dfa49711df7698e7deee2598dedee97ade6f094addbaa750dd53c111dd0ed021dccc598adc9d17cadc70d9aadc4561bddc1ec7f8dbff3759dae2c09dda9e41b8
  | 8, 13 => 0xffda6a15ff531865ff0527dffe7661defe6c4d51fdbdec46fdb8b21efd5b111cfd3fa9eafcee705ffcc79f3cfcaf20ecfc9bfcf9fc026e0bfbe4de7dfbccf520fb45fd53fb2ed2c7fac139c4fa9cb574fa378408f9fb775bf94a11a8f938a25af8921239f88bd5d3f86cc1d3f83a0ba7f74ad286f7338794f6ac8fc7f678a2a8f6642105f65f4c12f615faa1f60a5262f5658a6bf4db4cdff48ae2fdf3f81609f3f1549ff3182de6f30d6975f224e6e1f1d8930bf1d2869af12ca14df120939cf112f692f0fafdacf0c4d02ef0a8d95af0533a38f02feff5
  | 9, 0 => 0xf261849feb4dbe4dd0f9f2e2c9b9d25cc2d4d0bab77b56a7b2d2a895a98d55be972b607f8f3271f6894c85117af0368c6d0235a35e4e04b84d8e30d03fe6b3ad246efac40617a70d00b358a7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xec9900a00c803cc42508019004828c19264200c7189314c84016e1328a00c8031c631053210040000000000034350c058c84018e8828619080315460c9321007988282c64200d150c510c840120a3062990802000014132080e2a861906220080000000000028aa3062990803cc4154830500400001a848901d158c414c84018ca30649908031943145321007988299001200d058c414c840120a1a861908024163105321004004a99007182b201a5150c401e2a186400c80255104c80390040000190031030000003848200
  | 1 => 0xeaa186418880318320d4019006828619042200d0515430c8401e6292a420a8034c6214d415004828602c64200a1585430c8401ce1928299080315430163210079882a9062a008000000000003e6a0a8619080341460c9321004000a19007182c30c80584140186034a421a8020063101320c16386482c64200f650c510c8401a0a3062990803c5460c9321004828aa1864200c70d5320844018e18a0b19080341431443210040000108011006741432006401000000000000905430c8019004828629086a00d050d430c8401
  | 2 => 0xc0a18a219080241430c831100482c621284200f650805909401a0b0a86190803856310942100618c421a03200b201a53105401e2a180b1908031c324c80190071ac621284200c1518324c8401e620aa421a803c1631094210063aa0a1864200c70c532006401e2a18a299080341430163210060a8c18a64200800000000a10084a3064990802416150c3210068a8629086a00c350c320064018aa1864108803cc414c8019005908c1a803200f650c0590d401e0b0a86190803d5430c8211007b26402c64a00f648405885401
  | 3 => 0xe6212a420a803c5631053210078a8619062200800d82540e3058ca18a219080341430c8311007028619003200904c83500640186a3064990803414150c32100782c620a64200c3006058c84010000000004201c5430d4215004000a99007182c3518314c840182a180b190803d8324163210072a8601407200800003200e20684034a6212803d941016415007b26202c62a00800000000610020a186400c8034943148435004000019001102c6518314c84018ca186400c802414150c321004000002c64102800c835002305
  | 4 => 0x22a6401c602006050c018c04000d282641808010d4300e3010020a6a0146020000000104418000012a07102800c532012301002828098860200000d402881400caa0a07180800000008410700082829906020000041048804006c10242180800003001220500302a29906020000000038418006c12a071808010c058c83010000003024402006050c028c04000000064081800c800812301000006401c40a0063105038c04002a99007180800c53100230100302640246020046454028c06180d28264200e050c514c8401
  | 5 => 0x3026401c6020042016424c040000290869028000003884200000000001c206000000000000400000000000380185425083010010a420246020000002028814006a9a82098080000324c8205000000102440a0060548304c04000301c09180800c83500630100192861906020043006028c040086190031808011932012301002820b190602005054c424c0400829900118080141414c83010030a8480c60200620c5048c04000501c09180801143200e305000000019020c000000e048804008c990051808000000084100
  | 6 => 0x8264024602004150c320c040086a98849808004142406301002320a81c6020006454038c0400ca81407180800c932012301002828619060200324c8008c04000100c05180800063500a3010020a0702460200000d420481400ca20a40980800413100a3010032a8619060a0006016320c040000000010818001a5210d30100000429084000000000000014008c98801180801050180e301000006499040c00104c9320c04002080c05180800c8058c5301000000002420600320d4028c04000019009102801415210d301
  | 7 => 0x232429086020040416320c04000018007102801944340a3010022a8a01c60200000c802881400ca99007180801894350c3010022a64082602000000002840c00c41820918080185430c83010020a010146020042495038c04000001407102800000080e20500302820146020032006048c040082a8a641808000053109203000004090040a0032515320c0400000002408000041425083010021a0a00c602006250c320c04008480403180800414140a301001900301c60200604c4048c04008602c869808010543006301
  | 8 => 0x10548314c0400629900118080115058413010010a8610860200604d4204c0400861900118280115450c8301002306499060200354c8200c1400c4a1a6418080115420c830100232a09906020043402038c04002098a6418080000500c8205000006410040a00404c8038c0400641a809180801414348430100218a418a60200464d4028c04004aa2a07180801943040a3010020aa418260200000000384140020a1a07180800c5430c8301000006a102406004350c320c040000212641028011932006301
  | 9 => 0x20a0b19060200650c9048c04006401c0918080000000c810500082a22126020063109420c04008280403180801950280e305001b2a099060a0006006028c0400641a805182800000281220100312829906020036454028c04008481407180800852100230100302861906020031515320c04000d1900918080041430c83010012a0301c602000000020440c006c82c8498080101504c8301002324201460200000c804880400c418a0118080000304c02050032a8619060200460c5038c04000d0820918080081520c1301
  | 10 => 0x302a21906020010416414c0400a0a12641808018843406301001920b19060200104c8310c04000c8a809180800c5404c430100302a621260200460c9038c04008a80407180800003000a20500082849906020046416434c0400ca00403180800954040e3010030264014602004550c320c040020a2a07180801053200e301000002099040c000000042440c00c622a421808018c45485301000300301c602004540a038c04004aa0a071808018c5150930100000a418240a000000024440c0020a1a8618080000304c8205
  | 11 => 0x3026201460200324c8008c1400629880918080141324c8301003028a1906020042508038c04006c1020918080099038123010029aa62126020036095104c0400828140718080018018123010023262a186020026514018c04008480c07180801193100a30100310868246020046495038c040042a18641808018c424123010021a8a81c6020043016104c040060990011828000205905301003108681c602000180a038c040082a08051808001a520c53010022a8281c6020051544320c04008c988071808010932002301
  | 12 => 0x282642086020045514104c04002c9a809180800c55310530100212a4182602005154c424c040000202641030000203812301002326a1026020000000028414000d1a840980800c800806301003024202460200624c5320c0400c09900318080141424c4301000008699040a0031416320c04002a99009182800000281220500318a4a0a602001040e048c0400829a840980800001500a201001320b21a602001050d048c040020990031808001a454c4301000000000c20c0045406038c04000012807102801191040e301
  | 13 => 0x31884804602003200e048c140000202461030011931402301002322a01c6020065081038c0400c2a1842980800000488c20600292a421a602001054c424c04000011805103000c93200630100000a099040a0010515314c040064a0264180801010180a30100282629906020036141320c0400a4a9082980800000008c1060012a4a01c602000014c424814008ca8864180800852100e30100212050246020065105324c040086290869808011935012301000004001c40a0026416314c04008ca8242180801883140e301
  | 14 => 0x192829906020041406028c04004ca280718080109018123010021a6a014602006550c210c04000702c829808000602812301001900a00c602006550c310c0400641a820980801093200e3010023262024602006050d104c04008ca98849808010d4300a301002828610860200454c8210c040000000050830008125041301000000b20a402001050c038c04008482c64180801883040630100318828146020063105320c04008ca826218080141510c830100000409084000026454038c0400ca2120718080000048c8206
  | 15 => 0x18a62014602004350c018c0400caa10641808011543084301001b04081460200050c8018c0400c422a60980800953200e3010021a0702460200414c8410c0400c620a031808018142441301002320b182602006210d008c04008c1a8031808018c4248430100230629886020021501210c04000302c64180801815110930100232208246020042548414c04000019060102800415210d301000342081c6020060545430c040020a8886980800c8058c13050020a050246020040548314c040062a02641808004141485301
  | 16 => 0x6a81440a0063505038c04000018a64103000415150c3010020a0302460200460c5028c04008c18a64180800004540e205000006a024402000694c424c0400000000288300000230022060020aa418a60200504c8310c040020a1a62180800c5414c83010020a8a81c6020000080048814000008246103000c8058413010021a010146020031509310c04004c82c64980801183540a301002126a1026020025509038c0400c49826418280119520c130100082868146020043145320c04008a99062180801195210d301
  | 17 => 0x820b1906020000084028800008c82c409808011831406301003188a990602003600a048c04000002a071028018d415043010022a2081c6020032016324c04004aa1a071808011935041301003024201c60200460c9028c0400c4a18641828010d008063010022a6a0146020063501038c04008099003180800191500a30100232420046020036016320c040020a1a03180800c1350413010021264024602006214d414c04004ca28051808011903812301001b04080c6020040416104c0400c2a2864180801191540e301
  | 18 => 0x1b28a01c6020045514320c14008c9aa209808018835441301000006400440c00104c4048c04008c00c07180801154500a301002080b20a60200460c9018c04000101409180801814144130100232209886020045148314c04008681407180801053201230100218a2190602001040a048c04008299003180801150080a301001900101c60a0046441028c04008c902071808014132084301001aa6420060a0000816320c04008282c20980801814300e30100082a2a1060200620c5310c040064a1264180801090180a301
  | 19 => 0x232a2990602005050d320c040084a10031808018c4240a301000346402460a00008d4028c04008c9920118080041434c83010032a641086020032016324c14000d2824218080109520c5301001320b18260200104d4028c0400629906218080000250122010030a8601c6020045548304c0400a0a024218080109314c8301002326282460200000800288140020a2a64980800d9514c830100230a099060200650c5048c040080882071808004135012301003188a902602000694c414c0400861a8051808018c50509301
  | 20 => 0x3128a9906020041402038c0400c0a08071808000a059053010032a8601c60200620c5018c04006ca2803180800551500a301000828281c602001050c310c04000002c8490080188454c5301003288298260200314c8018c0400208aa07180800c4058c530100232428046020000806048c04008a190071808010d0180e30100082860146020036016414c04008c908071808011925041301000828a90a6020010406048c04008c8820318080119250063010020aa621260200620d5410c040086990011808008542484301
  | 21 => 0x21a0b1906020010495038c04008c882641808000e35012301001826a1026020001816414c04000012801102800c82500e301003026a10a602002550c038c040084990031808010c32084301001080b10a60200464c8008c04008681409180800414300630100232629886020031016104c04008482c20980801014540e301002320501c6020010515320c040082a90869808001a1040a3010021aa41826020032002038c04000001c0910280115450c5301003280302460200104c8038c0400a0a1a62180800414150c301
  | 22 => 0x2186418860200434d4204c0400848040718080119520c53010028284908602004150c038c04002098807180800414240e301000040501c60200614c8210c0400c428286980801812100a301001b2841906020000081320814002081407180801193040a301000346a02460200454d4204c040084828031808010c0280e3010012a4a0826020046485038c04008680c09180801192101230100232628146020001816104c04008699007180800d80280e3010012a0101c6020063509038c04008c928071808010c35085301
  | 23 => 0x232648246020036508320c1400000004008280115520c5301000040301c6020046006028c04006a9a80518080141454c8301002326299060200104d4018c04002080c071808000015012201002324a88260200464c1018c0400c0a88869808010132100305002180301c6020062501028c04008602c641828001a2501230100212a421a6020032016414c04008c9900718080002058c8305002026a014602004640a048c0400c0a98829808018c424063010018a869886020062505410c04008c182641828018543406301
  | 24 => 0x2320b18a6020060548314c04002a882071808011935006301000828080c6020010509048c040000118031030018c424c8301001820b19060a003250d320c04008680c05180800d8058c8305003026410860200354c8210c0400c0a2864182800000590d201002324080c602006150d430c040020a906098080119058c93010023242824602006150c310c04008c19264182800d54300a3010008280988602006150c028c04006a990821808001a520c130100182a620a60200434c8048c0400808820518080141430c4301
  | 25 => 0xa01440a004040a038c0400051a80918080189404c83010021aa620a6020036416204c040020a0a0918080000000c01050028a8299060200650c5028c04008aa286498080085434843010020a8201c6020045501038c04000d282621808010d520c5301000000a01c40a00434c5320c04008a82c641808010c2500e30100318828046020032002048c140020a988298080119304c8301000000000420a000005403880400a6a98829808010c3200e30100034a2a186020015454038c04006482c641828018543006301
  | 26 => 0x1926402460a006050c320c140082a1805180800c845006301000828481460200464c9018c04008080c07180800063501230100282a019060a0043416104c04008481c0918080119324c8301001826402460a0006915210c04008aa18621808018540406301002828099060200430c8028c0400c4a0a0518080101320413010031a8a99060200414d4048c0400ca19205180801883040e301002126a01460200450c8018c0400209a840980800951040e301003026201c6020062145434c040062a1862180801894340a301
  | 27 => 0x6298840200000c90188040000282421008000010505201000008482440200000060388040000212011008000041504201000004a01c4020000149414804000022a0710080000000c11050000084a104020000141320804000020280102800001040e201000008280440200000c8038804000021842900800004150c20100000209884020000114320804000021a86102800004240a201000006080c40200001083208040020a1262180801455210d3010023220a186020063509420c040084804051808010d32006301
  | 28 => 0x8088240200000d5104804000019001100800004240620100000a4a184020000014018804000010a64100800000010d1050000042804402000010d42480400002186410280000454c5201000006480440a0000101048814000018805100800004540a201000000b10a402000004132080400002828610080000001091050000064814402000014c42480400002906090080000324c8201000002090a4020000006028804000010807100800000080e20100000808144020000002048804000021a051008000000012105
  | 29 => 0x429084020000109008814000018264100800003500a201000006082440200000020288040000082031008000043412205000006481c4020000000048404000018a071008000041441201000004a81c402000014542080400001880110080000454c8201000002a8144020000148314804000008205100800003208420100000a2a18402000014d41480400001026410080000504c4201000006a90a4020000148434804000018a641008000005841201000008600c40200000d502880400000aa091028000032006201
  | 30 => 0x8481c4020000144424804000021a07100800000280e2010000064208402000010d414804000010207100800004500e2010000084a0a4020000016320804000021a8610080000404c9201000008281c402000010c038804000020a841008000043406201000006a102402000010502880400001022090080000450062010000084a1040a00000d4214804000010a03100800004300a201000008619040200000c5028804000000403100800004040e201000008282440200000002044140000282821008000000101105
  | 31 => 0x848824020000105314804000022a641028000045441201000008a9824020000055038804000021a64100800000540a20100000628244020000101028814000018807100800002550420100000820144020000109320804000028a6410080000404c8201000004281c402000010501880400001024210080000304412010000042024402000001503880400001906210080000404c52010000082992402000000032441400001aa841008000045484201000006280c40200000c9048804000020a641008000035041201
  | 32 => 0x6081c4020000108008814000010a0910080000454c920100000a6a12402000010d3048040000210051008000043402205000000b192402000010d21080400001a8031008000010509201000008080440a00000c8028804000020242900800004000a205000008080c402000010d048804000029882900800004200a205000004a0824020000081048804000022a429008000043402201000006aa084020000094018804000012a20900800003040a2010000020a1a402000010d028814000022a62100800001050c201
  | 33 => 0x4080c40200000414208040000228641028000000002106000006420040a0000081038814000021064102800002040a201000004a02440a000010130480400002828490080000434c4201000006a9024020000105204804000020264102800004200e201000008498a4020000108018804000022820900800005050d201000008a18a4020000114008814000028886900800004100e201000008a1924020000114028804000018809100800004148520100000640824020000084028804000021264900800005150d201
  | 34 => 0x809084020000081028814000021242100800003040e20500000628044020000041314804000021a649008000035484201000000b102402000011520480400002828290080000058c1201000006a00440a000011402881400002180710280000254c42010000086882402000014542480400002280710280000324022010000086188402000004132480400002928690080000058c5201000004082440a000014432080400002124090080000521052010000042004402000010c210804000021242900800002140a201
  | 35 => 0x822020000000410404000018201102800004240a205000008498840200000c9028814000020007102800004200e205000006081440a000010d038814000021801102800003150c201000008081c40a0000109304804000002809102800004540a2050000086902402000010c0288140000192861008000042412205000006482440a000010d21480400001820910280000404c420100000609024020000015028814000020a609008000020402205000008481c40a000010d31480400001a809102800003240e205
  | 36 => 0x1001050000000202202000000042041400000000708080000000c8101000000018a202000000002840400000008288080000000c9101000000000c2020000000434404000000042080800000010c1050000000188202000000021440400000008608080000001091010000000102202000000000840400000008408080000000c1101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3a0340e01b0340640c01702c0540a0130240440800f01c034060020160040500901001c0300500800c01001
  | 5, 1 => 0x6e0d81a8100200d0198230640c40f83005e0b81682c0560901502905009c1302504808c110210400200f81e
  | 5, 2 => 0x9e1380904d09812c250250921040d84808011c2304508810c210410361001f83e07a0f01d83a0680e41c010
  | 5, 3 => 0x3e1a0008670cc194320240c61880f8610c017c2f05d0b81702d8240b4164080580ae1582a8540a614828850
  | 5, 4 => 0xf81ec0007a0f20303c0100ee1b8128760ea1d0398720c21c4350340e01bc128690dc1b42206c0d61a832869
  | 5, 5 => 0x408800f01fc3f07d
  | 6, 0 => 0x10e2704d89a1322604489712c2544a0931242444808f11c08c4688c11222c4508911021c4308510820c08082
  | 6, 1 => 0x1642c4118b015e2b85688713e2b05581015408c54823150194538a614a0484a0a4146288508a013e2781289d
  | 6, 2 => 0x20318628c417c30c518c21822ec600bf17c2f4080bc176264080100202e8500b91462e05b8b616a2d059823
  | 6, 3 => 0x4635c6b0d51a80d0698341a4040688d01942ec678a01860406701019a330080cb1943244484c112320638a0
  | 6, 4 => 0x112248448851ca0d0418e41720d05d02304638c710651c2380118bb11c37c6f0dd0023704c8191b63686c8d8
  | 6, 5 => 0x1f02ec4c8f70463d84f0f51e83cc260f21e23c0778101dc3a0488891da3b0758ea1d2224518cd1d031c738e6
  | 6, 6 => 0x2103288390620a28c820f120628c810b120221c651001fe2345a0b61fc3f47e0ab1f4304328fb1f43287c8a0
  | 6, 7 => 0x232418080232224605011722c454598192282801a0c618a44c4a1122224408790e17e434860f121642884823
  | 6, 8 => 0x24a490711230204880c8340244846691d0464800811f1b42305d0d61aa08c708a323c30c8e91c23646800861
  | 6, 9 => 0x23e4c09782325c3bc328ca2523789692c1464ac951292501a07311f02008c9391f24c26808094068328760c1
  | 6, 10 => 0x10e5004a13f10e0409f13d2784ec9d1391e02805193826e3c0081361284d47c934266004990ee1e83b047131
  | 6, 11 => 0x2461945b04c222534608a01765308f8a2296528a48ce1e0040a41471ae518510a028a510a1908032508a08c1
  | 6, 12 => 0x2b230c8e958106480ab8ca2ac554aa02314008ca9861046548090a023c040a8823178540a791a29c28c6393a
  | 6, 13 => 0x2c8040b18a302404059087176538b10102c2580af95e2ba040928961401cc080102b855c0802329656c6f15a
  | 6, 14 => 0x1723789e16c2640403296b1864c0ab92f2d45a4b40ca0200409b1292ce4b4501661402a00812b2ca13050012
  | 6, 15 => 0x2f25e0519771445d8ba8f61402b4500b30205d04589912c5ccb913d17447cb88f62e0328b78a32dc5b45c882
  | 6, 16 => 0x30e53cc31851cc0d0c2183020608c09801465fcbf17d02008c4817a2f85ec1a0230c22e8328ce2f452008023
  | 6, 17 => 0x1e8658ca887328508c99922ae644ad99031e50cad01015a5c80806c19a20cc718d318264c598a312514c40a3
  | 6, 18 => 0x1042e41199e33a224800a002043cce19b11c24c5c9663343c47596418e0405a1991640400815f33065c0918e
  | 6, 19 => 0x19a69cd3010046040329a53482d05186102068cb78f63442305b1650d80407b061342224080a910e2a0d019f
  | 6, 20 => 0x203205d97f0465f4d98873644d0d89b02f82ccb71af35c1a0d69ac3565e07b1aa10e5d8d48b902008c7b1a8
  | 6, 21 => 0x3806fc1a11f1460d0df1bd37852c609bb3742801a09d37261cdb185370048db8bb36c6d41a1b41466bc478c1
  | 6, 22 => 0x202e4e51c9390224261c738c2e4e29b6134710118c130670c8f9c13846382619537e30c5c99432470430991
  | 6, 23 => 0x21e004081d100a7407604c37e4089e0ca25e0405e0bb0c273c08089380194e70d939a0401181002035ce61cb
  | 6, 24 => 0x2008c569d935421c838b41b0760439d73441841188d24c224eb0a33aa750119d30d8748d001004667c5d134
  | 6, 25 => 0x132328f08103c077cd788f3bc08cee81013e7701182313476c8f9da3322f0d709429c224921ab144250d413c
  | 6, 26 => 0x687acf51c13d2040119bf3d0280f38233cc664f28650e6500118993c878cae9bb37422cf10f6176274db1aa
  | 6, 27 => 0xd07d4fa1f316c40c518ba032364f818a39832cf90b93e27205d9f017628c009ef0c27b8f68233d808c44810
  | 6, 28 => 0x1164fc082001307fc469fe1280405d9541ec7f4ea86510e7f0cc1830467ecfd1f93f03d80c9f03027dc719f6
  | 6, 29 => 0x14c51c0811f02082409208068194118231125010381940c8144c0ad40880d01089020804898d83b00400818c
  | 6, 30 => 0x172329098101762dd091e94228401199141e3c50720d146774d520c17a82ca6034220828ea89410a28c818b6
  | 6, 31 => 0x46040f821e1462a0261f2274874501ed4380410d8a01828690b0252867a10ca183ce85c5d21642a440c6a14
  | 6, 32 => 0xe6718a02230d8888958ec0d82680c8103fe2e5108123f428c080a33f67e4fc1ac1c67350b15c2788810f8bb
  | 6, 33 => 0x1128a06f22713a040608b014c51d132093580404788944a3d8329f61302504a2241282d80814704604060810
  | 6, 34 => 0x324f0c19891748c4a281016e8c05d21245e8b89322d3228b07d22b1ec8a85e8b41402e4080f60c24d0a1a29
  | 6, 35 => 0x42e2d11d81023e2f4b80340468e91c84c3528e043a3746c0411aa3442c8cc080b40c23347823222e2e811887
  | 6, 36 => 0x24c88451a3f2048f87b1551346945183415a040909aa17275ce301019a554500681f42386723d29a3311e0c3
  | 6, 37 => 0x176040e31340ca040518ee1722e4a908f48c08c0813c48a7e0260b028e88cb392b48890c51a4216828d20a40
  | 6, 38 => 0x1860405001049a22d260c12805008b86139a2248124b49492432a4817291c668231768a0608a52dc0404e834
  | 6, 39 => 0x4982252b2550327092a25317294928a361722e8a5a504662e83088902035d0c86549e700dc1430202e927010
  | 6, 40 => 0xe69853025f4bc0d0908fb21e5c8ac909282094eaa5d4b80d0438ce14696c650c34b4964119401982e92c257
  | 6, 41 => 0x4de9b936a6c4d69a9349670c290c119964842e5340104ce0413308943a041328a04c898c080194c46d076065
  | 6, 42 => 0x4f4040ef9cd3bc224d993c0c29e53c27714647c0811f4ec5b0a70ee4ea7353a2734e43c0b62684e27a538023
  | 6, 43 => 0xd0964e80101762e8a028529c21d4216c50608d3e9e9124a08082815009fcba27e4fa3d85a08e1160413e27b
  | 6, 44 => 0x465c8a30ba182719478cd51c1312e06c14028d4698a020a31458ba2582ec8810351486544a8850e441431c2
  | 6, 45 => 0x203c00c83452430c472571465e1318101f41a0cc1b45283d8608b6526041490bb42ea444b19302034948010
  | 6, 46 => 0x1e09d539a7223e08ca729d538250082684e2040c3a9b5347a50c89a0e60411b0c10d8a654c16252ea5851a95
  | 6, 47 => 0x1126a89301042008cd616f0462813d2a23060409e1ac542a803981053e3493b81012c3294f1432201a0e6873
  | 6, 48 => 0x9845d548990202ed540230204f0082a716808c448c306837c4488954ca9509812280a909e0ad176a8c65089
  | 6, 49 => 0x52264ca8aae140a40080a038cab45e20151a08cc5073380490ff2ac556aa8080231ec040080101105ec4c8e9
  | 6, 50 => 0x2c4aacd283414645d4911f3043e8080a51565d832810176a507b02321400432ab2020ac5582af28622450073
  | 6, 51 => 0x56e4d81281056c0d11f010020898008f604608cfc8bb454ad41a0ba3001955a0100e6a68d50c138cacc34298
  | 6, 52 => 0x57c6a8119ac57aaf00808921e694080c311c23811889068734c1abb1d6498672ba57222411810020258652b8
  | 6, 53 => 0x46b1c32a5b11020c082c658a08d0c9631bc5ed622c314008ca58df02071954083020b096084c020b0061abf
  | 6, 54 => 0x488acd6483438830c080b92483d10e88c590040308a02ec2893e0cd12832933a7c2a230d570b40463d850089
  | 6, 55 => 0x6806411ab72ec4d9660ec5969f8080730462649186121e040a40340202256522a0ca914588ba4e095c9b0ba
  | 6, 56 => 0x202cc919cb3e49345dad01a4b3c08010582460082ce2284e0be2cd020aec1194e166460328a33d0450608bd
  | 6, 57 => 0x460407e0e2588b0c340bd146b58080f022e0416aad41b2225698615a4734e31401682d8580945a22255f034
  | 6, 58 => 0x18685d6ea20258b707b010046b6c0819e25e1856d2d925a248502c62048ad6c0d729c4090c810188040082d7
  | 6, 59 => 0x488268502e41400411b9c45cc2d0082e51aeb9171ae20200417089a17227d700ca1282647aa7c5be5016f235
  | 6, 60 => 0x14ab94ddaea032040118f6258ba49d2cb2aa338448f15d004091ae738640c3408e1c20409b0600208a8080a3
  | 6, 61 => 0x2b4605688830203c0118235e2a0ca72f0020040080101742c1779fd5dcbb57208c5d8bac5f8a336a4f09d28d
  | 6, 62 => 0x5ee1950608e286310519cb5aebd87e0a05eab597a15f22e40d799405a808d792aa5a63e86508e1820401a061
  | 6, 63 => 0x683ac50012020064e02ff25a224448105fc2585cafd5f8bec398651ec2b56cafa020224412b2020be47b2f8
  | 6, 64 => 0x1e828c3082e27ac1582106196319723031947014b9e919a32450302206c04438103d21800823a132194c1b00
  | 6, 65 => 0x3f4c2408308112224118a3174c1c3981002008c081091ac40cae21802026d4f0231742814e8a360c0d04d109
  | 6, 66 => 0x296c218919906820d88b10098040ca0b90c23294a30f61c4906630d1e2c3185a19162c281a0bb30a734fe8f0
  | 6, 67 => 0x1b44b0a00f61182817d86135cc5d2731662a59c1a0f6628be4749b302049cc0a0c172bd8080105eac4d7d2a9
  | 6, 68 => 0x60ac1051a5a1c8041448342462e4748bb0460418d0fa632c605e8ba4aa1951d02321e2cd7b98312867c4a010
  | 6, 69 => 0x6405e41197828c0d18f8611445718f0f33ae2d80831d0c2c494e892638c6c081461288644613d14698c608c3
  | 6, 70 => 0x118280080cd2a018593b0d322040118ba39a08c0c8ba64cc951f97d11245c081fa648c8c5032243e3a4a3b21
  | 6, 71 => 0x1740645d06817204032b130c23d008010544c499488e3aa0419401048ca6c448ac140184ddb052802ec0818c
  | 6, 72 => 0x1fa0406b86c65c041968340e2cb04a20f49c2cc30aa634a364490a05ca2fd959a5046ca8a08101d892169894
  | 6, 73 => 0x2ae75d8e95766a51d9a065494ccc43a8e04618411a5a5d2cbd991231682599881050ccc05d32f132224a192c
  | 6, 74 => 0x45828c9ea3f272040c088914028c5e961068ce59c15b10ec88e809d66e608a71780c22804b31e0200419b0d7
  | 6, 75 => 0x1282ecea8ba4b8d00f433f5f0754341831749185814556c30c5daa567c50c5021d1d6cf59e01054acecc133a
  | 6, 76 => 0x20b05528ce04644cd60230e6a09a28b9688a989e2e517e85cc62a53e428c4d248020d0c610b36847b5a0aa2
  | 6, 77 => 0x1f45bc4217c29c52972b4b046d28439e6324cc58f0ba020d24c0ac3268d21430a0046d1c1198c68c700fb0ba
  | 6, 78 => 0x202e411940020d4852b516a05e1a793a0023d1a7336140224ab8b9020280dc34d1b0760328106982300808a
  | 6, 79 => 0x1ec2ec44b55132130518b50c22e8ff3541682c85d0651602519d2121768b0783331722803082502064451b53
  | 6, 80 => 0x6b8d6c30b5a0202e8e0010686308118a216c281ac8be0463d1ac0106ae6652c12c4b85d0263560242c0ba861
  | 6, 81 => 0x6c0048438894b80406ca1f19462c6b8651400406a0896be040e735e50470c438106ba341a28c36883789221d
  | 6, 82 => 0xa18b336a6a9b2865442064519e643ec79b2349068b0db18106c4d2044b6129437c30810
  | 7, 0 => 0x46dd0119836e6dc9b88345a408db836f2780d1b709227830db6b6c6d6da88fb6904608db4089186d9c7b366
  | 7, 1 => 0x20e0c343817042edc08cd700dfdbf37d13208c780686f8dec5a37a6f208c2636e6f0ddc510236ec239ba810
  | 7, 2 => 0x20ce3c1181971c328a50bd6dee342638c42ee2ca5065112e29c4b88278e1c11b86068e148f83417230493384
  | 7, 3 => 0x68e741a11f14447dce08e020e6dcd0ba73206445b98046659cbb96020e5593b94032e4dc9010722e40650ba
  | 7, 4 => 0x720ea5c48ca750e9dcf91f74c0d1d2810046e90493a3744dc811b8870cdadd0ba027808c4939f174e79ba034
  | 7, 5 => 0x758ec808395764e2878143046de9d891f046ec07b0f6254ebc9e3ae75a329d33ac730501d58ca7541947b099
  | 7, 6 => 0x68040118b902028ddf3bd712ed4933bc776e89dd023772ee1dbb70046ed9c001975aed4e6bb476628c65019
  | 7, 7 => 0x32f18118bb20cf15c203478847c651881744f08336b6d44d0a18b47862d9e1368020f05e03666fac9c7ebbf
  | 7, 8 => 0x39af31b30ba5fa0d1c40f179604065023020e701a3ca03208db58196ee0d07837378adc5e4819790e701a3c7
  | 7, 9 => 0x14630c930a3354f3d0bbb319a418080b9268e1c11b7c79c47c5d3866dc0409e0105e808c1a0b979ae045cbb3
  | 7, 10 => 0x7426588313c6ee281bfbd573808de0b7220c419ea0347a60d1b80191ecf41e9019124e8461bbc7a2f1dc6bd0
  | 7, 11 => 0x203044d0f673ce10510a27aef59c10100683281a14a020df5d30ca17208c50034268df883397032dbccb023
  | 7, 12 => 0x32ce948338974e7347837a02006411b38146659e089a6f83d9ec810098239e706864ef5952bd802008c118a0
  | 7, 13 => 0x1ec0d1d9b38772dd5b71967b60649e36f032dc0833b675c041d6bda23e08c0c81023e2e8650197582e89a019
  | 7, 14 => 0x46329d30a202047ddeb8d278281da810020ee8653bc2780649e3dd20c500083b9068f5847023186041ee0bb
  | 7, 15 => 0x39a47c1a36e32c08de40196e4f1df03df280249e293c6d6e19c0023268e99e2b7219aee5ef2fd77e60c44934
  | 7, 16 => 0x7c647dd989a77e041d68ca7c41305c8235e8328a1bc473847c1181011cf2811b7071008c9e087068e08513e1
  | 7, 17 => 0x3061857eb8d0200d1c801972adc8080341e0e19c23e67cae31f23e1068500c60237302e5d18ca032f71e69aa
  | 7, 18 => 0x39a065db0c317a0400cb6b020f7df43d57ce62045926020f049e0340462d075bd3748f09e81cd176248c1834
  | 7, 19 => 0x174e01eb38023ee01ba3d323e2e845bd664edc811bed78e9c0c0bec7b0329f58687d44f05139a020281f48bb
  | 7, 20 => 0x1d2499c70617b80408336e1720d1ed9ac3060400cba474cdd5f7bad1680d1f707306847dd08340202e41a3a0
  | 7, 21 => 0x9828dce8340e6ecdd28346e428dbd03464ef1c118197747341a14a772404653f132c2e9f83d5020da08fb38
  | 7, 22 => 0x204f0650a2172e35f93f57e8334448ca75c2cc4581078a21dc1be073ae645d11f7e6f10c18347e4c9d0b834
  | 7, 23 => 0x68ecc0c810194ef1fbba339a6cc0cbdc068040c082306806593b8870cf881a0920680659c3c4174fe1fbbf6
  | 7, 24 => 0x6f40d08f8ca6f030df00b97f6e09fd010020ee5f83f9068dc811819780ec1fcbad132659e7bb3120280d9983
  | 7, 25 => 0x186e65ff0b91120400cb943182ede3810782c9c0c81932ce20598f674847db83277fa329d03d36fe041c1bfc
  | 7, 26 => 0x80647c448bb6e0335d0c0220cfb408034069005b593c7084f02638919408e000bb7d42ec9e3957fece1f4823
  | 7, 27 => 0x1720d0650ca046e0dd0370174c41c53d923e08c1a4037001cdb98107862480cbb314660c1a38d10e04202c04
  | 7, 28 => 0x708f90cb2950320d011c091124a808408144e39c13c873428de3c08032e2044b2780e5284481080cfbde9ba8
  | 7, 29 => 0x728e74083b3738dc85d37a27828d5c9067602806536871c2cc5181011628c080a3766e8a0640b814ea04b39a
  | 7, 30 => 0x1942e4930657a6e81f901917408c493ad78a60dc00f6068f980801964e185d80f602047d7e8192780647b0a0
  | 7, 31 => 0x77904011bb3046fdc1a40f6e62e45cba278f03811b8a700e9606b89194ef011819068ce050034278239c7019
  | 7, 32 => 0x11305451bae7f228dbd0bb0680d20a0f173a08dd68ca10edc00841310f04811c1171c2e49e0997b8ee89e3a5
  | 7, 33 => 0x54a4181a0cd112de411823268e11de3e6752ee5cebc17ac0405db7524cdf5f081974060dbd0196d8491b5834
  | 7, 34 => 0x7b305dee0ca42e2241a38d068040830ca6f02cc1a3277f6329e3c166d63d8930c31944f1dfbd114460e07934
  | 7, 35 => 0x23f06461bfc068064119aa032d9c083ce78228c9e3f1020734340ba0470605003432cdedc5034068c41f08a0
  | 7, 36 => 0x74502c080ba6e43d8083a86fa3340cb8b760f91db38874ce19c740f750289dd3b41940d0519cd17506865010
  | 7, 37 => 0x838e7593810278dc99c327172f5411b9f20c0420db8a046e8c119066fedb8448b978008c9e023786e69c50a0
  | 7, 38 => 0x70c1a00c88e6e86a80801924c064e5c2123e735db3d60470800c924396eb411c1f7b10785d11f021075de3bc
  | 7, 39 => 0x23e041e5c2279c08dc53ba7b8658830a077228dd98f6745054080b978f02c5c834802e241a0ca06841851b88
  | 7, 40 => 0x278659bd0ca84af140cb7532cdcdeb019182e697eb6b020419e00106dc2e808373848dc2068230202ea11bad
  | 7, 41 => 0x1940d09a37439b0a6143b60680641a38484e0408342623ee349e0107742e9ea8991e0dc9dc8b97acdddbe8bb
  | 7, 42 => 0x72a0d20b81020c0640811011628a008a06e6041e793c85628dbe0ca06822de2a7023ef1dc33c07670a9de2fd
  | 7, 43 => 0x710e19c719678d0b4118ca020e19d28346e4de811b780462e45b3865fa2ec0cb6f82a08c0cbc1172fc61611f
  | 7, 44 => 0x20040aa3c571460c5dbf2032e91c682378d0b9b73c074a3041a3a8176fb8618920e6f81d313c716eb593834
  | 7, 45 => 0x146f580c81980c3d85181012c2e45cbba83af0dc1afd838041bf39d146eb850010068dc9e913c047028448f6
  | 7, 46 => 0x8620d030b7f772265d2b9e860e24080197d5005f842f7b6dadb9819020e90080a239a065e78b40202da103dd
  | 7, 47 => 0x17485dd437874c0d051b6e23e065c0034780eb86532717a1cddcb69740e981a43312d0c8c1bbf0200d011823
  | 7, 48 => 0x84c21c1a3fc0460d01a3c50323280cc360203d9f3819194ddccb43584647c9e3c56f4f39d6c34790e9811bc7
  | 7, 49 => 0x6dc08dbfbd7116f1c618ca23e3280801912441860bdc6e4ecddd13464e4d06532777ef3db5c3765eecc1a3f0
  | 7, 50 => 0x6dcef5e0b8911c0d1bb83480663d3811f020065d8bf1020041528b670cf30459830200405c84c870e25e5be4
  | 7, 51 => 0x1742ea0401939aec1f30a3187049f80b9046dc88fbbc140ec1d73ad03208c5d81032c2e5ef89a70004050382
  | 7, 52 => 0x32dd4083e385a4f1eab962684f1c710680cf1993bc2748041d2beb750f1c3438081ae04080a232c6b00c93c
  | 7, 53 => 0x46f09c1810032224081cd146225e7b9d7ac4d1bab7232c0405dbe371cdadf911f19adf9dc91f78f0e5d70bb
  | 7, 54 => 0x286e741a3bf700f401a3720322e5bf8f10680405db7f068f160791f294e241194071cce03408982eeec830a0
  | 7, 55 => 0x74221c8fc2311c334653ce27808dd3326766eedb739d7210ec5ec0b6e4f085d0b416c08e1d11f78e041c50f6
  | 7, 56 => 0x87af71e0b276e4f585c9347dc0d21c83474608c7b3bf194f3c1a3847663adff3a87f8065b43805fa329b843c
  | 7, 57 => 0x64e2e811823194f381a3b02780d00808e068e00932396fe2486537478ee7993b777082e4083c2278db1d1126
  | 7, 58 => 0x20fa9e5c12278418c408774adb9c144087ef71c001027808c1a43e02068de7b7a186f1445b7811613044834
  | 7, 59 => 0x460641a3a4146fee00c0d6ccde8668a0068041f08ba6e0eb8518a07f0ecc1a010176dc85d13c71465a093a4
  | 7, 60 => 0x20fc8c18233060645db270691049e38820c0d0653a023e0d00cc336fa2e9d70bb2781308f8106d2ee5d239d
  | 7, 61 => 0x68065c70a281a08dc1baf23e2e8261347ac0d00808b72208de9be378e08c1a14a706f4193bc11130a1d93b3
  | 7, 62 => 0x73c47c44c0f068528c1bdd42edc84581004643c8fba0174280503a8046329c038727830c5184c7ad1081a034
  | 7, 63 => 0x32ce997a3a812cef0083af020f360702304606408397280eb1c409970cf841a3dc1e0065b8b9d6dc2edb9073
  | 7, 64 => 0x1f406411b7f032040084431eceb4933b3146659ce0231121a05d034020f3c1a3b37dce249e0a21944f0a1c0e
  | 7, 65 => 0x7dd026204366f4f381a0c16d8131ba83406909621c3e0681321c3cf146de84d3ec78f03445c051a424811889
  | 7, 66 => 0x7f608de4bc70461959c12664ee801a0ba6e6e361e3dc0324d1c1372046f1d933737d40d2223dd068065528ba
  | 7, 67 => 0x254040933cf172ec8953700324f008023710329c73f5172c9dd043375c4f1f03cf74a2e5bc3b30470fa22bfc
  | 7, 68 => 0x112ddc082fd73afc09e3726d208c308a0047098118b979ceae231e903230dbd89206808c4d0a2032f55bfba5
  | 7, 69 => 0x52a041c30f673c32861c2476604207bad11228c0c8a003241845b8a020ea1c10190ca0d207bd67bac9dc213c
  | 7, 70 => 0x700041cd0236dce95eb01902008df30a004630c1a0f103228db938870c065cc01932d0ed0b8bb7ace941a034
  | 7, 71 => 0x88c0648f8346dcdac8337003206588134742f3dd73b31742d1bd18c712de0618ca7c2659c73bc78e47c083ba
  | 7, 72 => 0x8702edb90ba7d80d044c0571edb8833e5194e749312681adc8cb41b194f99ee4432790562388b3963c5cab27
  | 7, 73 => 0x20041ea91f7e8e0832bd503204008065890225d03747720646191f032c9ddf8bd20c06461ba911c4f011873
  | 7, 74 => 0x172df5b90f6020f25f73c77200d08fb8e020e345c81027825878c4a278065e390687efea248232680d1b8426
  | 7, 75 => 0x24cdc88f8192687a5d2c4d750622263756d42e411bf96f8de9c213c41d12c4593c0460d05c8a31863281a0bb
  | 7, 76 => 0x1770c1d991f89cf5445834720040080ca6de0408f89274cdc8cb13c23e3288f8ca032251938190c228a023f4
  | 7, 77 => 0x466589e08780008d4a8197122e88fbad068e38668a0306df5f22957e113c0cbee1870c8650a37f06a88f926
  | 7, 78 => 0x32ce745caa582a225c6390068ee5d2bd60cae99d88ba7a4dd434310710e19e18192782241a3727cc08c51906
  | 7, 79 => 0x1860645188e11208c1a3c56d6a5408140176fc8cb3a85fa4f08f8f08a02e5fc3ae6e247c830237e6f85dd034
  | 7, 80 => 0x7c2efc5d0197424f011bc73960d0cb3ef70222c08374020e3c5036e2682ce28be504632865101046f0893327
  | 7, 81 => 0x7b84f00839931ee8e1fbfa79e0d20a3b3174e21c313c20ce240839470efd20a01964e32a24452766065bd338
  | 7, 82 => 0x461cc4591f6700d1b5397734ce08fbc16f2dfc08366278441c28ca1ec08c118655fa1cdc81ac068065ecbbc
  | 7, 83 => 0x6e447c9a44a194ff0653816710519391f1760401a02306900c08338116e262981070a62201834046f21bc8a3
  | 7, 84 => 0x7ad02011bf124cd9de3be9810f701a4301944f1c80107020640c83411c2ea0f8ca144fc22a40723e289d23a6
  | 7, 85 => 0x172ec17e93c1124f200a958980d07b37374c4a81a034720c9c7b3c5112f6212b7904685df811f06847c44baa
  | 7, 86 => 0x8a07361a93c0202662ac0e740db811bea020ee5d2a1f0686a808430068735d88bd19ae21c3034068f91b90ca
  | 7, 87 => 0x8ae3042601018647c342fd78a08d93bb08242e892034068e4011bea8ac4f17a38c1940d1d74441442399391f
  | 7, 88 => 0x77e2e41a034046f4411b6a8240650f83472af58933ad8920400c88906908c9e0190324f04d0348b0630503ac
  | 7, 89 => 0x4e0e65f0bcc068499e645917224993bcf828ecd9383475222c1a0190681307b3b36d004152bfc73008c66bdc
  | 7, 90 => 0x7003d80810675ade461b27172f045c93c75cdb9b906132c0d09337f800e15ba45a032ef5dd373172e94c6010
  | 7, 91 => 0x318e900845d4e0040080926e40d17eb8a64f170118f619af2a2d82302100d88327068e28083bc85008dbd0b9
  | 7, 92 => 0x704041e291f020f41d24580c208ce6c08020fc4118f67c20d05dc5d172efc51106132ee80819683edd5d1c07
  | 7, 93 => 0x6f847c1a0348bee29e93f8740224080b971cc9c5038a174de9d83b767072de845e8ba3287b37d12404045b75
  | 7, 94 => 0x23f159ce834068f580cc366e51109e3ae742ee861bc20204a81a0a37a6e2843834710269fe3a0704065b93a5
  | 7, 95 => 0x68e6811b898b00401a21f03315de7926766289ea8107c0184cb18312430432b886de4188f8bd80f1809e0ba
  | 7, 96 => 0x7b808df287317208c083db74008dc6b8a032dfc1a09a358fd49e395068db9350b9710065c311f7f0eadb8068
  | 7, 97 => 0x8000d00838c878de80cc6232cde1c30ca194e80470b975a2e89e3848c2e24118a032c041930b3752f4a2211f
  | 7, 98 => 0x6fe065b83a6268fb81a010850f45c60101740400803483a85c9e0191ec33411afd1341a0931810680d06539c
  | 7, 99 => 0xd047e2eba688c066053771e2e90083bd0460d051b7d730dadb9bcf7f6ecc65463878ff09e196714e0193bce
  | 7, 100 => 0x27872defb3823ec9c0c8bb76628c1a3847de329b901002028def8a3278ff011b8414647df593c7aa0d193b73
  | 7, 101 => 0x98040a53e97ad191ddbbc7502e89e3ea7f0e380c8230684190c0b416c0d09e019134f69d211f0323d811beb
  | 7, 102 => 0x7c00640c8ca194e680cc1504647dd23db6f408defb9d3964f08fb721720d09e3dd86ce940cbdd878f01d038a
  | 7, 103 => 0x4e023a0e3bc7ea265c4ba18cc1a232906020e21c33d57f00648f810828dc1d2b9a172f809e09974cf1411bb7
  | 7, 104 => 0x112eb80cb847122e4510b90202e5930340684f1eab8e7f20d0c60231444187b0b970c269d292424c47c5d023
  | 7, 105 => 0x778328518ba722db8080ca73c47dce93c32cde89e378020e801a38673e2e8080a376606408034718f2ccb379
  | 7, 106 => 0x46f1de38ba0200d2339060e60645c8bb2782eddf834032269b813474efc8340ca7e2dd40c9ac112e29dc8bb
  | 7, 107 => 0x1724f1fcbaf24c47df743c8d0e11fe0347f2fadcfbe2020f7202b817602e9b8023748040470196faeb88f996
  | 7, 108 => 0x7a40d0119ac02008ddac690690709e0fa6e828c7b073766f5865019740040780197beec1e436e27808dc00ca
  | 7, 109 => 0x11c30dea83442e50dc4386838e28e6be6186e819c3dc82a2e616ba8816fb1bb37777808c6511f280ef09e38d
  | 7, 110 => 0x800e99eb0107c40d1528100210548f8898582880837a17408c618348ac0d1d682373e659d68eb80a065eebaf
  | 7, 111 => 0x683da13023144f0c080c17f4ef0833a5712dd475bba14065a353bc39ac99d20f6032e68083ab17711188389
  | 7, 112 => 0x68065c03cf7b80644491f068fc9b70348d6db89e0ca176e880c9964e0ce01a37275c32811bad0320d0500ba
  | 7, 113 => 0x19aeaa1291f032065b9899710e19dd0230682381a0960200401a0341d6328118346e40d00c8b3714f4c26034
  | 7, 114 => 0x140305d13c70c2328118ca7f49c09e3fd112041b5c56146bf607c676e00d09a0cd77e4999382327872c66bf1
  | 7, 115 => 0x172248cb010278419fb823174ebdc23ad5e808c470107f80407b419116225e6106278da5be8237604f00c8bb
  | 7, 116 => 0x5a51b1de3d274cf3c083d680cdc8653fc174528491067b80d2280b96ea08de13d00200d00808906902e2b873
  | 7, 117 => 0x278ebc0839575ae285a0ca16ce0832b7032cdcdc501023ee91d9c5582b0b6058108da6304d010068dd4473ba
  | 7, 118 => 0x74d1bde03d675c26a3739587c85c1a37c6f6e75be82364e30c5d11f0464f00cba054a08dd2b8283aeb62ab7b
  | 7, 119 => 0x740df40c8a06de08dbc0230200d047368068065938cd7742da253c274112193bb9774e90e58198802e9de0ba
  | 7, 120 => 0x7c40d1ec12a0470e1b744c75c22ddfb276f6f5d3804c0680644d3ca1940406540e11c0d1ba81921e040cb40e
  | 7, 121 => 0x112e00118ca032281e7861766f59d9b7a8440401a3cb8a90941a0b6740ee5d20b923f08db601903226a11010
  | 7, 122 => 0x832f85db37d12c735ef8348e301051819068eba2e934020dfdcd92678ac9c083fa8e0dc9d33da068ce1b83a5
  | 7, 123 => 0x12426a1e8997aa2e5c80b976647c50019032eac6182317421c1a4431460646538411d0184599620c47c66924
  | 7, 124 => 0x268f55ee378748041e20190ca2485dc468e62248fbe680a4f051419736329e24726e50a1fd0c3033019bbc2e
  | 7, 125 => 0x8b4e845d3f7286e99e23cf146659938340d00d059b7023e2e8501406ec3d8619341767340cc74032f059c37a
  | 7, 126 => 0x78b1d4340101720422d18c032a949e134046e85b912a7140401a0ca79e0413844a1740d05cb7d0200645d3c4
  | 7, 127 => 0x64f16e0fc228ecce09e0346e4040080eb18313045bd57400422d906172f25d3183174f545013c714ce1e63a0
  | 7, 128 => 0x23e329e78cd7660640cb8012c47dee3c487eecdf9ba817485c8fc318a8c9c1a196734f99d712a76608c8fb98
  | 7, 129 => 0x7790181a36c6f8f0e000f603241a0308e812dfc7b0a380849861b9b7a4ec22713c1740408fc777d25020e8ca
  | 7, 130 => 0x682ec653748470b9b4b8b1762e4788ba194e98c1bdc6ce041b8b89116eadd23f913247c7b02374d1e1bc023
  | 7, 131 => 0x76ce3061bce6fa0d0d513c20cf341a09988c288448c3020e0202b75032f1c8f8196e0dbc5d91f124cfc490ca
  | 7, 132 => 0x6f408c4d010046419d01966e047c6511f8f42d217010248e123cb8223e0d01a01942e0d1d4327046329ba3b9
  | 7, 133 => 0x80647c0811f7b8e4444810730f4dbec651342e9e3bc219422e2b183020041c73c527908c1a2fd71afc49a0ba
  | 7, 134 => 0x46e301a11f112e749e0ca14428c0c889714e29f33c8112f304913c78e1cdb9ba48b50485c8ca64e289ca0c1
  | 7, 135 => 0x23ef71cd0346dce7c9e03474c2687d4098f624a2d87371c041df8a378004059b8870d02011c0b0322ec11bc2
  | 7, 136 => 0x4623a3e3b00210c01a3a073a08dcc019098f4d9c3720682397e84c734065d6c0620c0d0083dc7e702811834
  | 7, 137 => 0x1938f1021051dd44019aefdb43b30e71f45d3ba778f59be38876ee91d432724d024080195fae100c819
  | 8, 0 => 0x90122e420199152185d01923e0663fc8991121a43c8406841a4148690b21241c82903200cb0ca194e023fc7e
  | 8, 1 => 0x9062e64748291d2023f8190324181a03491f1fe3f03491322c1a48e91a47c0c819194066404877840400cc8c
  | 8, 2 => 0x91847e4848d0332401a01932ced8654870683280cbb69172281a48103208e4690691d1fa428ba194c9e42010
  | 8, 3 => 0x90f22dc048a19432a48c818ff2001181990b23a423c0927226413b60320d2494879220d06547f8fc47e3f019
  | 8, 4 => 0x8fd2064213c9212264101919408e420191952457ec7f06924e45c8f32c32a453e6032bf64848623e06642034
  | 8, 5 => 0x90b22643c8e175251ba0341752406503490b20641b8006808e49c7f9172280cc91917202468ca90a0d2498ba
  | 8, 6 => 0x90847c6547f91f246424919132081a0ca7800d242c7f068eda3f0349240d24748002124c653b6195245f348a
  | 8, 7 => 0x68e0248c7e9040645d01991abf40c91f90e32a4701917404248c8b90a4f01a48a90ceda400ba91cce08fc7f
  | 8, 8 => 0x1951f9e04848fe0d0118ba64e08e414917300641a48b0332400c8190680d23f8ca7186588f834032329ba48c
  | 8, 9 => 0x19408c0cc8f23f21e4647f92923c1a4811940664593c91d1fe45c8b03322a438100320d1e13b603320e428ca
  | 8, 10 => 0x19447c6548190b22c6548d8fe06642c8a23f1fc8f8340212464719603206644c8464e32a4403470120a49c87
  | 8, 11 => 0x76d240083b691f232458349143281a01991441a4847f195239e13279172101a48317247c1a338923209db3b6
  | 8, 12 => 0x90b24c6548d8fe0d248bb60692045d327033201cc48d0332301a3270692164710623f24649c897180648f834
  | 8, 13 => 0x90123647c8b92232a3f48891c0d244c93068ed85d0ca2792385d03492323c9e48c92432a4848303204243034
  | 8, 14 => 0x20d23e4391f23e06648c9076d234654861746581a48323e0640c8ca0211fc1a47f194bf48f8349222e45c823
  | 8, 15 => 0x92324c1a3b6908ed9c00ca9051fe4690691722c1a47f8fd2409e48e9112464603404724ddb3b603323647019
  | 8, 16 => 0x9211fc1a48f23f23a46486926040653b6901206438ca8fef9a4749076d22e430199140d00cc8304723a4a0ca
  | 8, 17 => 0x900e31ba49006865a48c8b92322c1a48a90d22641c8d194eda42b8c9080d23f4821943281a48b67123a3f8ca
  | 8, 18 => 0x90a47e490ba91d2324993c76d22e48bc006847e4848f914c9e4883473122a4848376c0d2451969200d2460ba
  | 8, 19 => 0x76d246480ca9006581a0ca920329c048606808e47c887cc0d06548191a3288fc7e2780d05d49192120e46b80
  | 8, 20 => 0x90604246c900692488fc801751fe3f906923242473c219522e4481923f1fa47bc291d21e46c829020d249834
  | 8, 21 => 0x91d1fa49b80917251db11f19522e44afd90808de00ca92122e473279152401a49391ced88f906908dd2430ba
  | 8, 22 => 0x326588fc901942ea4581990f2424648632c4f01a0231952381a3801952141a0ba924eda41c8727832a4347f
  | 8, 23 => 0x9064f24501006920411834195211db11f03322e413e6922f0a488105fa32a41c7f92832a4601906865a48398
  | 8, 24 => 0x900ed8080107192264649490d226468ba194f986501991c2ea480ca0320d1ba32719523d9c38091806645c91
  | 8, 25 => 0x64f22c1a48e04647c6548e03324d9c3b623e2e80cc8f17524240c7f23ee024832723ee601a3389032141a019
  | 8, 26 => 0x64e065cc48d2780d2480ca23e2e8833c0923219c6481069202440ca9071f8080ca9200648348d923225ba034
  | 8, 27 => 0x24603491322c8313c03323c0cc8591c4f24803490f24ddb023902ed8650ca
  | 9, 0 => 0x2e85d0ca1742e85d0ca1742e85d0ba1742e8650ca1742e8650ba
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 7 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1268 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1268 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264)))))))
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
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1909 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1904 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1909 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)))))) (range_split (range_split (range_split (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184)))) (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))) (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))) (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))) (range_split (range_split (range_split z7_1680 (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 443 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 443 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (17365034630980234990 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128971__k11_aux

theorem PEqualNP.Outside.V_meta_128971__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365034630980234990 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365034630980234990 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128971__k11_aux.upper, PEqualNP.Outside.V_meta_128971__k11_aux.lower⟩
